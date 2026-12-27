import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s39711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 9002776796880513089548) (lf 57349)) (node (lf 6509830173) (lf 79170474672144) (lf 9003074066341757288518) (lf 6509830173)) (node (lf 16040714439) (lf 131948912312360) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107241) (lf 1062972117538930708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2751668233) (lf 107212048072720) (lf 8707664924895688933396) (lf 2751668233)) (node (lf 1053944579064422562) (lf 819738698689380376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1794139) (lf 1116988373153251374) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 122610043469874) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 117660831105064) (lf 118758262112292) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 85764860084252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 1117004865827668044) (lf 1892547) (lf 1892547)) (node (lf 137455464202462) (lf 127557845188671) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 7896026202252887867526) (lf 107214866645050) (lf 1044953872215113770) (lf 7896026202252887867526)) (node (lf 47834057990151) (lf 3490021416) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 891787499385962504) (lf 7449976939) (lf 7449976939)) (node (lf 3391789) (lf 972875385174114312) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3260781) (lf 8707745985290935238668) (lf 1597575)) (node (lf 55528894308389) (lf 79170474770448) (lf 55528894308389) (lf 55528894308389)) (node (lf 63228026216531) (lf 117653515960364) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 118758262431780) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 837759151089598488) (lf 9002893894868871446548) (lf 10403029131)) (node (lf 11745452199) (lf 783709904489005080) (lf 11745452199) (lf 11745452199)) (node (lf 6510305357) (lf 981896874993221684) (lf 6510305357) (lf 6510305357)) (node (lf 1121531563521933528) (lf 127558314950712) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5570207763) (lf 113262784528428) (lf 9002920925262728740900) (lf 5570207763)) (node (lf 94300641405253634983526424) (lf 927827290380140572) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852564549) (lf 9298140911126400680014) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 630578718380752904) (lf 3326211) (lf 3326211))) (node (node (lf 118757524684948) (lf 113260637192270) (lf 9002956961756329164850) (lf 118757524684948)) (node (lf 1663051) (lf 95663149137960) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 738667311078342668) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9002893888271801679880) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 9003056020057410568204) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 981863890047156240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704933397) (lf 1117004865827602476) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867093) (lf 945847187588923430) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000833945388945089052676) (lf 89620667007004) (lf 9003056024455457079316) (lf 81000833945388945089052676)) (node (lf 32439284441139) (lf 7527109335172172431384) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704884253) (lf 1135026961187029044) (lf 5704884253) (lf 5704884253)) (node (lf 16846315707) (lf 1098986069003329604) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 95668451049518) (lf 882796790993584166) (lf 46731190542357)) (node (lf 1532061) (lf 85768349843484) (lf 1532061) (lf 1532061)) (node (lf 7047274535) (lf 1135043453861691476) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 7748299118475156291592) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 119857706958938) (lf 1062958370958917688) (lf 14698373275)) (node (lf 8043708269824413548682) (lf 927841584031383592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127590605) (lf 945832893937762316) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227975) (lf 6051198665889813790732) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 7231871355800711905300) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 83565836828696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 135804250415255) (lf 138546787385388) (lf 135804250415255) (lf 135804250415255)) (node (lf 136355885498596) (lf 1004418177033715754) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3154255887) (lf 1116999920441557020) (lf 972870989006585892) (lf 3154255887)) (node (lf 64324987412517) (lf 963853888913047576) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585337444088922144) (lf 9150666024534118629430) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 118760812568650) (lf 1056891) (lf 1056891))) (node (node (lf 85771907383428) (lf 6442876963) (lf 9002812842170206535722) (lf 85771907383428)) (node (lf 1728707) (lf 963856087936303132) (lf 1728707) (lf 1728707)) (node (lf 7047274537) (lf 129757338239039) (lf 7047274537) (lf 7047274537)) (node (lf 3227941) (lf 6272640657369000624136) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 684626311687372816) (lf 8707755023276515573828) (lf 221199)) (node (lf 15906480331) (lf 113255335444520) (lf 15906480331) (lf 15906480331)) (node (lf 16175194319) (lf 801722103908155412) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 7305649320498383061004) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3490145) (lf 882782497342423052) (lf 155655)) (node (lf 1335331) (lf 783705503087034384) (lf 8707908148962381332554) (lf 1335331)) (node (lf 16174932173) (lf 1135039055815114792) (lf 16174932173) (lf 16174932173)) (node (lf 16175194345) (lf 765702102982148132) (lf 16175194345) (lf 16175194345))) (node (node (lf 684626317392527492) (lf 107212048171024) (lf 909808493555810324) (lf 684626317392527492)) (node (lf 59926403964965) (lf 963853888912719896) (lf 59926403964965) (lf 59926403964965)) (node (lf 8255135819) (lf 1080959575597514798) (lf 8255135819) (lf 8255135819)) (node (lf 66528440393785) (lf 107756703440952) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1224996691971768328) (lf 131952334995496) (lf 7305793448880598712356) (lf 1224996691971768328)) (node (lf 135252212498582) (lf 837755296490520604) (lf 135252212498582) (lf 135252212498582)) (node (lf 1925283) (lf 981896875395989580) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 129757339123820) (lf 8658034801) (lf 8658034801))) (node (node (lf 84626873552489231146975240) (lf 1135014320964337722) (lf 882803388063350834) (lf 84626873552489231146975240)) (node (lf 1035945575865442498) (lf 113254932512808) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 945830694914506760) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 891787497708126216) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 3375473) (lf 8707754992490189996044) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 1134986279256490000) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438002440724053245970) (lf 918834384642424876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1062939679261450276) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 927848735823216664) (lf 9002902902068126203924) (lf 13624270987)) (node (lf 16040452263) (lf 819738698689445912) (lf 16040452263) (lf 16040452263)) (node (lf 8389353557) (lf 113255335444532) (lf 8389353557) (lf 8389353557)) (node (lf 136905574121688) (lf 891820484734795844) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10134659219) (lf 119859854393388) (lf 1062968270321975332) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 85768349777948) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443580645) (lf 981902372551442516) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 7748263089678137262088) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 117660831105108) (lf 9003056040948131495986) (lf 3959660571)) (node (lf 99740291179273090748661770) (lf 1135002771930857512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930605) (lf 765688908842614796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 7748542312855034740744) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 6567779561946705330196) (lf 11074084997)) (node (lf 1035927981061849222) (lf 702645107438092312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852433477) (lf 117653516222508) (lf 7852433477) (lf 7852433477)) (node (lf 68727329169461) (lf 1044926379995160614) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017453136398098436) (lf 89620667072540) (lf 747687701855387684) (lf 81000834017453136398098436)) (node (lf 92487031319405306755432466) (lf 837753100017549336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12839366270349736509468) (lf 1135039055815114804) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 9298289549712696230074) (lf 945864779774967878) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 981880387217866798) (lf 1062940778772758566) (lf 83417800140907063963435012)) (node (lf 16912957596) (lf 819740899725983772) (lf 16912957596) (lf 16912957596)) (node (lf 16577798375) (lf 1117010363385905238) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 9002677715489687502856) (lf 3473689) (lf 3473689))) (node (node (lf 1946329101) (lf 1135026963804553306) (lf 1098989367538040888) (lf 1946329101)) (node (lf 1679437) (lf 1080963973643681832) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416012) (lf 1044912086343999500) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3424585) (lf 7231790286609372577804) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 878285499884830736) (lf 6567806583544469602324) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 837753097467265048) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 9076798002144061571270) (lf 918829986595897390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147507) (lf 1044957720505810986) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301985295) (lf 13086588968) (lf 7231925407792333471780) (lf 5301985295)) (node (lf 64325255864341) (lf 1116976278525345816) (lf 64325255864341) (lf 64325255864341)) (node (lf 876647) (lf 102261024522298) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 1062960569982378058) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 837769597188259894) (lf 945849385739550762) (lf 5838675991)) (node (lf 125907840311429) (lf 1116978477548601372) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584161833) (lf 1004384089891045384) (lf 7584161833) (lf 7584161833)) (node (lf 3162407) (lf 8707610875103090622472) (lf 3162407) (lf 3162407))) (node (node (lf 778263) (lf 9150269686876188377104) (lf 9002920942854914785348) (lf 778263)) (node (lf 130305886871693) (lf 117653516222504) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 1004410478975811604) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 8707601870102859120652) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 118756651499532) (lf 1106053)) (node (lf 417827) (lf 918813493921415184) (lf 1098997070428012626) (lf 417827)) (node (lf 16107815116) (lf 927837185984806956) (lf 16107815116) (lf 16107815116)) (node (lf 1974509) (lf 882795693293994020) (lf 1974509) (lf 1974509))) (node (node (lf 83572548509828) (lf 878287699444989976) (lf 1062930883168108564) (lf 83572548509828)) (node (lf 1351139264859291684) (lf 1134990677302935576) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 138003407855771) (lf 100061195714612) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259515448) (lf 122608834625592) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187983) (lf 138549404860456) (lf 8707745998485074772004) (lf 1187983)) (node (lf 66524279136309) (lf 1080949679992406044) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 1135019264605683788) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1062977070374420584) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598984) (lf 981896882039767116) (lf 1062947375842525234) (lf 10330428900450345598984)) (node (lf 8486466157489704943750) (lf 6442811432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 1044909887320743944) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 1044909887320424456) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3482023) (lf 9002920912068589207564) (lf 872488965)) (node (lf 125355399856260) (lf 918813495263854608) (lf 125355399856260) (lf 125355399856260)) (node (lf 133605361344659) (lf 1135007169977434156) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 1004396186532397094) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 963877532842246168) (lf 972892978165727252) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 83569326587928) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389353501) (lf 119852807913524) (lf 8389353501) (lf 8389353501)) (node (lf 8255332411) (lf 945863680263340100) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 136350381572140) (lf 9003074047650059616292) (lf 12013723795)) (node (lf 16845856947) (lf 7527055294175667142684) (lf 16845856947) (lf 16845856947)) (node (lf 15906676933) (lf 1080983764853276756) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 9002641686692668473352) (lf 3408145) (lf 3408145))) (node (node (lf 10537361555) (lf 13087014996) (lf 945863679390810168) (lf 10537361555)) (node (lf 129206509478091) (lf 113254932578344) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016382146554406048989228) (lf 76972189745164) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178821) (lf 8707809033486695284744) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7453223277486374420500) (lf 13221601413)) (node (lf 57727112241189) (lf 7526974227183351070744) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 136347495596076) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 1098969576328912934) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 702640716170477700) (lf 837759151358033948) (lf 8560036937906308562980) (lf 702640716170477700)) (node (lf 1089973376620322978) (lf 918817893310365720) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1826911) (lf 918834385984782390) (lf 1826911) (lf 1826911)) (node (lf 8658067573) (lf 1044943972181205062) (lf 8658067573) (lf 8658067573))) (node (node (lf 83418980840616371454885892) (lf 1116988376039227438) (lf 8560172046994641551398) (lf 83418980840616371454885892)) (node (lf 1597507) (lf 918820091528314908) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1117012562409160794) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 738665109437841416) (lf 3473693) (lf 3473693))) (node (node (lf 10537361549) (lf 136352529055840) (lf 1098993765584617528) (lf 10537361549)) (node (lf 7315497035) (lf 102261024309288) (lf 7315497035) (lf 7315497035)) (node (lf 7584211051) (lf 1098955282677751820) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 8559955859918876213260) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 89619861700624) (lf 8707628896098669903892) (lf 13355901063)) (node (lf 58827831894059) (lf 963853888912687128) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 837765193840148526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1099000916034355242) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 107214597963816) (lf 972875387053162532) (lf 13892706443)) (node (lf 31339772796967) (lf 8855401009271242670104) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 9150666026733141884986) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909407) (lf 118761349439570) (lf 909407) (lf 909407))) (node (node (lf 10268893319) (lf 107214598209590) (lf 1098971775351849002) (lf 10268893319)) (node (lf 125357547602052) (lf 981870487116922908) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803301) (lf 1004393985495842824) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424553) (lf 7305676339897124077576) (lf 3424553) (lf 3424553))) (node (node (lf 1269903) (lf 702640710196887568) (lf 1062968272469459012) (lf 1269903)) (node (lf 130305886822541) (lf 136347495596072) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 1004413777510744084) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 8560036924712169029644) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 7305793435686459179020) (lf 1597573)) (node (lf 1466531) (lf 783705503489703952) (lf 1062977069904658536) (lf 1466531)) (node (lf 16107815056) (lf 102258474123308) (lf 16107815056) (lf 16107815056)) (node (lf 7852679219) (lf 909817291058266148) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 783715955561054232) (lf 7748515297854340235284) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 7527055291976643887128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1126021967331868826) (lf 102260219002932) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905775554793) (lf 122609640030264) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187977) (lf 10939170860) (lf 8707755005684329529380) (lf 1187977)) (node (lf 31339638497305) (lf 85765396987932) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258149) (lf 113256140800078) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 5460866824533992112136) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507017) (lf 113262784577614) (lf 9002893911361545863218) (lf 119307280507017)) (node (lf 7046995977) (lf 95661001654312) (lf 7046995977) (lf 7046995977)) (node (lf 16846250187) (lf 1098953083654496264) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 7748515291257270468616) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1044953870201847820) (lf 1409392645)) (node (lf 56628003282983) (lf 79171280338960) (lf 56628003282983) (lf 56628003282983)) (node (lf 1089990970752647314) (lf 963882476215304236) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867123) (lf 1004410480183771174) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42333143965709) (lf 1080971123154092056) (lf 1044953870738718740) (lf 42333143965709)) (node (lf 16174669969) (lf 819738700702728216) (lf 16174669969) (lf 16174669969)) (node (lf 8389402701) (lf 138546787287092) (lf 8389402701) (lf 8389402701)) (node (lf 16980599019) (lf 1044942872669577284) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 107214061076526) (lf 7231925408891845099558) (lf 14161436819)) (node (lf 102816351084699) (lf 918820090991247388) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369543845) (lf 136347495694420) (lf 15369543845) (lf 15369543845)) (node (lf 3522833) (lf 666607515399782408) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 138551552344148) (lf 1098986069003108408) (lf 12550627475)) (node (lf 129207314800843) (lf 6442876968) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 891789698409218060) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 1098997065461956616) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 8707601874500905631764) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 8043483061248158040088) (lf 31338833158153) (lf 31338833158153)) (node (lf 135804250415315) (lf 1117012562409111596) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 1004410480452206634) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918820095354028164) (lf 981874339434151964) (lf 765702100364902436) (lf 918820095354028164)) (node (lf 31339638579237) (lf 927825091759816728) (lf 31339638579237) (lf 31339638579237)) (node (lf 778319) (lf 1080963973643927606) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 1098987168514957382) (lf 16980599029) (lf 16980599029))) (node (node (lf 702645114753925252) (lf 102265520603188) (lf 1044953871946678310) (lf 702645114753925252)) (node (lf 680003) (lf 8855355975473992138780) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 1135039055815114848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 972867688592605192) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 1135043458626453624) (lf 1062977062656868408) (lf 270359)) (node (lf 5167947789) (lf 112156629106728) (lf 5167947789) (lf 5167947789)) (node (lf 7449960527) (lf 747678908379611156) (lf 7449960527) (lf 7449960527)) (node (lf 3342667) (lf 6272631652368769122316) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1677795335) (lf 878301992559493136) (lf 7305712375291212873748) (lf 1677795335)) (node (lf 90068884532266470469812234) (lf 1116976278524985368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 136354006220952) (lf 9150512897748741242926) (lf 136354006220952) (lf 136354006220952)) (node (lf 16712130743) (lf 1004411580500721714) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 113260637044776) (lf 882795691481956388) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 1080947480969609240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 963882476215369804) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 1062964968028889170) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 107214598307894) (lf 8560181056392919564330) (lf 14429642899)) (node (lf 6912860231) (lf 9150666010240467468316) (lf 6912860231) (lf 6912860231)) (node (lf 136355080093924) (lf 74773166489608) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195179) (lf 9002776794681489833992) (lf 3195179) (lf 3195179))) (node (node (lf 1826959) (lf 79167790317584) (lf 1044953874094161990) (lf 1826959)) (node (lf 12322920488879339913230) (lf 1117010363385823272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 122610043224084) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3277149) (lf 7305676342096147333132) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 801717703244398604) (lf 90117)) (node (lf 2214797329) (lf 79171279978512) (lf 8560235117180634153034) (lf 2214797329)) (node (lf 13893165199) (lf 136347495694376) (lf 13893165199) (lf 13893165199)) (node (lf 16175194349) (lf 1099000914557960212) (lf 16175194349) (lf 16175194349))) (node (node (lf 79790579942186610048679940) (lf 963877532305375248) (lf 9002812830075578630164) (lf 79790579942186610048679940)) (node (lf 1053937981793255562) (lf 918817891967926296) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107586635) (lf 1135002771931168814) (lf 6107586635) (lf 6107586635)) (node (lf 16577650871) (lf 1044932977064927282) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224988445433233416) (lf 119859854393384) (lf 1044925280483213348) (lf 1224988445433233416)) (node (lf 100617260679318) (lf 783712100156768284) (lf 100617260679318) (lf 100617260679318)) (node (lf 1892515) (lf 1135019264605585484) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 127557845188703) (lf 8658067577) (lf 8658067577))) (node (node (lf 1253401) (lf 102265520914490) (lf 1062968270724628522) (lf 1253401)) (node (lf 98531217821735768159698950) (lf 100059182366760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 1004411577682149384) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 8560090965708674318344) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3309933) (lf 9002893890470824935436) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 981863889644191760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50033618214931) (lf 6442876972) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 122610043355172) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 918823944382414872) (lf 972886381095862292) (lf 11476770955)) (node (lf 11745452175) (lf 8855220865286147522584) (lf 11745452175) (lf 11745452175)) (node (lf 8389402715) (lf 112156629106740) (lf 8389402715) (lf 8389402715)) (node (lf 136905708437736) (lf 129749620613176) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5570224147) (lf 10939433004) (lf 8707809048879858073636) (lf 5570224147)) (node (lf 1531963) (lf 85767544471580) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 1117005965339394126) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 7231754255613330292744) (lf 3350935) (lf 3350935))) (node (node (lf 118757524684936) (lf 113262784675918) (lf 1062968271261499442) (lf 118757524684936)) (node (lf 58829979639883) (lf 95663954444328) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712109) (lf 1004392886252634124) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391803) (lf 972886380290555912) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 9003074034455920082956) (lf 4630814725)) (node (lf 819750800901554310) (lf 9298140877041540218896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158341) (lf 1135019264605519916) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 1004418176765280294) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017446539126980612) (lf 85766403620892) (lf 9003074038853966594068) (lf 81000834017446539126980612)) (node (lf 32439150206995) (lf 7600896311467144855576) (lf 32439150206995) (lf 32439150206995)) (node (lf 8389304349) (lf 131948912312372) (lf 8389304349) (lf 8389304349)) (node (lf 16846250203) (lf 1099000917779185732) (lf 16846250203) (lf 16846250203))) (node (node (lf 29138736029701) (lf 107214061338670) (lf 891803990382542886) (lf 29138736029701)) (node (lf 2072763) (lf 1080949679992504348) (lf 2072763) (lf 2072763)) (node (lf 7986798631) (lf 981902372954128470) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 972858892499451912) (lf 3375385) (lf 3375385))) (node (node (lf 8043618171440365453450) (lf 119859854442586) (lf 1098987168514752568) (lf 8043618171440365453450)) (node (lf 8634004080183119200394) (lf 100061195714600) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368016167116) (lf 1004418175020449804) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260743) (lf 6272559594774731063308) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 10939293740) (lf 7748380189865518874644) (lf 9597689991)) (node (lf 10920940896786378440740) (lf 783709901133512728) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 135804116164807) (lf 1117024657037197356) (lf 135804116164807) (lf 135804116164807)) (node (lf 138554908754148) (lf 118758665084970) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 1134996726765027356) (lf 8560054952304818077732) (lf 5301739535)) (node (lf 64324987412501) (lf 981868287690965016) (lf 64324987412501) (lf 64324987412501)) (node (lf 843877) (lf 9298276005921082507318) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 122610043666506) (lf 1056887) (lf 1056887))) (node (node (lf 85772108734596) (lf 10939531316) (lf 882798990016839722) (lf 85772108734596)) (node (lf 1613893) (lf 981870486714220572) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 630578720997998600) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 747672308692598792) (lf 3260709) (lf 3260709))) (node (node (lf 778267) (lf 7526956208386795044880) (lf 9002902928456405270596) (lf 778267)) (node (lf 13758980237) (lf 113256140750888) (lf 13758980237) (lf 13758980237)) (node (lf 16175194287) (lf 1004400583371014164) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 7748371178268217606156) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 891789696731381772) (lf 155659)) (node (lf 303139) (lf 79168327221264) (lf 9003056054142271029322) (lf 303139)) (node (lf 13893214353) (lf 1135043453861691432) (lf 13893214353) (lf 13893214353)) (node (lf 1974511) (lf 1004396186398179364) (lf 1974511) (lf 1974511))) (node (node (lf 79174032212100) (lf 1080971122617221136) (lf 945837291111645204) (lf 79174032212100)) (node (lf 59926403964941) (lf 83569326522392) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107521051) (lf 1116988373153349678) (lf 6107521051) (lf 6107521051)) (node (lf 70926621122617) (lf 107758515421240) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 79724190736521) (lf 131948912074792) (lf 7748515306650433257508) (lf 79724190736521)) (node (lf 1107986125593821334) (lf 918820090991149084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990851) (lf 9298140910026889052236) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 134154915053663) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330320810210796666888) (lf 112155823800355) (lf 891810587452309554) (lf 10330320810210796666888)) (node (lf 963883583311200390) (lf 5637505064) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 109412288176133265261412394) (lf 1004418174752014344) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457327) (lf 909801896486043656) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3408241) (lf 7748542315054057996300) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 819734302656217104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 102158438020455122562727954) (lf 100061195714604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 1062972118612672548) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 89620398899224) (lf 7748542319452104507412) (lf 11476885643)) (node (lf 16040452239) (lf 918817891967991832) (lf 16040452239) (lf 16040452239)) (node (lf 6107602973) (lf 113256140750900) (lf 6107602973) (lf 6107602973)) (node (lf 2056315) (lf 1004411581708681284) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 10939531308) (lf 1098997067341004836) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1080949679992438812) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241477) (lf 117654187327572) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 972854494452875272) (lf 3293453) (lf 3293453))) (node (node (lf 3959644171) (lf 119852807913507) (lf 9003074055346641010738) (lf 3959644171)) (node (lf 99740291233316286277107722) (lf 100059182432296) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722466349) (lf 1004396184787566604) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522875) (lf 8560199052099731406856) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 738671706507608084) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 702645107706527768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704818709) (lf 119852807913516) (lf 5704818709) (lf 5704818709)) (node (lf 112434676557187077582389332) (lf 1044957720237375526) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 112710479093899) (lf 107212853116956) (lf 7231871364596804927524) (lf 112710479093899)) (node (lf 102816619585683) (lf 8855274908481676066840) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492374438240485404) (lf 1135043453861691444) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 2072701) (lf 1004418178912763974) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 981891932828155950) (lf 1098969576328593446) (lf 83418980732527781374738436)) (node (lf 516155) (lf 7527109337371195686940) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 1135024762163822678) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 6125057697579801018376) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 1135026965952036954) (lf 118761349333048) (lf 10477894764999764770828)) (node (lf 5167996997) (lf 1116992771199516712) (lf 5167996997) (lf 5167996997)) (node (lf 1135037413930598604) (lf 1044957718492545036) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3457353) (lf 7305577262904345001996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 765693304271880212) (lf 11208351879)) (node (lf 1400875) (lf 918817891967893528) (lf 1400875) (lf 1400875)) (node (lf 8191327264458147414166) (lf 95663149187118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 1062942977796333610) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745239183) (lf 95668450738216) (lf 7305712384087305895972) (lf 11745239183)) (node (lf 64324987297813) (lf 1134990677303263256) (lf 64324987297813) (lf 64324987297813)) (node (lf 942183) (lf 1080966172667183162) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 1062972121162809418) (lf 1007711) (lf 1007711))) (node (node (lf 5838659603) (lf 918841538581725238) (lf 118758664765482) (lf 5838659603)) (node (lf 125358017388738) (lf 1134992876326518812) (lf 125358017388738) (lf 125358017388738)) (node (lf 8121032745) (lf 738665112055087112) (lf 8121032745) (lf 8121032745)) (node (lf 3211559) (lf 9002758780282980319240) (lf 3211559) (lf 3211559))) (node (node (lf 778255) (lf 9297843639466133225488) (lf 8560235113882099269700) (lf 778255)) (node (lf 15906480325) (lf 119852807913512) (lf 15906480325) (lf 15906480325)) (node (lf 16040911023) (lf 891794096455729172) (lf 16040911023) (lf 16040911023)) (node (lf 3293523) (lf 9002749775282748817420) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1044912086343680012) (lf 1138821)) (node (lf 1351843) (lf 79170474704912) (lf 8707908153360427843666) (lf 1351843)) (node (lf 13826097296) (lf 95663149137964) (lf 13826097296) (lf 13826097296)) (node (lf 1974505) (lf 1004410480049553444) (lf 1974505) (lf 1974505))) (node (node (lf 1138699) (lf 107212584583192) (lf 1098959680723943444) (lf 1138699)) (node (lf 1351139264859291660) (lf 783709901536215064) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003407790235) (lf 963870381587218484) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872496543863466164280) (lf 111057050353720) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731940489) (lf 138551552344104) (lf 9002893903664964468772) (lf 9731940489)) (node (lf 31339772715033) (lf 1116978477548240924) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315726437) (lf 9150666036628746534988) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1099005860212703327) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345582600) (lf 112161125564492) (lf 1098976173398360114) (lf 10330428900450345582600)) (node (lf 7047012421) (lf 131948911886376) (lf 7047012421) (lf 7047012421)) (node (lf 15906726059) (lf 1044957718224109576) (lf 15906726059) (lf 15906726059)) (node (lf 3326259) (lf 1062924286098341896) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 8560235083095773691916) (lf 1409359877)) (node (lf 125355399856260) (lf 9298077826646756917264) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089990970954113218) (lf 102260219002924) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 1004400584578973734) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 981891931351760920) (lf 8560235087493820203028) (lf 1155085)) (node (lf 1071952929991475342) (lf 1080947480969248792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510256205) (lf 6443139124) (lf 6510256205) (lf 6510256205)) (node (lf 8255266875) (lf 1004418178778546244) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161207443) (lf 136352529055788) (lf 765703199876530214) (lf 14161207443)) (node (lf 12550758555) (lf 783712102706954268) (lf 12550758555) (lf 12550758555)) (node (lf 15906676901) (lf 1117012562409111636) (lf 15906676901) (lf 15906676901)) (node (lf 3440913) (lf 6051198663690790535176) (lf 3440913) (lf 3440913))) (node (node (lf 10537361547) (lf 131952334995540) (lf 118760409694264) (lf 10537361547)) (node (lf 113813212455051) (lf 5637570600) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016824881924623630434348) (lf 122604942196748) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195205) (lf 9002956938666584981512) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 7748371182666264117268) (lf 11074183301)) (node (lf 31338833174537) (lf 7600761203478323494936) (lf 31338833174537) (lf 31338833174537)) (node (lf 12618104422856248672278) (lf 138546787287084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676543674628493180980) (lf 1099000915765919782) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7526974222789667537028) (lf 878304192388087836) (lf 8707610890496253411364) (lf 7526974222789667537028)) (node (lf 1089971177395601554) (lf 8855355973274968883224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 794719) (lf 927841585239539766) (lf 794719) (lf 794719)) (node (lf 8389566573) (lf 1044957722384859206) (lf 8389566573) (lf 8389566573))) (node (node (lf 83418980840616371656237060) (lf 1135002774548742190) (lf 9002893904764476096550) (lf 83418980840616371656237060)) (node (lf 565315) (lf 7896125283639350624284) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1135026961187078234) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 7231862342004387381256) (lf 3490077) (lf 3490077))) (node (node (lf 10537312397) (lf 138549404860512) (lf 127557845188664) (lf 10537312397)) (node (lf 5167996941) (lf 1116994970222805032) (lf 5167996941) (lf 5167996941)) (node (lf 7584211047) (lf 1099000914021089292) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 8707529812508821061644) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 107212047745040) (lf 9002776801278559600660) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 981868287690604568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 136903762043033) (lf 918829987132964910) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130803) (lf 882803389875388466) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 102265520603176) (lf 8560090981101837107236) (lf 11745222791)) (node (lf 65424633258023) (lf 9150548914451132366872) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 927853679062138956) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 122610043732050) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282175639) (lf 981884785264377910) (lf 7305793452179133595690) (lf 12282175639)) (node (lf 1026932878448541828) (lf 9298140883638609985564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 765686709819359240) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457321) (lf 972870987127537672) (lf 3457321) (lf 3457321))) (node (node (lf 1826971) (lf 7526974222785304559632) (lf 8707908145663846449220) (lf 1826971)) (node (lf 1062962225558880396) (lf 138546787287080) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 945837291984273428) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473751) (lf 8707610877302113878028) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3506539) (lf 7453367388276404027404) (lf 1138823)) (node (lf 1351717) (lf 783705505637187600) (lf 1099005866923688040) (lf 1351717)) (node (lf 16107798672) (lf 112155286732844) (lf 16107798672) (lf 16107798672)) (node (lf 7986896947) (lf 1004413778584485924) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033385995) (lf 878297595049787416) (lf 972885281584218132) (lf 5033385995)) (node (lf 11142328850567594852390) (lf 7600842268271616311320) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1126021967331803290) (lf 102261024309300) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905775554777) (lf 14496292920) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 100066497314860) (lf 9002902910864219226148) (lf 1204243)) (node (lf 66524279119913) (lf 819740897712635932) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852630117) (lf 1135020364117213262) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 6051162634893771505672) (lf 3285391) (lf 3285391))) (node (node (lf 119307280490633) (lf 963883580894396494) (lf 8560181060790966075442) (lf 119307280490633)) (node (lf 180326886850628) (lf 819750793317302312) (lf 180326886850628) (lf 180326886850628)) (node (lf 16846250155) (lf 1099000913752653832) (lf 16846250155) (lf 16846250155)) (node (lf 3473719) (lf 972885280778911752) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 1062968268711362572) (lf 2483134469)) (node (lf 56628540153895) (lf 1080943082922999824) (lf 56628540153895) (lf 56628540153895)) (node (lf 8929206034056095482002) (lf 981896874993221676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 1004411579695415334) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 42334217707533) (lf 1135014318682636312) (lf 1062968269248233492) (lf 42334217707533)) (node (lf 1974417) (lf 819738701508034584) (lf 1974417) (lf 1974417)) (node (lf 6510190621) (lf 117654187327540) (lf 6510190621) (lf 6510190621)) (node (lf 16980599003) (lf 1044957722250641476) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 7748434242956652068902) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 927827290380206108) (lf 138001260109979) (lf 138001260109979)) (node (lf 9003074085041038983332) (lf 138546787385428) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178773) (lf 7231790284410349322248) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 981902379597906006) (lf 945864778902454328) (lf 14698111123)) (node (lf 120410416439435) (lf 131948911951912) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639757) (lf 1004411577950584844) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342661) (lf 8707908112678497615880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3383707) (lf 9002749779680795328532) (lf 1105927)) (node (lf 57728185999397) (lf 702645111196188696) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311441748119) (lf 1135026961187029036) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863588) (lf 1004411579963850794) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095555379332) (lf 981891931620196380) (lf 7231889378995314442276) (lf 918820095555379332)) (node (lf 31339638579221) (lf 927825092565123096) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827035) (lf 1116992771199762486) (lf 1827035) (lf 1827035)) (node (lf 16980599021) (lf 1099000917913403462) (lf 16980599021) (lf 16980599021))) (node (node (lf 702645114753925252) (lf 113260637044788) (lf 8707908129171172032550) (lf 702645114753925252)) (node (lf 1614019) (lf 9298077833243826683932) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 9298276037806919712880) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 8560027915313891016712) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 5756068777307456864272) (lf 1099005860212703288) (lf 270351)) (node (lf 59928551661581) (lf 1080976068271767592) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 1004393986301149204) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 6567779557548658819084) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541666230281) (lf 837759150552727568) (lf 7748434233061047418900) (lf 22541666230281)) (node (lf 102816082649227) (lf 1134990677302902808) (lf 102816082649227) (lf 102816082649227)) (node (lf 136354006220952) (lf 963865983540953134) (lf 136354006220952) (lf 136354006220952)) (node (lf 16577880279) (lf 1004413779524010034) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 113262784528424) (lf 891802890870915108) (lf 1187857)) (node (lf 100617327796375) (lf 1116976278525444120) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 981896874993287244) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 1062972121699680338) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 8707755008982864412714) (lf 12282159239)) (node (lf 6912925767) (lf 9298239962830412316700) (lf 6912925767) (lf 6912925767)) (node (lf 136355549880550) (lf 122604673761288) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309867) (lf 801715504221143048) (lf 3309867) (lf 3309867))) (node (node (lf 122056126677134) (lf 79168327188496) (lf 1062968272603676742) (lf 122056126677134)) (node (lf 13893198023) (lf 119853210615848) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 1044916484390510612) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293533) (lf 972870987395973132) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 8560090967907697573900) (lf 155653)) (node (lf 6509830169) (lf 1116971880478474256) (lf 8707809069770579001418) (lf 6509830169)) (node (lf 131405532717255) (lf 138546787385384) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194349) (lf 747687704472633380) (lf 16175194349) (lf 16175194349))) (node (node (lf 84122371432583) (lf 981891930814890000) (lf 882786895388934164) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 927825091356885016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8255135827) (lf 963865984212058158) (lf 8255135827) (lf 8255135827)) (node (lf 9150697582724241866934) (lf 1044957721042681906) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784716) (lf 13087014952) (lf 1062939679261130788) (lf 1224996691971784716)) (node (lf 135252212596902) (lf 85765396955164) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990891) (lf 8043744298613848326220) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 127558315868264) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759285257) (lf 107214866743354) (lf 8707908131370195288106) (lf 31337759285257)) (node (lf 127008023109831) (lf 102258474057768) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 909801897895477256) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 9002812823478508863496) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3342701) (lf 972886380558991372) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 79171280076816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 102158438020456222141603906) (lf 131948911951916) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 1044925280483532836) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 918841536568459288) (lf 8560181044298291658772) (lf 13624254603)) (node (lf 16040452267) (lf 9150368770466037219352) (lf 16040452267) (lf 16040452267)) (node (lf 6510305309) (lf 1080976068271767604) (lf 6510305309) (lf 6510305309)) (node (lf 136905708437720) (lf 134148203995192) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570256915) (lf 117658683621420) (lf 9002956954059747770404) (lf 5570256915)) (node (lf 11584834533905444192282) (lf 963856087935975452) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6778560549) (lf 1135020364117311566) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 7305541231908302716936) (lf 3178761) (lf 3178761))) (node (node (lf 118757524668552) (lf 1117005968225271886) (lf 1098997068280528946) (lf 118757524668552)) (node (lf 99740291233317385855918146) (lf 1080959575597105192) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792478765) (lf 747674510333100044) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440955) (lf 8707754990291166740488) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 6125057704176870785044) (lf 9463472261)) (node (lf 1035927981531652258) (lf 9150666003643397701648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734814781461) (lf 113255335444524) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306044981) (lf 118758396649510) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 81000834017453136398098442) (lf 783715955829489692) (lf 6272640672762163413028) (lf 81000834017453136398098442)) (node (lf 63225878454323) (lf 837753099212242968) (lf 63225878454323) (lf 63225878454323)) (node (lf 8389238813) (lf 136347495694388) (lf 8389238813) (lf 8389238813)) (node (lf 16846250171) (lf 909835982755938374) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801155093) (lf 963865988708352046) (lf 118758396330022) (lf 46732801155093)) (node (lf 16980074653) (lf 1116978477548339228) (lf 16980074653) (lf 16980074653)) (node (lf 6912794663) (lf 9298140915524447191126) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 8559955857719852957704) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 1080983770423492698) (lf 118760812396600) (lf 1286173)) (node (lf 8634058123378647646346) (lf 963870381587218472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135039063399416036) (lf 118756651819020) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293511) (lf 6567707499954620760076) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 119859854393379) (lf 8560036929110215540756) (lf 10134560903)) (node (lf 10920940888539839889416) (lf 83566373699608) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 118211661586583) (lf 1135039055815114796) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555110105316) (lf 122610043404330) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5301723147) (lf 1135014318951071772) (lf 9002776810074652622884) (lf 5301723147)) (node (lf 31339638464533) (lf 83569326850072) (lf 31339638464533) (lf 31339638464533)) (node (lf 876645) (lf 927843783457488954) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 1044946171204460618) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 6442999860) (lf 891806189405798442) (lf 1237015)) (node (lf 5704884293) (lf 85768350105628) (lf 5704884293) (lf 5704884293)) (node (lf 8121098345) (lf 1004379691844468744) (lf 8121098345) (lf 8121098345)) (node (lf 3309861) (lf 972868788104249352) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 684626313834856464) (lf 8560199085085080240196) (lf 188431)) (node (lf 130305886871749) (lf 1080977167783411752) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 81370236256276) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 972867688861040652) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 909804095509299212) (lf 286739)) (node (lf 319523) (lf 819734300642869264) (lf 9003074068540780544074) (lf 319523)) (node (lf 16174932113) (lf 95661001654316) (lf 16174932113) (lf 16174932113)) (node (lf 16175177961) (lf 1004400584444756004) (lf 16175177961) (lf 16175177961))) (node (node (lf 83572078723204) (lf 1134996725959720976) (lf 118757188370452) (lf 83572078723204)) (node (lf 59926403915789) (lf 1080947480969183256) (lf 59926403915789) (lf 59926403915789)) (node (lf 138003407855819) (lf 9150666020136072118318) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077753) (lf 122608700391480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956877) (lf 131954482479144) (lf 972885282657959972) (lf 9731956877)) (node (lf 31339772813353) (lf 85767544438812) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 1080976068271931468) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 134155385634932) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345598996) (lf 112163272949836) (lf 118759201636402) (lf 10330428900450345598996)) (node (lf 1035941177349128326) (lf 117653515894824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 118756383383560) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 945830694041878536) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 8560199054298754662412) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 837748701165731856) (lf 11074289796) (lf 11074289796)) (node (lf 102158438020456222074355730) (lf 100062001020972) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 1098968476817285156) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 107212584943640) (lf 8707773011286746021908) (lf 13624369291)) (node (lf 96218744414351) (lf 83568521281560) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389353549) (lf 1135020364117164084) (lf 8389353549) (lf 8389353549)) (node (lf 8389615707) (lf 909834883244310596) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 13087014956) (lf 8707908128071660404772) (lf 12013707411)) (node (lf 12550824107) (lf 1116978477548273692) (lf 12550824107) (lf 12550824107)) (node (lf 15638241445) (lf 1135024762163740756) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 8559919828922833928200) (lf 3326221) (lf 3326221))) (node (node (lf 6107389979) (lf 119859854393428) (lf 891820483057057848) (lf 6107389979)) (node (lf 99740291233317385788735498) (lf 102258474123304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792233005) (lf 801717705861644300) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 8707773004689676255240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7231862348601457147924) (lf 10000375941)) (node (lf 31338833174565) (lf 6420169582758764707864) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852433429) (lf 6443139116) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389300) (lf 1062940778773078054) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112710479126669) (lf 819744752848519196) (lf 7305658340891777351716) (lf 112710479126669)) (node (lf 133602945163411) (lf 9297996766251510611992) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839492374438240419868) (lf 837769591886659638) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 68727732084845) (lf 118760544133190) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980840616371656237074) (lf 107214061436974) (lf 7305793449980110340134) (lf 83418980840616371656237074)) (node (lf 516151) (lf 837755298235498524) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 9150666042126304673878) (lf 15638257831) (lf 15638257831)) (node (lf 3244315) (lf 6272631650169745866760) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 131954482479200) (lf 1044950569250865208) (lf 86322065875085)) (node (lf 59928551710789) (lf 1135007169977434152) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399366860) (lf 1062926485121916940) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3490121) (lf 7453151215494289850380) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 7231889370199221420052) (lf 13355835527)) (node (lf 32438747504683) (lf 927825091356852248) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798002144061571222) (lf 95663954493486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1062972119015325738) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 107214061027368) (lf 7453286336677250744356) (lf 13892722831)) (node (lf 11363716797751741530148) (lf 8043744270026546003992) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 942187) (lf 1135009369000935482) (lf 942187) (lf 942187)) (node (lf 974959) (lf 1098989367538212938) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 927841589735833654) (lf 1044928579018096682) (lf 5838921751)) (node (lf 112163408068740) (lf 8043744272225569259548) (lf 112163408068740) (lf 112163408068740)) (node (lf 108807751488355205487820840) (lf 1004392885984198664) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 765686707202113544) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 702640709391581200) (lf 9002956971651933814852) (lf 86441664369572614215221262)) (node (lf 13758931085) (lf 6443139112) (lf 13758931085) (lf 13758931085)) (node (lf 16040714415) (lf 1004411578487455764) (lf 16040714415) (lf 16040714415)) (node (lf 3342675) (lf 6272640659568023879692) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1062926485121597452) (lf 1204357)) (node (lf 1368227) (lf 79171280011280) (lf 9003056058540317540434) (lf 1368227)) (node (lf 131955221430416) (lf 95663954444332) (lf 131955221430416) (lf 131955221430416)) (node (lf 1990771) (lf 891802892548751396) (lf 1990771) (lf 1990771))) (node (node (lf 1006739467) (lf 89620398571544) (lf 7305793440084505690132) (lf 1006739467)) (node (lf 1351139264859242508) (lf 6715398552731947221016) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1126021967331868874) (lf 100062001020980) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872528070710259417144) (lf 122609103093816) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731940489) (lf 95668450738220) (lf 972886382169604132) (lf 9731940489)) (node (lf 66524279136297) (lf 1134992876326158364) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 9298239989218691383372) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1099005867393450088) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 112163273048140) (lf 7305793456577180106802) (lf 84122774184073)) (node (lf 4765294601) (lf 136347495268392) (lf 4765294601) (lf 4765294601)) (node (lf 16040943819) (lf 1062924286098661384) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 1098953083654176776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 8707809035685718540300) (lf 2483101701)) (node (lf 1368103) (lf 927820694518611984) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 927853678659469356) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 122606687027238) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143932939) (lf 89620398997528) (lf 8707809040083765051412) (lf 42333143932939)) (node (lf 1433745) (lf 1134990677303001112) (lf 1433745) (lf 1433745)) (node (lf 8389402709) (lf 131948912214068) (lf 8389402709) (lf 8389402709)) (node (lf 8255135803) (lf 118760409915460) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 138549404860460) (lf 8560054953404329705510) (lf 12013756563)) (node (lf 16845856939) (lf 9297942725255005323292) (lf 16845856939) (lf 16845856939)) (node (lf 16443547845) (lf 1135026961187029076) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 6124985639985762959368) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 131954482479188) (lf 1044942872669356088) (lf 12550643867)) (node (lf 129207314784459) (lf 117653515960360) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824868412175078228012) (lf 882782499154460684) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227973) (lf 1044953869933412360) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 972867689397911572) (lf 13221666949)) (node (lf 57728185999399) (lf 702645110390882328) (lf 57728185999399) (lf 57728185999399)) (node (lf 12618104422856248573974) (lf 117654187327532) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434676557187076642734132) (lf 122606955462698) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 918813498284261508) (lf 107212853379100) (lf 9002758795676143108132) (lf 918813498284261508)) (node (lf 1089973376418857106) (lf 9150503878454858579992) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778331) (lf 981884780365381686) (lf 778331) (lf 778331)) (node (lf 14020102025499227619436) (lf 1062958370959122502) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86321931657363) (lf 100066497314868) (lf 8560181054193896308774) (lf 86321931657363)) (node (lf 581699) (lf 8043699236229295472668) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 9298239996915272777818) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 7305649318299359805448) (lf 3359007) (lf 3359007))) (node (node (lf 86321998758028) (lf 138551552344160) (lf 129756868476984) (lf 86321998758028)) (node (lf 59928551710733) (lf 112155823800360) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 738671709124853780) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 9002677717688710758412) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 783715955024183312) (lf 801722101290909716) (lf 1122313)) (node (lf 90068884532267570048622626) (lf 83569326489624) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16644776150) (lf 927837186387722286) (lf 16644776150) (lf 16644776150)) (node (lf 16712130791) (lf 1004410480989077554) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 112161125400616) (lf 8707664933691781955620) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 981868288093667352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925349) (lf 8043708269816829296716) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 1044950569250971730) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 981891933365026870) (lf 8560172049193664806954) (lf 14429659287)) (node (lf 1630279) (lf 1080949679992864796) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 801715506838388744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522857) (lf 8560054936911655288840) (lf 3522857) (lf 3522857))) (node (node (lf 1237135) (lf 702640712344371216) (lf 9003056050843736145988) (lf 1237135)) (node (lf 1695823) (lf 117654187327528) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 1004418175557320724) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178845) (lf 765688906225369100) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 972885281047347212) (lf 1204359)) (node (lf 29140078370853) (lf 837748699420852240) (lf 1099008065946943596) (lf 29140078370853)) (node (lf 1728595) (lf 113254932578348) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 945846088077295652) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033517067) (lf 107212584681496) (lf 8560172037099036901396) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 783709903683698712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956382669815962) (lf 1135009369000722484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 14967046200) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812111379) (lf 102265520603180) (lf 7748542328248197529636) (lf 1812111379)) (node (lf 66524279119897) (lf 837755296490553372) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693637) (lf 963883576398102606) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 6124949611188743929864) (lf 3293443) (lf 3293443))) (node (node (lf 84122707067016) (lf 963883583041880142) (lf 9002902918560800620594) (lf 84122707067016)) (node (lf 180326886850568) (lf 918829986595848232) (lf 180326886850568) (lf 180326886850568)) (node (lf 15772246187) (lf 666609717040283660) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 8560172030501967134728) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3342709) (lf 1098997065730392076) (lf 4630618117)) (node (lf 56628540137479) (lf 1134986279256752144) (lf 56628540137479) (lf 56628540137479)) (node (lf 5704933445) (lf 112156629106732) (lf 5704933445) (lf 5704933445)) (node (lf 68727329415221) (lf 909818390569893926) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217805837) (lf 89620666974236) (lf 1098997066267262996) (lf 42334217805837)) (node (lf 16107552912) (lf 8855256894083166552088) (lf 16107552912) (lf 16107552912)) (node (lf 8389402653) (lf 119853210615860) (lf 8389402653) (lf 8389402653)) (node (lf 16980598971) (lf 1062957271447494724) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 878301994572759086) (lf 8560090982201348735014) (lf 1220629)) (node (lf 138001260044443) (lf 85767544537116) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 1117024657037197396) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7305577260705321746440) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 117658683703382) (lf 118760543928376) (lf 12550627467)) (node (lf 129206509461643) (lf 138546787024936) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104396091621) (lf 909804096918732812) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 9003056017858387312648) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 6567788569145960087572) (lf 2617319431)) (node (lf 57727112224777) (lf 8855139800492854706200) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804250415303) (lf 131948912312364) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863588) (lf 909820589593149482) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 89620667432988) (lf 7305676355290286866468) (lf 1171471)) (node (lf 64325255864371) (lf 8855364980474223640600) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827031) (lf 1135007169977679926) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 945866978798223434) (lf 16980549869) (lf 16980549869))) (node (node (lf 85772108734610) (lf 5637570595) (lf 9003074048749571244070) (lf 85772108734610)) (node (lf 1630403) (lf 927827290783072284) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 122606552866852) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 8707601867903835865096) (lf 3178789) (lf 3178789))) (node (node (lf 778273) (lf 684626310882066448) (lf 1099008059235991608) (lf 778273)) (node (lf 7315496973) (lf 1117004865827602472) (lf 7315496973) (lf 7315496973)) (node (lf 16175194347) (lf 765693306889125908) (lf 16175194347) (lf 16175194347)) (node (lf 3440975) (lf 738667308461096972) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1677860873) (lf 927831143100301328) (lf 972875385979420692) (lf 1677860873)) (node (lf 129205167055019) (lf 783709901133545496) (lf 129205167055019) (lf 129205167055019)) (node (lf 136354006220952) (lf 95663954755630) (lf 136354006220952) (lf 136354006220952)) (node (lf 16577880247) (lf 1004418177570586674) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 10939433000) (lf 909817289648832548) (lf 9346855575561)) (node (lf 135801968418983) (lf 1134990677303361560) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 112156629172300) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 1098993765584724050) (lf 2023647) (lf 2023647))) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 9002902914162754109482) (lf 14429642887)) (node (lf 5839052807) (lf 9298275991627431346204) (lf 5839052807) (lf 5839052807)) (node (lf 136355549880548) (lf 882780300131205128) (lf 136355549880548) (lf 136355549880548)) (node (lf 3326251) (lf 7231925392399170682888) (lf 3326251) (lf 3326251))) (node (node (lf 2214830105) (lf 819734300642836496) (lf 8707908146763358076998) (lf 2214830105)) (node (lf 16040714443) (lf 1117012562409111592) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 1044957719029415956) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342685) (lf 8560054939110678544396) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 9002812825677532119052) (lf 90119)) (node (lf 6509830161) (lf 1134986279256391696) (lf 9002956974950468698186) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 1117024657037197352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 1004393987374891044) (lf 16175194345) (lf 16175194345))) (node (node (lf 684626317392527492) (lf 89619862126608) (lf 891794094777892884) (lf 684626317392527492)) (node (lf 24741897609229) (lf 83568521216024) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586587) (lf 8855401021365870575662) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 1099000916571226162) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784712) (lf 131948911853603) (lf 1098968476816965668) (lf 1224996691971784712)) (node (lf 135252212596886) (lf 819740897712603164) (lf 135252212596886) (lf 135252212596886)) (node (lf 1925315) (lf 963882476886474828) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 129756868477023) (lf 8658067553) (lf 8658067553))) (node (node (lf 31338296188937) (lf 1135009371618508858) (lf 9003074050948594499626) (lf 31338296188937)) (node (lf 118211393151111) (lf 112155286667304) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266891) (lf 1004413776705437704) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 882780298319167496) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3285391) (lf 8560181039900245147660) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1080943082922737680) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102157552558725185994768402) (lf 138546787024940) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 1044957720103157796) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 927831143637172248) (lf 8707754996888236507156) (lf 11476787339)) (node (lf 11745419407) (lf 9297942723055982067736) (lf 11745419407) (lf 11745419407)) (node (lf 6107603021) (lf 1135019264605519924) (lf 6107603021) (lf 6107603021)) (node (lf 136905708339416) (lf 134155384815672) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5570453523) (lf 117660831105068) (lf 1044953871812460580) (lf 5570453523)) (node (lf 11585104751532957909034) (lf 981870486713892892) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906709733) (lf 9150666037728258162766) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 7453115184498247565320) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1135020366734786638) (lf 8707908135768241799218) (lf 1269787)) (node (lf 99739700883462732043010058) (lf 1116988373152940072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 1004393985764278284) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473723) (lf 9002902895471056437256) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 6272631656766815633428) (lf 10000343173)) (node (lf 1035923583015338118) (lf 9298275985030361579536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135158293) (lf 113256140750892) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 122610043371558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000834017453136196747268) (lf 878297595318222876) (lf 6567788577942053109796) (lf 81000834017453136196747268)) (node (lf 92487031301390908245950482) (lf 7896044216647034552344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492374438240485452) (lf 138546787385396) (lf 12839492374438240485452) (lf 12839492374438240485452)) (node (lf 16846119099) (lf 1004413780866187334) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801187861) (lf 963877534318641198) (lf 1044926379994841126) (lf 46732801187861)) (node (lf 2072733) (lf 1134992876326256668) (lf 2072733) (lf 2072733)) (node (lf 16040927463) (lf 1080981565830070358) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 8707529810309797806088) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 1117012567442522202) (lf 1062960569982206008) (lf 15944730714125)) (node (lf 8634058124478159274122) (lf 100062001020968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218402152652) (lf 122610043158540) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342663) (lf 666609714423037964) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 10939531331) (lf 9002758786880050085908) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 819738698689347608) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804116066455) (lf 1135043453861691436) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1044928579018416170) (lf 2023543) (lf 2023543))) (node (node (lf 5301723143) (lf 10939105320) (lf 801730897383931940) (lf 5301723143)) (node (lf 64325255864357) (lf 1080947480969510936) (lf 64325255864357) (lf 64325255864357)) (node (lf 942181) (lf 981886979388637242) (lf 942181) (lf 942181)) (node (lf 1056863) (lf 1044957722653294666) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 138551552344116) (lf 909820588183715882) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 1080949679992766492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 666607518017028104) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 8560036922513145774088) (lf 3326245) (lf 3326245))) (node (node (lf 516119) (lf 684626314640162832) (lf 8707773037675025088580) (lf 516119)) (node (lf 112713566560397) (lf 1117005965339246632) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 882786897200971796) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 8560027917512914272268) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 945832893065134092) (lf 77978150488493595035746308)) (node (lf 352291) (lf 837748699420786704) (lf 1062968273408983122) (lf 352291)) (node (lf 16174915729) (lf 918829986595848236) (lf 16174915729) (lf 16174915729)) (node (lf 16175177961) (lf 122606552809508) (lf 16175177961) (lf 16175177961))) (node (node (lf 83572548509830) (lf 1135014318145765392) (lf 1044916484390191124) (lf 83572548509830)) (node (lf 1351104630041640972) (lf 1116976278525018136) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410684874907) (lf 918834384642424884) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515496) (lf 108858027065400) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956873) (lf 136347495456808) (lf 8560172045895129923620) (lf 9731956873)) (node (lf 31339772813337) (lf 85768349745180) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929278100447367282850) (lf 1117004865827766348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 1062977062656868447) (lf 3162371) (lf 3162371))) (node (node (lf 10330428896601853558792) (lf 963882483530252364) (lf 1044932977064607794) (lf 10330428896601853558792)) (node (lf 1035945575395639430) (lf 119852807585832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 122610043125768) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 118756383064072) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3457393) (lf 8707773006888699510796) (lf 1089541)) (node (lf 15302172834) (lf 918813494458548240) (lf 15302172834) (lf 15302172834)) (node (lf 133605092909203) (lf 1116992771199516716) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 1099000915631702052) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 963859940656201752) (lf 9002920916466635718676) (lf 13624500363)) (node (lf 131403384971407) (lf 963853888912785432) (lf 131403384971407) (lf 131403384971407)) (node (lf 6107537437) (lf 117653516222516) (lf 6107537437) (lf 6107537437)) (node (lf 8389615675) (lf 1004413780731969604) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 131952334995500) (lf 9003056033251550101540) (lf 14161191059)) (node (lf 12550824091) (lf 1134992876326191132) (lf 12550824091) (lf 12550824091)) (node (lf 16443613413) (lf 119853210615892) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 8707493781512778776584) (lf 3375377) (lf 3375377))) (node (node (lf 85232590957988797898440714) (lf 6443139107) (lf 909834881834975288) (lf 85232590957988797898440714)) (node (lf 120410416455883) (lf 112155286732840) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824881924623630630988) (lf 1004400582834143244) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3547567) (lf 9002920909869565952008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 7305649324896429572116) (lf 11074117765)) (node (lf 22542605918217) (lf 6715317487938654404632) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 131948912214060) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582258228) (lf 1062972118746890278) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 112710479093893) (lf 878301993364799516) (lf 972868789983297572) (lf 112710479093893)) (node (lf 837769598262853778) (lf 918817892505059352) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492371139302883356) (lf 918834385179476022) (lf 12839492371139302883356) (lf 12839492371139302883356)) (node (lf 70926889558125) (lf 122610043633734) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83418980840614172431630340) (lf 1080959579020197934) (lf 7748515307749944885286) (lf 83418980840614172431630340)) (node (lf 516143) (lf 7600977378459460927516) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 1080983764853325914) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 6567779555349635563528) (lf 3391773) (lf 3391773))) (node (node (lf 10537361557) (lf 136350381572192) (lf 1062964968028782648) (lf 10537361557)) (node (lf 42336231399437) (lf 102260219002920) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1062972117002059788) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 7748299120674179547148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 107212047712272) (lf 7748398204264028389396) (lf 11208417415)) (node (lf 32438613270539) (lf 83568521183256) (lf 32438613270539) (lf 32438613270539)) (node (lf 9076798002144061472918) (lf 819750795330633774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 1098971775352168490) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 13086654504) (lf 7748434241857140441124) (lf 11745222795)) (node (lf 1499191) (lf 963853889584152600) (lf 1499191) (lf 1499191)) (node (lf 942115) (lf 963872581281824826) (lf 942115) (lf 942115)) (node (lf 974943) (lf 1099000918181838922) (lf 974943) (lf 974943))) (node (node (lf 10268893331) (lf 927848737836482614) (lf 1062942977796014122) (lf 10268893331)) (node (lf 1026932878448541828) (lf 963856088607408156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803303) (lf 747672311309844488) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375401) (lf 7231889363602151653384) (lf 3375401) (lf 3375401))) (node (node (lf 1269911) (lf 702640709660016656) (lf 1044953873959944260) (lf 1269911)) (node (lf 15906480269) (lf 131948912214056) (lf 15906480269) (lf 15906480269)) (node (lf 8855513644349823500462) (lf 909808494965243924) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359063) (lf 747674507715854348) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1098955282677432332) (lf 1335429)) (node (lf 1400995) (lf 1116971880478507024) (lf 9003074072938827055186) (lf 1400995)) (node (lf 131955221430416) (lf 100059182432300) (lf 131955221430416) (lf 131955221430416)) (node (lf 7852679251) (lf 1004411579561197604) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885787659) (lf 107212584615960) (lf 7453367392674450538516) (lf 2885787659)) (node (lf 1433647) (lf 6862972505321892069400) (lf 1433647) (lf 1433647)) (node (lf 999919527894007962) (lf 1135007169977434164) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 13872528070710125199416) (lf 115455096930360) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1187981) (lf 107214061027372) (lf 8560181053094384680996) (lf 1187981)) (node (lf 66524279136281) (lf 783712100156801052) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 981897974504915022) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 1099008059235991647) (lf 3252619) (lf 3252619))) (node (node (lf 119307280507029) (lf 1135019264605519907) (lf 8560172053591711318066) (lf 119307280507029)) (node (lf 7047012361) (lf 138546786959400) (lf 7047012361) (lf 7047012361)) (node (lf 16040943787) (lf 1062972116733624328) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 7453367386077380771848) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 9002956940865608237068) (lf 4630585349)) (node (lf 30239724216359) (lf 981863889644453904) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089988771729391762) (lf 112155823800364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 882796792805621798) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 107212585041944) (lf 9002956945263654748180) (lf 24740957921293)) (node (lf 1974447) (lf 6863008534118911098904) (lf 1974447) (lf 1974447)) (node (lf 6510256157) (lf 136347495596084) (lf 6510256157) (lf 6510256157)) (node (lf 16980599027) (lf 122610043617348) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 95668450787374) (lf 801731996895559718) (lf 14161240211)) (node (lf 16845856923) (lf 837755296490618908) (lf 16845856923) (lf 16845856923)) (node (lf 16443547813) (lf 131948912312404) (lf 16443547813) (lf 16443547813)) (node (lf 3490065) (lf 6567707497755597504520) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 136352529055828) (lf 1062957271447273528) (lf 14698127515)) (node (lf 120410282221707) (lf 119852807651368) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016824881924623227781164) (lf 1004410478438940684) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3260741) (lf 1062968268442927112) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 8560027921910960783380) (lf 13221798021)) (node (lf 57727112241161) (lf 7895909108658213191704) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441748167) (lf 119853210615852) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028083) (lf 882798991828877354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918820095555379338) (lf 963877533110681628) (lf 6567806592340562624548) (lf 918820095555379338)) (node (lf 8929061901273685835922) (lf 9298077831044803428376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 100062001266742) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 1062972120894373958) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86321931657349) (lf 107214597963828) (lf 9002956955159259398182) (lf 86321931657349)) (node (lf 614467) (lf 918820092333621276) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1117024657037197408) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 7453223270889304653832) (lf 3473695) (lf 3473695))) (node (node (lf 270363) (lf 1117024662070427760) (lf 134154915053624) (lf 270363)) (node (lf 7315497029) (lf 981896874993221672) (lf 7315497029) (lf 7315497029)) (node (lf 7584210991) (lf 1004392886789505044) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 6125057699778824273932) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271623) (lf 89619861766160) (lf 7231925398996240449556) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 1080947480969150488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564376728) (lf 8855364992568851546158) (lf 14564376728) (lf 14564376728)) (node (lf 16712130775) (lf 891810589130145842) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 112163272884264) (lf 9002812838871671652388) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 9298140881439586730008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 927853679867445324) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 1044957723190165586) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 100066497658934) (lf 8707746001783609655338) (lf 12282159251)) (node (lf 5839118407) (lf 1134992876326617116) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582820) (lf 74771019005960) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162411) (lf 8707628889501600137224) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 702640713149677584) (lf 9003074065242245660740) (lf 1826967)) (node (lf 12322920488879339945998) (lf 1080981565829988392) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 118757188689940) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244381) (lf 7231889365801174908940) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 8560172032700990390284) (lf 1335431)) (node (lf 29139809902597) (lf 918813493921480720) (lf 9003074085033454960744) (lf 29139809902597)) (node (lf 50033618231379) (lf 5637570604) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 1004418176631062564) (lf 8255332403) (lf 8255332403))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 8707745989688981749780) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 7895990173451506008088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510305365) (lf 112155823800372) (lf 6510305365) (lf 6510305365)) (node (lf 136905641238745) (lf 127550328922168) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3422724115) (lf 113260637044780) (lf 8560199067492894195748) (lf 3422724115)) (node (lf 66524279021593) (lf 918820090991181852) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693605) (lf 981897974907617358) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 6272523563778688778248) (lf 3318163) (lf 3318163))) (node (node (lf 972861642219094152) (lf 981897981551394894) (lf 9002920932959310135346) (lf 972861642219094152)) (node (lf 180326886834184) (lf 927837185984806952) (lf 180326886834184) (lf 180326886834184)) (node (lf 9224444023324234301610) (lf 1004384090159480844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 8707745983091911983112) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 8707908114877520871436) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 963849491537641488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852433491) (lf 1080976068271767596) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867109) (lf 1004413778718703654) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 80999653353768227677749252) (lf 85764860043292) (lf 8707908119275567382548) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 9150404799263056248856) (lf 1466419) (lf 1466419)) (node (lf 8389304397) (lf 1080983764853276724) (lf 8389304397) (lf 8389304397)) (node (lf 16846315739) (lf 1062972120760156228) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004497941) (lf 837765199141748782) (lf 9002812839971183280166) (lf 29139004497941)) (node (lf 1126002723126591642) (lf 981870486713958428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047274567) (lf 1135039055815114836) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 7453151213295266594824) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 117660831187030) (lf 1044943972181000248) (lf 14698111115)) (node (lf 8634058124478226456770) (lf 918834384642424872) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091597) (lf 1004413776973873164) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 9003074032256896827400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 747678905762365460) (lf 4764803079)) (node (lf 57728185999369) (lf 9297861658262689251352) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441649815) (lf 136347495694380) (lf 119311441649815) (lf 119311441649815)) (node (lf 138555110105330) (lf 1004413778987139114) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140973579) (lf 107212853477404) (lf 7748398213060121411620) (lf 1140973579)) (node (lf 29140480991253) (lf 9150512885654113337368) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 981884780768084022) (lf 1827023) (lf 1827023)) (node (lf 139105000128748) (lf 1004418179181199434) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 83572884127876) (lf 119859854393396) (lf 801734195918815274) (lf 83572884127876)) (node (lf 1663171) (lf 927827291588378652) (lf 1663171) (lf 1663171)) (node (lf 66527500754985) (lf 122607492390962) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 9002749773083725561864) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 684626311150501904) (lf 972886384317087812) (lf 221207)) (node (lf 13758980293) (lf 1135019264605519912) (lf 13758980293) (lf 13758980293)) (node (lf 16175194343) (lf 1004396185324437524) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 7231862344203410636812) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2751602697) (lf 89619862028304) (lf 8560090972305744085012) (lf 2751602697)) (node (lf 837765199679471754) (lf 83566373732376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16644776088) (lf 1080959575597416494) (lf 16644776088) (lf 16644776088)) (node (lf 16577781975) (lf 118759201955890) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 13086916648) (lf 945846087204667428) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 9150666008041444212760) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990887) (lf 1080976068271833164) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 1099000918718709842) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 102265520816186) (lf 8707809052178392956970) (lf 14429905047)) (node (lf 56630687948871) (lf 95660598984744) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 1004410478170505224) (lf 1925227) (lf 1925227)) (node (lf 3375405) (lf 7305712368694143107080) (lf 3375405) (lf 3375405))) (node (node (lf 2214830097) (lf 918813493921382416) (lf 9003056051943247773766) (lf 2214830097)) (node (lf 13893197967) (lf 1135026961187029032) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200706664) (lf 1062930883168428052) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3318163) (lf 8707628891700623392780) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p39711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c95b87cf23ae144496d8045008e404484682eb252e1ee438f8765252208a414392ab22d54b6e96891010086082c95b87cf23ae144427d84f9005a4b643db87b90e361c7c39e876525ba45ac955822905d64b6a96ec04325ba046c74e82872022042c089908d01a20bac22781c502a14b76105822b25224b6e170908d025a463296cc353252e0d9c8468443025e472a96bc585051616c296ac4f909e60e4c1c791bca5a7060c0a752d189f6012411652c1850a45aa085c1d30252042c06852b789f6004411692b7220200ec9609010a59f03440e681faa59b019403192cb866607ea964c11501a94b1e3da92c5907e207a95bd2b700ce451411391b300d20e4c8de52c38be20af2960c06500c6004474e811301a207440fd4227841a1f3c8eb851109f613d429c853122024754128822704520a2495fc2e1258245aa95bc069237a0e4c8d992b7257714e488052b7803a016c03491bd072646cc29891d50eba1c4440787770ed2019c8a2820d0a7e0d5400887cf23ae144427d84f704a2090417792b722d6161414484f10c32463416b832304f2025c04e9011238a044c1f380d4a56f13d427d8069237a14fc03391450eba1c443b4805b041a094411f829705054ab695687768f9f4afc29b91010a6a46cc0218353041614bc8ea851109f613e427a84f307260e6495d91bd1f1e4234034838d07ea0fec8e283cd256e1f3c8b592ab04520b7c960c285065a4632955c4fb09e6094495547cf8b06027414483a9244e1f3c2b48711103a16c295fc535236614bc8ea92bd86f20f341ed91c5014a404295bd2b7211a4aee29a91b30a52474c27d84f909e63a741c98399237a3e3c034838d008e100c094802ca56f1d9438f87b90a6e440429a91b300860d4c28892b7238a0f342258366a56f14d48d9852923a613e42798393073246f47c783fb00d20e32959c71b1072194a958c52b23a6082c28884fb09f213dc2798e9d2522489c846825d04a201540968f8f228a0b54169806705f6091c197802d01de07ea954d101051a168401d91d70416144427d84f706a60d8c1ed853b25624aa4948822b231a423409682d506460cb48b580970b0a09e43bb87110f6220741b386490b694ac61ed83530a221d9438f87b925614aa610885110a5a14a488091d7051a0b84115463d8d0605fc183437986f2471405780a522d6404431e92a785160a1c8ea8533220118f61bc91c525521ee438f87650f6a1c5c39480a520224adc2888093254e030a1bcd2b706a614442798093004e006c95987b10f6a1ee438887170e3e1f3c407881f0eca4aec8e9852d0a4e14a488091d523ae082c95285830b6a08ac1d4863d07ea13c41c6837923794aee00d801307323e3c95cc11901154ade74e803d008200dc808908d1f1e4a6e050929aa5670d4c28884f30126009c00d92b323ae14bc294853723aa474c880858307264a948de838d07ea0ea43e787110eba207491392b58ad216c2959c3530a224ac62248366a5530d4c28880a5202200f41b392a9237a0e4c8e985290892475a954c4f3004e006c95452af8f9e4ab642587b0a55745141508246a54f0294808803d015e45ac10784f3004e006c9538227220214b48e98393237a4aa61fd838ca54f03ec00d801300fe022c7c752a585120a348b580a32021497e29891d50b060d5c29c91010a6a475c28884f70126009c011925f20220f5414686d324f2207438887cf0756120424184392395497e013801324bd4a8e0e480c6a543006c009808aa53f1f3c425875ca53b00f410782870a4a089a94dc01b0026027c08a8089253306540fd52978a4201042278366a52b18c436382d4a527111c0908150a523148c175822aa51f1a0c0bf846ca51b0544945c7632513209c39e52878f9e212c39352858d321c02941c05106dd4a063a5880b109149fe35d849882c714b4117415d82c600540ae527d81460342048c213042e3d32047c0910022023a93dc57324ef1a7438045b786be49da2d9c5b709ca16ca93cc58307a216d293bc59d015e0f0a93ac0a302570a841414129825604a40fd52738f1e212c41b526786b6499a919c4df0bda101a3b6c21924651c8e391876c8f8b1ffc3e252718de617f442c926f90b620a2936c84b0f9d49ae1ad83728f7b1c443de524f86b6493a934c84b0eed499e1f5853106e549961ad836c903305d40fd47e98e361fa2389c7131031498e30685768f7f1c4c3df52618a5a491292fc3ed06d949761d4925b8ef21dea92cc5b524af1f3c425881ca4ab14ac92652538a5a14e429991f2a49b0d6c926525186b60fb4927c53506e549361f6836ea497184c2bb484d842608b23ebc12d02c11de638f87d68ed71dac4268778a4930d6c1b85241a4823f7c2958fe6a48f212c3b45245842608ca921c12f02c149062968539203d48fe403873590621cd22e6c17902fa00b22e4c5cd09ea172291ec17b02ee00b291dc17102de00b291cc0e1020d48de03982488ccb04b4169465f8cca13dc32f42ad842a0ab413f5235a36610f48e55233825a18a4169523187a60f648d7522f82e6068a916c1b3036e0f12915d22b238e0f6c8d7522b87aa0f3c8db5229889210f48e84fa387260e647d152278416089a912c06b00de07ea911c04d02c148869109223006200d47e05223a4423ccc01d8f18a44300cc01c803f1e35) (ReplayFast.packedGroup 6 0x11c0cd808ca6470d742a5838ca4df08542a682448f0b49bc3c2454381c20a7a179c5430c360bcc27882410e46205a990c59d015e0a12119c2130a6e08ca98fd31d23dd09ce107809704e547e62f585e70a1d47be107809704f1477e8fc91ef072e477a956c28b255947e61cc839523f1406e80d931f0796408292ec28b012e0f5492e531f87a2406a817c3fd078d406e81783d720354c769348726a6371bd4353531982ea11b292ec3570b12497498a5317807a4c4a98ac20f013a09e2989c51d06cd4ab61ed851d0b0a0d4c1078097007a09e495683668f731ffc3dc531183de068a987c121007e0bac22392912516053a39fc7ff0e7d4c363048700845b013c116530b843205c4098824909fe0b4a984c31f0ca11c5e1a983d903924a5c38b93078f761d063d68740a60b015c922530387ae0f647975301889a11047d952ff89fa13fc36452378aae48da97ec5270a9a4b6297dc5d7069e038414e52f98bae16a42fd52f78a3e1614107809725c209dc934875ca5eb1e3c39d52f3a5b21c02978c35d09be13741c852ef813a09da3c7c84b0f1d4bb697685a90b563442976cc3d0b4e3182118c21300a608c2975d2eb0a46147c8fb52eba222146c88952e9827210ea17bc34d05ed091e10a80730552091a973c0a507814b9642d87848e9f21443a752db82ea068a952c66f25494b6635c86b70a1d036e2ca85ee81af035c00980daa5ab085412352cd814a0f0a91bc215246d4b062eb85fca57f175c11b829ea57b02941e252bb8a4e16442e3480990162022955c52d2553013c92252a5869a08dc2eb829f03ca0be292fc6b5035a0ca240fc6c50f9f1774380476989b61b1c380436f80aa0dba39ec63302720b4a38fc6230a1e19d4330471b89e24aac2da471785c6113c08f8150844f1464114412b822a022a085c5110216474c296852b220246cc10580430e3604ac38b822a8257042c8e9852d2202149c8ea85290a5646cc38d82272552404427d84f909ea3a7414492a502564b048b5914505060ccc12782a31f1e0114966811303f648ec043471b8eca1c7c3dc810b23a614ac8d9852723aa0f5c08591d30a5646cc29685290a4e4754954901106a6440402191d70a224a5c846804d03a64b640b047178216474c29591b30a5a14a429391d52552404488091d705d60b84846918d0e2304b41bcc04d03a60582113c10b23a614ac8d9852d2202010c105852923ae149c8ea851109f613d4913822905124a9495f410b82163e3c39e853123aa0de429891d502163e3c38b914500ba150495d910104ba082c92f84fb09ea0a24952916b044e0a0c3ae82970e221da411f437982163e3c38b914500ba150495d910104ba082c3e7925f06f247148eb851109f613dc913875d0e221da440782410e360bbc30c92e705a6463238bc10b1f1e4aec880825d24be144495e853123aa04ac91387610e2e207c1bc91c50f9e475c3699278a5a3045c06a412b89f613d414492a5025645aa95ec10b0e7a3e3a95dc10b1f1e14e439e52b18d7a1c0292fc037006a4aec8d9437986f2042c7c784f909ea497c8d983df07860fec1cb91bca54f4b143b0525f82160e647c747778d761b7a1bcc10b1f1e0de439ec399236513be12e922686f3042c7c780a5202200c4057916b254e1f3c8eb85110a7214c488091d504ba161491387610e2e207c1b6c6d307ba16d2085c7cf23ae13ec27c84f709e6042c00d802301260db427584ed09de185c30c91cb231a0de48d985390a6244048ea92a524be471405780a522d6404401d92b10eba1c443b4877704f21cf4191914505ae0944177824100c246f41c7846508c60c2292fc10b06f2497c8d9437982164b441bc436da57a0db48ea85312366042c968d2d5014a0f2c8e252bd86da475429891b306f2042a1b6c10b06da440429c92bd23654ade27c84f307190db62d0810b0f9e156c10d853b24be0db2955c81d1096203a1b6c55b0b421f3c10d853b02164a948eb8511238a0294808803b06da451439e87770e221d7495892e105c2463239ec10b238a02bc8b58585254a082c049801b09f613cc13b8297048d0db608580a5202200ec057916b0b0a156c2d087cf043614ec952820b0036004c28884f909e6150412892270eba1c4440784f106aa46f41c683b306d91c6e1ab858309e1042e3e791d7256e13ec27c92d122024b6c39e91b3009600b4973810b211a00fc29891d50416144497292ab22d60a2411587630e3620e497152e78c2e18648e5813923194b9696891010216423401f87cf23ae4adc96d820b0a2208a43b1871b10721cf48d9853123aa4b8e369844d0ca5042e3e791d7256e4b4488092db09f613e439e91b3009600b4096918d0c32144429891d5021604bc8e5843f25bd4b0627d84f505124b02085ce9d25c2042c80852e1841600ec146822aa5bf1d8c38d88390da6194a96ec5830b614b6e27d84f905d60b84846918d008e04b4016473da5b61cf402292d587b2404239ed2dd0ec61c6c39e92db25a2440402192b70f9e475c27d84f909e600b408d92d5211a113c0a78393030646f4044838d022a0fec80883cf23894b5608d875d0e221f8c1a987cf23ae04b4097918d23961864221842908a24b5296ed2db07924b44880804304164adc288822904564aac8b5828720224b2602292c8a5b74b44880804306a6)) (q (ReplayFast.packedGroup 6 0x17e62ff86e50bf12d166658347168933162eb8cb784da0a725a2cb45196e33129dcc04924894ede1d083f2a76b038c1fb53b38e6a041a9d8d3a70bf94ebe2948578996f12dc65b53ad8d76126a9d5c5d506ee0fe29d4c0bd0b560a529bbc04924c11d163a7874499974ddc66553a7a73e13829d2c1e106554e8e989808aa74317542fe539f901220ca9cec739020d4e6e3ed872ea733046404753978ad24b029cac5db053d20d62a693308eeb1dd441a5393820e1ce42fe475182121cd43a853918fd21eda9c7c5d50bed4e363f88452a71707d40d153899036200a9b4d23f020d4d3e06681d4a6971df43ac534380a6498299ac72110014c5e03d80b702114c4e031806503f51c7638e8756a61f149c2ba530b820a17ec39cc73910694bf600d8086a5f3205c27852f78a4e4d3a977c0e3020d4b8e024884c8f571eac40652cf84d60caa952c1390c660b52948c011003a058293ac04d259d40be1af902e90c308549a142f3841a0bca42fc2152669217618a92a490b708549b448598e0a4be2428c51b25c50db628d836c909f0f6c98b47cf8d721f3a425c2152695150e1a78542908b05cc985483f842a4bf241cc20b261d20c61a99312905f0a3497b471780821c5a405c58925dd1ffe01f9290844f082c11347e1808a04aa3d7c21724e9088e1058222853b0d3c14e4275841e09d213cc20f04f109de1078276875b0d5c1d642f9869a0be2120c20d048108fe106823e853f0d3c14f4299869e0a621d4c35707510bd61a682f4864f0d2c193429b869e0a6a114c20b0451089610582248457082c11542c984220b221b3c35306cd10a61ac842887070d541c1442586b21092216c3590859109e1ac842687ef13641fb474d8f5e1d323d5c7af0f551dd63d787748e731ebc39c41ed901607b23a9c80b0ea51f3640587e08e6f202c39b47ad90161f323a5c80b0e95003e3d6800e8ecf1eb43b3472d8f5a1cb23c9c7ad0f251c763ff871c8ff71ffc3fd472b8ffe1caa3f5c7ff0fd5209e418882e8fbf20c43ef47cb90621f2a3c5c8310f151e0e41887828ee720c43b94795908a1e523f8c8450fe11f2642287c89037214442747a390a21e8a3c0c8510f01204642d88108e43216c39047ef90b61fba3edc85b0fb51e8642d87a08f2f216c3cb4817904e20e23fcc8270ff11e7e413879e835f20fc0d747f7907e1fda3e9c83f0fa51ca641f87288eb7212c3ad470f90961c3a3f1c84b0fc51bce42f86f2902b2174379481390c21bca408c8590de5162e40d858a89e3204c278480f902213c23adc80f09e11d6640b84f08eaf205427841ed8eb207b23aac75703d91d363ad81ec8e431d540f641af8e9a06ba007c721001d1c7638e800e8e331c6400747158e2a003a387c70f001d4e1e1fd83c6864b0d2c192432986960ca2195c34b0655114e26b845288ab135c22a43f989b20fe21d3c357074d0eae1ab83aa874b0d5c1d2442b86b210aa9b6c21726d90dc61ad8370a4ff136c93f5331842a4cc21b9c35b06e54c6626e9318a6730d8499c422d842608b298ac58926294b9e1af92e6a5d318cc97452bd86be4af294bc353252d4b8628f92e0a52b086494a525f8696497a0b1c21302c54b361af92cc86df0d6c1b7528386b64a0a926c05124994e162959248a707014c426538180aa4992117c213045d101e26f840684ff085c13f4283842e0a0a140c2170501125626d849486d70d6c1b543c786be0f1a1e0c35f07810efe1af83be8ccb0864332443386c210ca124c2150491091610a8244849708541254285842e0a12156c0a705590b3e10c82ce85a70864169443b86c210ea21ac3610869090e10a8242871f0d741c7447189ba11c2237c4dd08dd11b626e846c85af086416b42d184320b4216ac21905a90e461ae8390871b0d741c6438986ba0e221c5c35d07150f0e1af83c2878b0d7c1e2443986c210e2234c4dd08d111ae26e846a893b136c24e449989b6126224bc4db092d126e26d849aa45b0d7c91640f386ba03ca9bfc53325514cbe1b0932ea643085c990537d8a6e08c2947c4dd251d1cf610c873ca4ab014492a537b80aa493a9bcc8050e8f21143a35377996e12d466242478aae091a9bac1cf03f54dce27f865c8ee321143b8534382ea4d0c0cf4799908a1e629b8c06b03f54dbe32891578f7220ea831d06322ad4db615180a705051dbe972876ea6d71cfc41d536980d603bc96a53678aaa153435142b18e020ac40fd40f380e6155c1c840ef81e603bc0165365803213e492253638a02008496a53618cf2453e0b98306886f0d8421b5063a6c2418c227914ea6c3111c2219060a6bf13cc922535d889e111c8f5535b8a4e15e2994d3292216110482644e189a613821b8c04b06e14d6626e8474a6af15342bc53558bbe1774287535382e60c0a9a8c80510872114421534f8a9a15d29a6c047010d4d2e1508280a69314cc9225031879a0f6c81853478a724c129a2c6f50dbd10de3198436a687137491b93310cfe11ba8abd06722ae11148a953419c063bfc2228ec2886f04e421b533f809a49f299ec1ef03391df63d6877ca67707dc0ce437380ae0dca99cc12f08714cde00c8021010d4cd69969330a6670074043533180ce0922997c4db09ba10ca996c5550aa21c02163c211058d4cae1b0812f086d4ca6225843d20a54c9e1b08436a64b) (q (ReplayFast.packedGroup 6 0xd47915391a7220d9aac4c02301a9561e29486270d3e1982ac2c1130111560e08b80d6ab03049c310842aaaff14bc331557d879a160c2da432185e20c82abdc5910b95208640b8820aaf30b243c98758aaef0f5c418557589ea54ca97ac11f0082053c97a82c6aae70fec209557187f61052ab7d247047d55b62c285b0aad7006c06a556989fe13dc2bc5567802a008c069556586ce4b1c2d855638eba1d943b187e30e7e205c21592930962194aab0c4f70a0a172aaafc4430ca15576034953eaab71a343285559851a489aaabc58506d9555624183aaaaa74a9c2d85551896249e2aa7c01109e64922aa6c5392551552e033953caa93004492455478ef61caca7155458c4e4c9aaa1c529249103660e980d8aa831a7c2b955138502544c13f45c389fa170aa9fc1152a7b011c0cd8088aa774a040c655398b224b32a9bc8170ca154d63468b44aa67141432e5531802200740af552f8dba198aa96c097018554aea8a8428aa5300d41708226aa4f534442855258b0a1d6aa91c01124d554862c483a8aa3f13f41e1551d89062d52a8dc3f52a3303ec2f88414aa2f1d743b2870f0e7e02d40a855158fd61d92a6ec03f05ca0614a6e551389fa006c12555118a3e08ac9539278aa1f14c41f5836eaa1b006c069550b8d0e11faa84c5292495541e04c95058eca1cac06345b787f616daa81c1190111540622b94ff80d20e3aa7ec09d0b120eaaa7dc099018d53e630785c8a9ef0d5429f875a8c9b1d8c40b864ca9eb189c32d54f38a521a7c32d84ff0af153c6295836aa9df04e431982d6a9db14aca75c04b24d553a602a9384a9cf5384061530987e249aa3c8c619023e539c16387910f1e1cfc41b9309029d539e189831526d7053c9b58650a9cb18a416854e3812e031aa70c7290ec1537e051827ea9bb053c9458226a9b700fc0a7928b0451536622b932aa9af115ca6ac54b071d534e097815ea9a3205c3b154cf85a20b3ca66c4f7002a4912a65c53506e1532630c8650a98f14ac1b854c58c4e4ce2a61d23f295953060248232a97f019c12154bd86961abc40854bba7de489a217c4ff071a10bc23854198c625062a5cc66d0d1d506e074941aa8e7078408347f3840e038ca3984e08fbf038c3f987ef0fbe20041fc86e5295952de10294b5831a1d1ca59c80509c152c60e086c7093152be3578328a873081ca1c54ad840e1382a55c67102da0be2a54c3ef0b91529e53d85a914ed529625e8bf2a5db20144038843104e1a5437685f69a1b34349768c5c9ab312c42558d3a9a1b4bb46ac85ad1a19528ea508c5b094a2cbaa50c4a3097a2c9a9d0c5672741527e0bf847094bf128c52f549d840a0642a4dc66d0d21526609b813303f5525e2b4839ca92b12e425d84a116e5524ea4984b9097a2942a49cad70976297aa48c4b9097612cc5b5548f8e164fd610293f4a91b06d40fd548b836e0ed424d543180fa50c29ddc0f1277551960b69464a91301540af5487814652162c98282a84f18a4330457d9022509a2bdc57b09e615f2a41d23f020950de3868207286d520616282c30e321fa421547558eaa0412a3fc20727d6041aa3ec04501a11d463a881caa66b134c0b4933509c151dea3b81bb059d51de39e947705a151ee27b92a8a8f3166c142529585aa4a543198498a8ef18c424c547582ee0c0aa39c3f728e31f7c403546f860619f416a546d800e031a92fc2c124bd51ae09682cea8d305fc237546782ea11baa2ec36106be125a97dc26d25f6517419554658ce20bdaa31c3b7037e126aa30c01d02b11d163a281caa7ff4ffc3ee4189a7e20622a2fd39b020d1d4e3a987a8a8bb1e8c3c3545b809a0342a2cc2bf060d515e39687baa8ab0c3c9fb5453808e4c4c0165451a626021aa27c04b24c951362a9838ea7831aec9e0544b82e60682a24c19b02b9511e27a85050cc1511629b822ea7b30a0c13f859d27b1510e426822f002613d414154418fe22012a1fc5290cc150f691f940ea877080c03d8106a873038c08254378baa038c98554358a5a15e2a19c1b1036600b2a18c167032150be313932aa85b15a403f85f90e7204223aac7350ea950ae11a8308a8531f6ca13c8290bf54e4e2b4807f2725509627093790325508e29a8660a82b175c0708801100e4b9439a882725f6505408254218b6a507e3968824a83b19ec380541b8bb60fdaa0cc62d0e01505e2ed829ca82b0a2c2fd541381c2175c98554118f920e72a07c0e10209503640388270e6a200497280e10bae4b042a18257020d502e0d486af065550262c98280a80f14d4924481989ba2062a02c7cb100d500e0ab815500595006136832aa7ff1fc422a53fd80fa041a9fdc1b727814fe69d385faa7ef081c03e93f589c24de40c853f380a249929f8c7470e654fbe3b387baa7db01f408493eba47e13829f4d2e50e5d4f9e0fa819ca7cb48f418453e381d20fe29f0c6c709394f7e1bb93dd8ce205b422a53b58baa4ed29edc04d01a54f660e0849a9ff73fec1469182a7af05cc18453d58a9a4f4e03392d4a7a30ebc24b53cf8d761a0c38053cd8a9a4b529e5c53106d54f26299822ea78f06dc24d53c580fe041a9e1c557071d4f061d7849aa77f147c14692e1277b4a9c2da53b7a76e0fda9ddc3b301614e9635788590bae09b441492e50f424e9414e4ccb875e17fe0e086c70935) (ReplayFast.packedGroup 6 0x60c343845108f63d6279fc05500963d24ad3843f07d63d1c02b804b00aa3ccc14686170a46082c1e4801106b20f7c79f80990b061b4c1b684830e36207429e95a4ab4f02d41b555a586b249b43f1875b075a10941fa837f08a20e4479e559f883a567aad1c32d0509568635d8494ab3f125424183d319f556762418cfaab37164c2e555978b26171aac9c6110b8d54de2c883c2aa570bac10587ff044e0a1c1288f771ed20a84a8dc2832a2f13f496a437b8b3a0f1205ac0510096015c02a83630a6a14c41b4852b06f602d296fd2d51ed5482e15092d486f7004c017844106f545f62f8841a8abf160c1ea877d0abe3f2a853c3f50ef93f2e04c83d501853f16009828286f70dec21f90c08b4b262c380437b86f610fc7a4437b89ea14441bd85a5087e45f24c5c47f0cee11da2d2c5a5087e430a2d2c5a5087e416a2d2c3d50b06026412e828d244e1d743b2876124da1cac962877d0186157ea8d85b086f710fc7ea40b589ea1444279802f002a004c008835906f602d42af85a51fa63f047ea820b0c2e262c3ae87e31f8a3f342c1875b0a7e3f2c1c7845124153f161e28481084a0e5c228838f1f95262e12e84f70a2254a49138fc5051249747e145a589ee13d428884f31316430c82c85a5072e429a2d2c25d0c2e0e341c783f508a254ac84092df2a2e1d7485687e30b4a0f12a95c25d0c2e049ca959528aa2f026412e92df0eba49b41e98483074d4b7e913828720e2497619682d4931713cc4c5905b0c2e0e5c827838d071e56441fa845120a21df43ea87e92417120c212517da15e0f0c1fd911f872e42a24c5c25d07ba2f523bec0990b06545a2d2c4810849157e2888f471e663d2478c861725be0b9c79c437d8b0a4d2c4ae40b589ee13d428884f3005e00540098011024245f430b80b50abe3d7478d837d0fda1f8c3be88370b4a0b8c7a782d506460cb44ae8f4c8b4b3d7430b885086fb0d64214842b08a212041c783c51eaa3d5c29f80990b060f544c5837d0e39157e30b812106b2447c797855f085612041e284831e4d157e175820b0fda1fa43f18767106e089c3ff86530ca2157c2d284f0a23f0bac30b911f0fda1f8c3b38837044e15ac328511fa416185c090842908561144240838f078a3e947d680991f6e0df488f520b85d6185c3f5d52725c102d628884f32a6e02d43f582eb04ba08a48f787648fd7185c090851109e61fac92e82e3241647be39f91eea4bb13d427995930fce1f4cacb83d521da0f0c1fd925cab2f13cc1cb90eb071a56441fa90ed0132160c1d45593885211441c7925d872e43aa905c83b0c2e21443f5c61721ea0b8c3f5883b0ca21a1cac987ed0e8247be0e492928fd7185c090873f0fd6053c21491290306497205ac4f30a22482c30b812109ee02d417482d523de1fb42148451071e0e5c87d51ef86461df4882895d065a43624aec585051647ba05ac12106b2257441d883d0e7e02d24aec4f30a22482c30b812106b2194434395930fda1d0405ad293029e01e464f895d016a003aac9c617024210a4228838f08ea0e5c88a520b82420d6410582eb04ba482aab1c39723f554de30b81212b2654dc12e9563045154deacb861702421fb4a9b8428ab2f564c0908741029e06147ee559385d60ba47ee47238e461d62a9bc451071e0e5c7f0517da2fa3cc40908feb04ba537480b517d824245f48988fbf04ba53748ee520ba41608a292ec45108ed45f68be8f5f24ba3d7c1468c1ea4bb0b947ca517d89ee13d428884f3002a00448be925d07aa4484ac8839722354976090839722360e341c783fb07ea114489080990b060ea43ea87e90852188487b83f505aa0c8c19690e524ba0fec890517d824200bc009801106b2082c146825d244e53743ae926d0fc6482c16f917d000e017c8e1838d071e0fd42288429084e13b424083c52392545e1ea83a8a2fb1f8c0178015002600441ac870f012e0264a8b82d5072e45f41c78451084e12041e291c8a2fb0cb48be5517802600448cf83c50902109c228838f24830e5c8ce520b8eca1cfc0a780792a2e2f521bdc4f50a22564c1bd921f225e486c820924125c25454905524185ca476a905c121005e004c97087650e7e053c0c1847708a2109c24083c524160f5464f437b8c2e0dec90c9127207220e6105828d05d6549c3ff437b824213d428884f3005e004c008837b225a3eec81f82eb2b2e185c090802f00260044214842b08a212041c783c523fa482402f8099223d0dee30b812109ea1444279835910724904796820b05d6566c214842b08a212041c783c5204e40b41bd84750d0e160ca9b84f0ab370bacacbc7ed0e821d9c0a780810451447e175820b0c2e04841ac870f001e1cec41b87ed029e194421481832b2d20e641c911f05d2440a88fc8391eb6185c090911f08521f8c41b8850a23f20e430b812106b211441c7911700be566c4c5837b2b3a10ac24083c5223e02642c1871cab3b1fb43f18741106e053c32881832b29566e09083d5223e0f1424084770856060c3f695998e82053a41cc6170242082c14682eb10721ffc0c1875d0ec61f8c40b84290ca2565e22895958d0e11eaac9d0bf2182415c7e8959305ce423aac9c61725bf4b7c970549f8d06527aac8c4f509e60fec1c6958f80360f0aac6c0430455496604c858307aa49641d4558b8076)))) (q (q (ReplayFast.packedGroup 6 0x3b4c75d95f11dee10f4ae18ee709062bb41e685830082048441887b10f7649b43f187411e7e10ac0a78dcb0c2e3c549548e2705ca3a82af8caed2b863b9c7698ebb079a137426d836125d23a14ad98dfd0082112c08f88310f761d040a5814f03920b8c16f8dcb1e2a4aa471355e789ea0a12ae8c06925e13b4e7888ef71da63c5457685a12b863b9c37c84db0dbe10fc241951d8da634d2788c4dd09b610d4997801509ee4922769c5352ba20dc499d8e4b8a6a364e02a924899e7137426f955495db364c6e58f1109ba136c7258ef72b6610d499795b11bfa005400e84ff09ee3c549788ed307de1134ae18ee715da137c9358ebb07960ddc6794e4baa3a3c546c98dcb1e22570c77384db090610fc72585311d760f2c1f78cfaaa3b3c442978d931b96570c77384831c96110421e8dfd1d760fc49bd4e4b9b26372c78895c31dce136c1f7924d19f60f2c75d4d939e22570c77395d103ee137437e84db09be579ca8e8ebb2b623bdc24195ef087a37f4782819b1d42364c1ca8ed301e6392c184876d19aa0bc4742551d8a5e570c77383eb2a3957be05981f309b604f40e481d5090611045b1551d87a602cc26e81f309b649ac9bd80151bfa075421a81c92a3a3bdaaf6c3cf06cd57ae3519358abd313fc16955e789ba1bf478295e58d4611d2ac6c36727de5632aabc28b2aad577e26e84db09be0f041df80230a0a10eaae1c4dd09b6570c77b84df2bbe0f1c0118434ab3356643dd55dfab863bdc282932eab87136c26f95c31b9657761f192e6ab8f136c5b58d35094a34eaae1d5e31cd2570c6fe95d71e22577414595c726fa3c54369843f18a5571eae18dfd2bae577437c95c6abbb389caeb8f1107ba570c6fe95d71e22578c73495df0e4e1cac934876512ba4b8419195dcabc7136c26f95e1815e16741e355df8076570c6fe95d71e220a3426f952d01f6577c75d83df0825577e1ac843d109e4ab43dd83230ece4b84aeecea105ce0b6478a8e852bb704b4aecc62905a9570eae18f112baf0f84ab255c38392570c75d95d587be5732ae1c03902420d6422295c3109d574e00d80d0aba33c14ae7c4dd08ed573626d84df07820efc073c01309ea49aa072c0e501ce1c3a9bfc1f32b4a4dfc0ea52a98a6e4aa2adfc4db2b7d572e26e84db2b59572626e84db09be0e241c584fd00360f1aa5dc04329760d9aae3d37d0dbd2bf61ec836695ef04b40af4a5994b22bf457a84bd15ed2bf625284b115f956fe5718ae5094a2952a0bc6290cc53126074941695db137426d8c4915da56fc6a184a71a0e571cad98ef7090610f477383df1d75571e6fe933b089a112c78a94cb1d7556fe26e84db0966127c25b8d0516da571c1f68ebb2b7e074c6fe55c789ba127c26d84b716da07cc0ea95b302ae3bdc21e843f1d76501c78a4aed89ba136c576849f15dd312626e8ae109b613746948d2b0df207cc25095c5094a33e46a28b6118923b9c2418ef7265e56cc31381d52b830fbc36f4c4989ba136c6948d2b094a2d84ae28d45094233e437c81f307c60f846e581d51e221b7c0ab82332b823122ae2c4dd09b6128c25a8d289a8b137426d8d2d093e3512ae1d307029557061468e26ab7f113c2228f152b623bdaadec4df08214e7e9cf85fcab77076427055b981f610626b2cd651b9556de033808cab6b04bc21d55b389ba136cad755b18c4e4cbaad7c12f086956b61b092e8ab5701249a455a985d608a26ddcdbb01e6369aad2c5330461559626d84df0b220efa6b2c4dd09be0e641c98d651b765556034838aaa572dac9e1c4a316c54c062c191ef8a3a55927dfc0732785297e9a8869094b3296452f8a5a9f5f52649934f7986460a127bbc061047d3cfe04c83d32aa920e614687fe8fd70a1c7bb461d8c3a0b841718f328c3b3cdc1758f4e86fb13b421540b58c3a188419440578096107479f930100ae012c05a8f5f1e7e569c1e4802f002a004c1be86150c423e147bc91ef1f5e0f947df87eb0e4e49a416a8323065a20e27bcc28d050e3efc7bc85932b4547be79f81c9013200bc1be84ed2b4e0f24063872724da555241cc95d1ef10df602580b523de3de441c8faf00ae3d7c79f8121005e0054009952b0392120c1be8150aa570b7c7c2832d05aa4b7e2828284a3df012c05a88391f5e015c7af8f3f2b4e0f2401782870242072424194e308561f8c393483980ae012c05a8f5f04163cfc09095a7079200bc008835907ca3efc146851f039210a416f8f850fd61c9c39592690eca489c41c8f790b0a025c13b875b052e08e429e92de9073004c2ce95a28fd70724a718f790e330cb49904429a51a4b8205ad5a707d602d21bec42b0fc61cea05acf3f0c2e569c0258057002a0d6405a84ff0a7a10a47ae837d0c2e00bc42891ef10750df628d82e31e9e0b54191832d1e9a083c1be44298c2e0bac3f5852305d6082c090804b005e004c00883592a5610a47dd854d0a963da47d280610e3202641ef8fac816b3cfc05a804b00ae00bc009801110723d74a95924b1f7510a622386170242205c94487e9085154ae29182eb088e185c090952b0eba1d943b187e30e7e205c214c429029e194422881830d0e11ec7db48399e7e185c41c851b1e7e569c1e4804b00ae00bc1ef8f570132160c0e486d309060eac223861702421f643ea8741102e1fa40a5864b0852) (q (ReplayFast.packedGroup 6 0x3b6c6ef95e31cda2bb477b83dd0a32082c26d84df1e2a577c1e083bf1cc2006c2bf84fd09ea14141ac92f11cb614fc72a875d0ec21d6c96286171e0a16d278ad5e315da0f7c736803b0a32396472a87650f722bf421e95b31cc1395601d85192ab2096c72a4f058d96198c7384ef7851a0a1c7364edbabae003274ac53906e1394e0498d410132025c72f4e0786ce515c0634ddba4da1df26cdc39915d9361e2a0805d04ae08fa277c51909dd35a628c92269ac3011c95c4d5f808e540a6aed37d1d8535062c982848eaf150429f80e59c0e03cc70b400f89ba137ca91838a801b2bb400780e51be200346f487571bda265e67983991ad11d5e1c98de8899f137426f85410a7e376c0798dec801b380c576851507a6137426d84df1e2237d42418617087e133c6f6853f001a160c70083eb1a0a0ddc67a44cf89ba137c1c4838b09e614f4008926b001a0fac2c18e00824b005492440e5801e049426795b301ca3c3437c84db1de610fc241959f07d61b7ca8e8f08899f03947714125801e02cc57686f9099e56cc3ab83530a2e00f41ec81251a823b7c777843d0c2e0d9c3d88d5d0eb6082c70d95a50dbe0fcc77586d3132d357626e84df0a8214fc71f80f31d8d350657685171aba0e646a04d5d87b200f421e8f3f255e0d9a6a0d5b31b1626ae0cd9398824b003c3ab8aed2b6604941cc8d8b19e60e4c7654125801e1d5c57681251b0e003c092875715da33cc1c98ec68da3108c1c0870e824b003c267875715da137437e81250732366c0cd86a308f90496276800f099e1d5c21e83d9007a2bb428b83670f621f8c241842b023649b404c83a70f6e1fe440b87bb0e5a049436889ab0ca20b9c3bc8aec93571a343bcc3991af51b4604c84dd00ea011c0cd95950c961b440ac81c5018213240b5c0e328fd0496276800f099e1d5c21e83d9007a2bb428b83670f621f8c241842b024a10940b5811b24da02641d385830f6e1fe440b87bb0e5a13443bc8047033626ac32586d102b2071406084c901c6081c27088010e423574ad28d609357066c26e95948ef3003c3ab8aed0b060e646cb95a51ad91d5e5768eaf1d8626ac3468e8c801b120c1ab8f3f0faa1de43f48757001a10aa699c4dd09be150429f89af9c7203cc75549ab9d8656cc759843f09061bf435189aa899f133c75b49ab89b634ca267c6fd001e1a845768f0d099e1a3474e485789ba137c72380f31d9d162e26e84df1ca603cc76d44cf9e1a00f428b84db08922bf43db8817099e34cc69c84a3094a192c6a08b690c2a186430b8345261239f2267c4490a2e137426d836125d204bc21d861509ee19441188e2305c23a02242c1190831039637e95ea801f2bb49828e4b01ca1be40078485099e162a2c3c4db0956161a2c5d5b11de617641cc8d8a8b0f12dc68444cf887a567a242c3d32b621be426d8eb30906567c68484b51a161b7475f8c3b26fa0a34709400f81ca02cc1f9800f0b0e121421e8eb7099e1764af88d7f0062162a2ecc4dd033611da2c5c43d099e0f4c04c858b018d133e297937d1c260a1c2678e588b1714bc393926d1e7e15fc7824485ab6213742424587ab62137424184859d663bcc1cc84770336362a007c0b307e603941e980992b62003c2418eb30a2e00f457e87bb0e5a161c06381c5096212122c3c52f26fa387c1438e61099f1b7430881238b261712007c0b307e614bc07283d3013256c40078eb30a2e00f457e87b10f6e49b43fc83ab0afe162c26786cb1ded003e05983f301ca048c26d84dd1a5226ac26f8d170a5e02641ab95a50dba384c331803b09fe18a473a95c3024e1fb4007805b07024bc4755412389be136c68b8d2f01660fcc29785a101ca0f4c04c863709a2145c01e8afd0f621eec3db926d0fc61cb43fc8f3f2b8613b42c3842b024604942c584cf01821b2c38380e3040e1b5433188570c52357c0f6458b89b634bc05983f3038a12f4242c6dd2b8d0396ad88edf1d5e145c01e843d15fa1ec43f18f151dd614bc07295811cf618a4a9740e5ab623b7c21e8eeb007a145c57e87b106b2137426f84851d2a34ac68c89af0842108c07295f91d8e14fc1c0875b0e1e176404b83f70f9a162aafcc4dd09be0e2c0348d878732361a74ac52f09461b74ad28e1b1972198c3148e7b05b23a5278ad5b11dbe3abc21e83d90166168478a83f3186d57c626d95f0abe70a841255305ab6202cc0f984db1be207546fa84832be64c14afc8b62a60b37c4ad88df5090602cc37c84db2bf6567c69784bd1a6a1b7470083f3051a14d49828dd6abf756c46fa95f9887a37a46fc95f78a6a0dc4afad33b2b9d57ce24184db18962c9caf8c4b718ad577628c803b0455570e2419580a61304b416a4f15851a4df470d4f058dba3bde30885c49dcf538ca2b88309da7136c26f95dc9d430fb47504aed95da3c1275dc0510a624c22750c4df1d0b045c2094aed95da060cae74e6989ba136c21a932f003a13fc9784e27a6a21a526e5c28b29c52bb6ae18ee715da160c7698ebb079a57c477b8483087a37f46e58f150c2e10ac005800507564abc4184dcb9b9639a47134dfd879a160c3f387e90fa61edc1d580031061372e6e5937d1bf939a66e58dfd1da63aecaf88ef7087a570c773848315da0f342c1804310621ec493687e30756560404e8e851cd218a4096925c9b97) (ReplayFast.packedGroup 6 0x3ccafb8125889a110477f40f389ba136c092843481cb1f143b240b5816a56c42268f0c816b1104779400f801e03949a380b51ae20e644d740e589ba137c072400f8ab60e046cf800f2b66390a007c55b070200346dd80b51ae2146410584cf06b238c42c58617001e38ec079875b0eba3c5495a856081e715fc73088571d8d003e1c084dd09be03cc70b855b001a36ec05a8d71073226bc29883f1001d385e718858b0c2e0d642ad8381001a36ec05a8d71006a146410584cf1c9e38d43ad875d1c2e13ba71ac57f0b06398471f4e318702156c6cf800d1b7638c497489ae9c6302d41cc8d709c2f156c1c08d9f001a36ec0268e4f051238c408b8f04935f137426f89ae87030e0470b84411c85385ead8844d0b150e061c08121023e39e472186330ac10e0605a8d7104ba537471a40b5823233cc1c08e171c76019c05a84ff09fa137426d84df0ab6106420985f1079218440458ed7002600540178045008e012c1e3843b1b76367c7558ec71c860a3422293009cf3137426d811b024210ec7214e5b8dba17126c1c1d328b5215e2c487af1cb50e0605a84f3277102d62ad95d11c76019c73c85612b96390c71a80b51c2e108c02494c10b160ba43468381268e3aaa1c0c6170242145c02084450ca220ec046873f25a502d673c85610ab602d46c192b4816b574405a8f791d5502d673c85611c6a096c28c95cb1c86156c02182290eca1ee41c08dbb016a111457e43818086146426f83810792045420943819cf21584ae58e432ba238ec0338367022a11141c0953d10ad3de642b855b267539e6ae88e3b00ce07dc37e82bf060e0922699c78f04221d6c164857f1ef11d5e0e9815c899f14f42a0853f1a6635c4ae884cf1cf238d2267c5410a7e34cc6b884cf1b061d5ca60858b05d238d26c1c2e51c69158626e84df0ac134ce6c183991a65360e267853f0a8214f46c18e351cf20b94a2b4e79899e14fc2a0855b001a108c6cf8dbb0eae0b643888e78a8af4d1c3ab530584ba08a2978d4d104514ba61f6937a9d9700fc0a74e33a58a16ba267c53f0a82133c42b45619cf203cc71944cf899e158409e95f49c87137426f8e4301e63b2a2b0c5410a7e4ba42ad92b4899f573c97495cb0a7e33cc76585d9099e4c1497881210a8238d42718183029e4a2439f87631076515c2c58561045253043ab545789c613acaad533b8dfa532caf553058a7e150422284471a66532c2c552f1a5e200fc3ab52f18ab6108c02093471a654ba697495cf03ee1bf4183853f0a8214f499d8cf3266238ea974c5410a7e156c09e800d1b76573c0cd8d7107324ba26c1c4dd09be0e226b8c4dd09be360c0798d70a5d33a8469952b59b3e04b400683791b7538d626e84df1d2203cc71a4f1584ba54a2782c1d324f936ee26e84df1b753bee096804d02bd3b6e05195a28eaf137426f87569d9f184415e4d658a5e54ba1b7cd9f001a359420b8db706de4dea6b2c00d082e3592738c43d07965672736cd651b6d105e1f784df0c22105a6cfcaed001a367c1c08ea11bd1398626d84df014a0f1a1f3c4db09be0f9c9734417822e105a72ac3931d6d36ae6d595e31b7d365e10785132a49108e9c184229abb3bac2418efa884700341168d9e86df35941f58db6801b0034aeb8aed06de00341c095d51bd10dbe1b780b5001a578c57684231c163574aea8e129abb0f742c2828b012e144c1a9803d132e38bcad98e1f087a213c95687b10f761ed419187e30e5a4b14aed80c70b6a38342589580987312c4394c4bd1a5d108e1b7800d2baa2bb428995e308461ca472c83532b66398421e884f0f6e205c61c8617186930e6af1937d1ce130d6369864a8e53575457695b3186a357457695d52b6630d461c85130e5218549be8eff087a18849568e8706464c2261ccaed0a8214fc9be858a8e530f6c01e83530b0a0a2c107880f0eb61c6c39487b129c6130c4274c35932e1614145820f0a263acc6998c388847575457685132bc6108cad9937d186a39647598d331d86083c145858518730d641ee86d30c2e1c6a61ac68709ba0e4c1cc95c908fa066c6c1499786a61124aab92c7109d108e5768eb707265724767436f95da0dbc00640b5801a2bb476d80b506df0dbc7004421804605621b7d5c91dae0e5c6cb85d91e1102d672a8097001a578c76d8ef700762bb428c820b0b0a02d426784211bea0e04ae48de91bda0f7c1ee836e884302d40068aed2bbe0e041ef8de88703265c1c98dec86df0d6426e84db09be30ec61a8c3908460e04210871c816b39542c2800d2bc63b6c77b803b15da146426d84df016a577c1e083bf003613f427a92f106de3c14aac825b04a239b495a4f058b0a137c3b287610e564b14a9695190b610dbe1ed836f007614641058eab1a663acc1aa8f050eba556412d8e8c9e0b1614934875b12ba188430b83231cea576c7614e6d812e20749348277052e4b5471a40b5879239542c2800d2bc63b6c77b803b15da146405a94e30e5a1cac41287651cda16c205ac00d1db639541e485852bc63bdc01d8aed0a32137c1ef80b50b6217c478287650e5656e4a964f0580761464736c5692ab102d62c2809700761464105881d10462094934872b0ece257413b952d2ab213bc0d480e103fe096c746810706a61cbc1c985610f4256ccae48ecb016a1d6a72ac00d2bc6))) (q (ReplayFast.packedGroup 6 0x4768ef811ca2130e641cb9108ac4f010c1b3562582520602b11c66f062e1a52a97c70d2a5e1382b10cc53097230dab0fc13503f55876915901520120f348064fab9f763eac1ea8f2cac3713ec27c83f0ac3315141c15617879a20c20dcc1c1037210e2a66c3e329994a060c892810d2158560bf8308ac2714d41f95611808608a2b07c8430d1d55beab7875c8f5b1eb441951fd9f7647cc1ca91fcac1b010c7ce560b840e138491f81009eef15147bb56098f2e0be2b03d209207e0f3c8f953b790121f3427081db276d57ee09a95faac0b00ecb02952c800700ec0019605a9c2489a8fdcfb723e20e548fd461d843618747a482df1f09580eaff849aa53f4a7c1d54193807e489a0c7c19303b2063ab00c2eb089e1b42af5c06f04913ef687c8f510732440a7d3d1d91f260e648db4fa385c6411a7cdd11b209e0b8c8754cff814257aa0dec5d9068249f20d9c1b3037a0d2252fccff0b52340a424c70b1c4d1d2e0e0833e8e2b01cc96a43f78b5216ac5ef41af8c3a3d7a0a1c64314be138208ecfb51f463e6a04dcfa71f7a0e4c7d040778c861c0c07184d904061a4442488410e961f340f694bd102206340c883f7023a026c356813f028601dc0d78714abff07040db8348abfb01c422f838eabf70cbc16a545582ce5152afcc7030c861a42afac01300360232af8c70b2bdf081427055d38022574aaebd0f92bae3d42af6c31d170157ae0e880d0ab170134ac5476ba58e20c211fc76b047d4bf600992fca82350443ee55e59ebe0e5488d55df9eb244341ca9114abaf0e5487d55cfab9e2e22a02d40509c1556e384955aabab00cc7a955d186660a12ae7c3771719572609f94b4ab8b0ddc22a55b9a0823f441719004ab3f06340ef81caab3b04a40ac51e1872e0e648f055958d1a4872ac6cc1f18a6190c628558b83a60564ac2c02301a110eea4c843a9c4f389c27040c9828a2c8a062c66f0d29000e0648003018955f60349322aaf34d44270555b8cde17dc34a9559908620b2a97c807104e17daa95c0a301a954a6324864718cd54968fb920d079e410aa8cc13105a553765c98bdb0b5a3022a66c3fd2599526e034838ca8d3186408f82c8a8af054400580c6a863047c092542580360a0a214c03b08513ebead88fae8f230ba43c853ed840a509299ac20526694dc610193eca62f07fc98b502f8b2a40ba9a0c5152ab530d628d8c34a67f080ca184e438a8e390a368c5250da14c1628c9304a677044ca3e532f807655624d7c03f135d396e2978e5aa60300f4af64839841620e257ec03d15f93516ae28d44a5d31474abe4d59894a356295fc34f257d4946145925089df00d427745878982161a969c0432b15213e1a9884e9017083c40547ff84161ffa95ac13d08454a36292844b0da1494604b858504ed482e0948160a2ab011c0cd815e9ef301a49924f058d0651a2771c5290d3e4d5a76bc5470a921c02190c24d05b20c82755c54d24153a8633782f69cf306dc24c4e6585ca0ba47af4e5981020c4ca4e4e5580e20e2a727c1ef03a910be00e8179085d391e2ca83c69c871634293850e9c7f153c1c64e3b80da07ea71cce3905c20b7c8544e39a0f20bac8ce4e359c6a46a4175907e9c6b0b8416f90c09c630e641ca91549c1b4cb4124817126e136eea0c82d49a93137c07681fa916308541ae855725b122be45788b10a1d2dbe3fb87e696db134c26b8d4896a717942874b4f8b521c142fd47c581c617541fc46d1808656322ecc0a30509105e37b86de87e348ec0ce43818e16526a1b9c53906e5049630c82c681e70bac1718e0c801f003c1aa81f309b6137c2ad80f3024a56c41c08dc71de6003401c813d03aa072420b83f10bb23b8caf183c12aca39940498f09041e0a2c1ee80c716aa2d3c36887268bb3120c1e98b54882f156c00695ef07be3b8a1f8c4dd09b62d4c5b684a116dd0e06092836f80a24942092c0f31caa003a079c55b07e236ec0798ebf06de36ec1f881251c261464ad88eb30f8a0e0409084171b6e072426782e51d191586314865c899f00fc9468228882f0fc46dd80f3082e3afa079c3f11b76133c00783550ac21f140928e130a3203ccad88eb30bb23a3470bc2e517011766090820b051a0a246db8e5901460a843d7827f0afe0c8c1968e750c420b7cabc40f38ab6367c2ec80f29c1f074c99f4dbb9b7614d42ad8d931b3d36ee09e95f6824b156c211813d2bee0fc4092800e8f8b51143e24d6daa562d923e2c3f11ada1f1409e95f71ada3a323e2c55b001a1f146d94d6d84b6097c70994cb1ad9369e3108d969af714bc2c98e5a9ae31fbc42049af85ca08a242bc04500ce56123e2c5612552383c12e8d7b02570114033812a8ac3003c3e2855b0ac200347508da68ac3003c2b087c5872638e22c5c32d06910df6241837d1e7d158609e8e472bee391c26e86fd0ab657921c0c0b507021584172844b1d19158605a800f0ac20e4c0794561801e0e4c1c0803f0a3202d475b8e8d04b608a42b0868726b115863af87130a32133c26f856d0be212121f8c393001d0e0605a838107e21584709844f1c5d158609e84dd09b6162c22785612681162e26e84db1d66158621a94cd265d0fc61c080b5001e56c41c98eb2870302d40078445088e384c7618125a98203ce1cb8d7e816b02d427b932f0a6a049205ac13d016a) (q (ReplayFast.packedGroup 6 0x8149bc5745a296094488357438a8e14ac2bb50db985608dc6094ff79fee0a3414590da9fef3fdc1448fdeae830a2c14690e2adcf44b4b73903eae7f01a471f47758eea09a2b9ec5470bdd5cee2988370ae73019cb80573786ce5cd626397338fee1ed2b98c4af097634bab97c0ad091e070ab96d215088a4302b7dd72d2df6416ab96c443089e414a8c1c1c902a2002c0604fe59fca460ab75d6eb22dd5c268709708ae571544122534b8b124d2c40557298a8e5c9e2968576ae4b440c144916cadd743641458fdca1c33c7c7fd90e12dd55c8e7ba82551ec13c7679682551e393da6b918fbb04aa3da2b91c25f04a6456ab74d723220a5ba47ae5723ae465ba41268f68ae473e4c1279148add3096412990d2a2df441480a828722dd3fee1468ffaa1c30a2cb864f1fae463c7a7fdc24f2dd13f967fd90e105163f92b91c28b051a3d328c1d18320760a1c8945709ae12456c896824f1f755c26b848f5d04a23da2b84c25d2e115c862a784010bdd5c7e790839920115c76100971b840a2922b8cc44906cd3c9679283931e5947fe1cc839523fd5c5e2b585691a79548604e9520ae2b3f9c1278ff0ae270964127914aae23094c86a471d80c21c72b87cf1d04a23cb2b86cfe704ae3f5ab85c521225d5c26869825722595bf684290930886422a7a5d7091ece3d6c7a582551ea13d9eb7e825b049a3d9ab7ed6fd1f215c26b84825f04a609648685709ae0e432412b9102ae0f09741279146ae0b147428b912cae07146428f852523e55c062a892d4adff154415492d4adfb09447b151d1adfa113c22291d0adfb46e422391b09f33452414491329e833e6479d8f4108863d227cccf99089e11147d94f999f42111c7cc56fb888a4492b7cc6190ca55bde3d8926d07555bd630b8652a217442c826844722255bce2a396f18a4e15dab77cf8f2202093c8a256ed88fe11d40ba84709a2715ac2b48d12add75bac12b825d21895bae871824f22693c7e78f82891e355ba61448fecadcf0a1c8c247eb9e5e1fac7ae4ffb85123fea202c51f0a26449a06dc40501b55b9691d81a2a77b0a349de56b78c665adab71c03f1e755b8628f8228a843161414580972842030ab6fc51d25d55b767b682891ea15b6e8b1828921f15b66386939eadaf129467d56d5833a06940ba8474ada747641469102aa770c5ca9d56cd8e1a5b32b68c70d040a4fe2b67d49908695b362d593f8ad9709b462456c9ac5215949cf56c78aca17f2b62c26d05355b0e1ca9026ac0b1c349fc5579850e58120a1c70b02850e06385957907015b061ca901ca3cf07bc0fa80b124753a8675081df0651406e80d83d307ba0f648f34077863a19b40b48076ad7f4a94a4f424180c20902b5ec78b0f355aee02280d2ad731c2c3368e26ad6f04e421c56b59f2a0e548dc56b3ad2e11c2b0cc0612c315ac60228088ad5f081c424559f83fa04fcacf560b8e1601f49fb81e52c155436008950cad5b0e4c71c56638076598ab55d1bd23a60e4c8d956a9a3b2404c1ed91b4a80b50141ce56a7825e056ab52c6610dbd5a8e1e7909ead4318a4169569f80460b52b4ec54f071159ae279969cacbb59acb2e569d89ea17baaddc4c509623422649c66d19251f761bb83f90fba1f6c3f888012b765712965c0a1013e07ea37fc6ff2d12594c965569b8022004c07c5699826a0cbc167569780da0e328efc66d06ee477c22a56958b2e0a0aa32c2c128c95a4e25d8bd4ad2302ac0fd538d893a201420e938cad1f487417391288ea71d4c192568d87323caab45c01b07195a262cb8280ad0f05045d947ab840206a4b1487ab06495a1623f846ead07013c93e567f86ee59fc27056818a8e15dab3fd47127c559f627f85050bdd54ee0b3866f2a75249e1b0835d293e249ab3dc5bf082d59e6183830502f64b52b3bc58d0b8959d610a821906094d469a88692ace716342e34b538bd22d4a348c7030c821a429bcd379031559be0bf966f293d5996b32962cace347548d983db202159be319830aab93059c102830f2b9159b6236846902fa0e32b35c36106ba11a2b34c21906c218cc2874933926224cc287492d925624b428756678df605d423986a10c4e11b2878c2e321e1445e88b8395221d599633687ef10821a52b31c51f244d4ffe07193feacc315942b58b92acbf032453f8a87028e292ab2ec5cd08dd1a5e31386608d271a5c3718692acb706dc0ea565981f207eab2bc66f018a0b04713884103b21e5c7504c43896612d4621565587ba4072b29c0a7050559460a28b0c9cb3059c72c564f81d24ffe0b693feac9b19043218aacac9719245a256498c92430ab23c6af064d4ffe1bb867127fd59167189150ac87059c38393f4ac8314e429b91f6aa7754ec348563f865a0a02b1ec70b09c158ee011801d01f158e60bf830aac6f187471c8397035d58d60b684529f3758d47cd8b42ac6b04fc0a08cb49f3705145b340c99f36032458c4f9b827e050460f4a03840a080c5014e358e16301a30ece351f3658d489741af8c3a06baaadc5652ab558d617182eb21e558ce1a182d4a7ff4ffc1fc50a3840a54ba84dd09b21460e4c85c563182ce4fd2b16c1692c5958be24d849503764c9a3a2c13f0e8958b61bb962b8cda1152b14c70d09c13e6e71a90569c7338e47cd474583fa1d140c652f9a5f2194a8efc1e507f1) (ReplayFast.packedGroup 6 0x27940708aad14de0874193827f0502004c00d802309ea1414043815f0cc60b54bca432795d62b143578a9d14de2ab486c830d157219e419382bf05ba59e4872983d89e613fc33143279c160c9c86b87a70f160a6414e82350b9e0c240bb8dbaa84b091412184fd28494fee1a38aeb06822a1c56293fb274a2a729fdc34715d62a1c15a89e514de2b942d482070972128c5678ae3036e60e405981d527f62b64c1dc5d52c094fee0db84db0bda03dc9fd83af03f604a435f8497080e11949935839840e50b2b26ca87068e2bac556964d0d0e197c537821d0636441c426822d045e0d04009901709ea14cc14291dd051645c2b5ec6110b915a4613f80a72d210bd6b5e82f4b06f19e43534189863201ec101813f03124c5ac1ac5d730671c349cf9782a82b1c34a0a9782b063424422291b6adfb4744b7e582f89fa141416a9678b05b60b45a2831f175d60b618c831d17b92296b5b949e91472294451802c84cf159c13342c7824e0b1ac15c6fb2e720c22b12d62503f560a628484fb0b95609e10d917323320b7c85058258a4a14648da58238a3a145c290921eae17145cb854d139a262f742b28bdaa39746cc8e58445211960862d585ad1a7d607e28184fb0ae9607627e84f50ae55db610b976c9c4f0a34713581b9e0a1c54b0a561f82ee587cc0cc679060d593e33c93d6a2ef14ac2a585789fef3fdc8bb9111050e4082b04c3fb2af94ebe28f9553265d483e34f93ae9c4f42ec8f88445241d21062ed964e818b1c2c2b58315046e0314713884103b25822c0bc5850b6960565a88d03097a33f2c09c0a525916046a0f94e2b01f083c04b870eb01b1a7c23a471d841a1c72b7ac11905794bc629192f12de9602e293860f0b8957e609084470857185c21544e589ca420c221907a89cb113c22291a089c7025c11fd5f909ca138c11f8276abf3489cab7875d09d249a413b556faade489a750c311058219bc3578ea1108257e2750c7970f423a82c04c07d0315601e2f58700b00b152c1c457f3837e5fcabdec0452f79600e1898be2b0035facbeb849aafff10f477a57fd8aca1a3abfdc54b29fd5fe629a836aafef14d492480170a1d5fd675e94cb1b295f5e1af852f2fad5fce0dd802cafe31784b4057ef83e212729f0c1c127c15fb626a84d31a5d5fae35f86c30a1d5fa63b3932eafcf1a1c987442180261082bf2c4d909a63462bf1c2a10e295f86a6c84ff2a015f7ebd981c92fbb1f54bedc7f909915f662268df6afaf164428757d58c0a1c02be1cdc12f8636e46b184ff2a023712be9c4d909aa02742c483acafa313f42e352578be215b22d7c5832f6e495c2d757cfaf6e5eaebd597b8af9b536477c57cb90165f2614b82bcaf8f071406b57c585d64c12bd9c4d909aa5ecabe1cdc11b3a36e4a6c8dc4af83113c175814caf73135426997b8af7f135426b861708492dbe26a84d70c2e10fcbdf8b6f08495efe26a84d30da610fc26357bd814a00b2bddc01d264d5ee636984c6af6f136426a858307495ed612d89aeaf6702641d357b183921322bd7c4d509ae048421357ad874e5eae93687f4af5304bc01657a7a5563742163c621058d021604281a2aeef160c1d5544188e65dda22ad629288211529a5c20f26955e96024806701155e8e32b865916a55e8633c8700af3f08742d4910486f702bc1bd4f5580e63d522b8c5710ade143abccc6770d45562600a9588a44b005c01280d4a2eb48941255173af320bac1709076a22f3aec9c081d49edf45cc8ba83971edd442680e9025072640e27a9cf532212445abcec9fb00fa29927aac55707193d4e7ad8f5307263d52bcdc08100fe2782a3cc33528f15e6682682e321d15e5ea0c82d0af2b01fc0d7564b8c82592abc9c62f0c561c02bc8c54d04915e3e31286230e015e3629b8662a72b03a49ca4e9d9d3a07eabc5c5db046e150abc4c6750ce6143abc3c66d0d294a1e7e592870ef958ae0b4962aaf0b4e9c96057838e1a52b2bc0c3bb080d5dfe0d080472ec15df638494ad100a201c42188270d1e1bb42fe577b9f820b8c7ed4fa39f46435a350c6570d415de62328071071d5dde33b846e9dcf0f6c77357758bae03849c9577387125a74bb8c5530e015ad676b85728d7313d428286b8ad4b5ad48e146b98d725a92bb7c56517755db610a82b2aed74c84159555980da0e2aa5cc5650bae5564a5c47858bae0a7c3c296c78e125b1a8efc5d50e1215942fe882d10661fc48ef57538aca5d4abb4c17303395d9e7df82b2a51700fc1148149a51605228f5c44123d5477e3e691deaa6714bca9985c4aecb189c219572dae5a47d2bb1c4f309fa1712ba9d7530bf95566aac85fca7ff17549ff576180d2022abafcbf10aca2fbabaec58f0b895b2638496c8aeb715c42b792d8aeb33124a0d87cd0f19003e0078aec82a71494222812129b505360a9800502995d5e2a58576aa83151caa0574986ba5d22baac5690bf15d4eaac868eae0b1494b8256df8b425b7ab37c6832cdd59062999640a7c7176c9f1442f8cf610ba982c03526094cbe28f932eaea31aec9e356158d06585238ac5570e2953362ca94cca9171b0ca45548186b25202ba7d01320160e4c80456d9adb258a2ba6d1d3220209448a256f3880238fa300c6012de55d2eba5825b04aa433aba5d127049a4562ba4c54f0a1d5d1e14690d8a6f3))))) (q (q (q (ReplayFast.packedGroup 6 0x6194bc1442d89ae135421643218d0e0c82a5dc5252975618ec3e811930c661f2c41d18d05c2475a271c03b09c5620601a851f2aa6489ac3fc90106ee23ea2d8c583079a16c2c3ec4f906b614041ae924b023961ee2929226b0f31bd43525877890653f2120c545048161d604e85892ded61ce05d8102b0e3175cb66586f840e0412c35c477131611c2b8ac2b530d55c361ad835f019a0fca470d70d068e2382b86c50b00560d1c44888cf2c664d824dfc21d1ea1263eb86825d2e2925e64bc949f137d25ae4c78325293e25aab24c1610cc6051cb2448838b4217ea43cc879293e220ac35c2b730d561b641396c6b0d7617c20c486d896e127c436945d1109275ec3589d10e1a275ac35c7090e162732c34c8cf293e235a46fc8df30cf130c25e89b091bf235425a88deb0cb201c39a9438b0c7008400c808ab0c30d7c1b095a0b0bf17b4c2f47df86ee1f7c9ef585f86ba0d7c07b8406b0bb0d741af85e1080d616e34f943ea8bb06dca2e499986ba0d7c2e785d5080e2662c2cd43927d23122919c0f72465615eaec92a5026a49fab7fc679060e0c140fb817b2dfe1c02c2ac679060a4d9cb3c5853ac3a2e1ac28c4c316ad613e88991b905ca42828e6c701091a4f3a222d08f236a11148e6553787f654dac26d5ff066e4bfac25c3093093154c34194fea82350449f140c58cde0312a02c70d0aca5012c23c56b2809611625084bb09662d8a86dd0db1715610e23b86a6b08302b41e3583f8aa619dca7f536b87be4daac1ccbd517be130c585573f897212cc5f954838bc25cfa8b9d173290560be2c6858f0e01609e0b38317293959669659658a0fb42f482a82e120f95ea67cd8a5d028e2acab82c139251d5c0e37d86a6a2235c0cb8291110a26443abc2c6570cb2143ab5fd1270d1a44aaacad59524315ae6603831d1775595e1f49538ac9b0264061563d9fce072482b55a7ab4e4992236c1750cee11cc236547181c64eaca389782aa8f1534aa35497ac5220143e49496ac7315a43869784aab7081cb1e554782e657aa4efd54713f202044ef554780fe01f453055178d0658e2a41d82722252576aa3895c864f1594193545f87f639527bec3971ef950de14b9250a83b0fec7aa53fb8232106a9e7d79308710f0605483ff07814ec6127932ea6eb184c2bd536bab220fec93580110026547c1c64fd987f60e327a6c61308353cc629a86629e330f24a274aeb862e556a574d6bf0c792b9627a85050cc508f62248afc824b1e3c1068619023e1d6c387823d02492b8e282843895c3003cbc74ad989ba5072562c61702424daa556c2a725a90e462338390950f04a40af8161032e4dd252ac32f05ad22ae21e852515f91ebe02397a882130a84a8b87ae8207040c0ed8108864f1c34b2b4325869a059c3a642f581c6517c3e2429185ea22ac14889e514de2a1c1938a55016e0c94573815d155a2b8456c8ac5045a08bc42684f309ee14dc00880152c6656e412f8257056e4b547f74ac595c22a1c5378aad043a0d0c56288ab052227941938a55016e0c9457382b7153a3d2c070826d046a0a6414787810f0d2b865438a6f155a08741a188ab052227941938a55016e4b8c57080870036019c0688fd71fce09547ee4ae1958a0a444f2832714aa2a1c05b832515ce004c02282b7153a09fc1368fd895b32a1c5378aad043a0c9c0ae83430522279452a80b715b208b41178f190a6e3cc41748f2095b32b1414889e5150e0c9c52a80b7064a2b9c78d82b7153a09b4a6f8f4c91570c943098ae6864b2a1c14892c3052227941938a55016e07fc1928aeb0b522b82192cae5064e295419284bb159d0c961928ae9064e295445588ad094a2b8c26d86bb15b21b7c32c865723f21c0433b9789076a58ba56cc32714aa129457186bb09b60a444f280b7064a2ba445588ad0b4216ec2e094372f122b642f68700864b0c945738a6f0ace0a444f28a87064e295457284bd15d602dc2528ae330721aec2d086df0c6e5df2570d42d14dd0c96537829113ca0c9c52a8a87016e0c9406b89e5011e01fc2b586131e590c9614889e5064e295454380b703fe10245728ad92c7a038ca414291856a4fec5758a8705222a74136983e85230a4417ad3fb15d50a4615a82908537375c0798e2e85230a445378a87064e0a6c33c815d155a0aec10e8ae706860bd43b783251573058ca2286a28edf09fc1408023305d0c96705904721b25e8417486d921c90bd61938a5506862b140d48a6f150e2ab410e815d0cf22a7445588ad2d120bd43b7854702c659e482390d9057e0ba419290e50f4e5e8c3c58c4915b11dbe351944521c50bd62b48a6e853729bc57482f50ace0a6a17ac29b05ea2ba42e78ae5064e2954100870927610bd61938a5505ea136c57184a515c90bd657482bb15ce0a445378567064e2954556831b15ca0804b5c84a515c24f3c571429185220a6e15d8ae685230a445758a8715722ab4537830d043a610417a86ed0ad2593411b829b0ede098ac20caad058260fe1a18ac485eb29bc55c8aad061a0bd4b26c2b515390bd62eb823705ea0a6a148c291150d4fee19393fb14a90a4615d8ae70b522ae453782b5153a08dc2eb829b0f0e1e04148821d15594fee25e8ae4864f5934574834727f62b9c15d82b706820c9c0b194452f2b5e6423b86a8864f2a745438ac504da) (q (ReplayFast.packedGroup 6 0xae42f884f90a0224142bb856901023d12439c2b90be2222c20c985f05721c3448b88730bae0384103939311d1224e1cb91ac91170ae42f884f90a020064b8a8577248a4d8c44088e8911345ccb56861c90df404c436c393201510361af835b06ba5a9422188d6857321b415c802100321032436c86f10da008444b8501049213e4445857726ca220608c8f4a90df0ae400c802101f6022c280835f09f20d6c1ae8f871f120e4c9258f9090db0ae40108019121a103615d808b124d0ae644b835106c2224c236886d121a23c448088ff120a21bc20682b911f62104476486f90de1f7c47d8409096623da436c89f00fe22244368880913f0aec03a8021112e140412484f906b60d742bb88af049e4d947a94893912e224c45c80210a02092415c8921113e103c46d492186be0d6c1ae9143072a450244fc081113608dc44f48db920a23dc25988fe915f591471883972299224e46d88af1125236e040807d10dd06361af8191031a051447f807b1101225e46d88971173243445c835f004213e41ad850100320d740468577010222a649c8f86912f236c44b83511152220c9b1985f266e0d741b0949f1242249c04088af80fe21a2454d33706ba0d84a4f835f0a1613e4283850103ea6174490894d115e21a4454807f12952536040892786be0d6c1ae8f871f120e4c3098f9092434cdc1af835d112621bcc3f894c912f236c4ab835d081a0d7c0108019112e249c4748921011a02044a5495786a219e41ae8361293e236cc3189570c261a8a4abc019004202349b2835d081a0d7c1a880270a0e0d6c34f82b905064d8c7a5987f1ea6045c8b282872015253603e8f8892970ddc7c449399f120e4c7c84929872a0e648df48e5adba3e4a46dc3512c9e5c549b148d786be0d6c1ae8361237646c41ca8f8c91ab19c44ec48cf880e10621afc8cf2e2a0d7c01084f90a0200649b1857711aa023444993651e952356010801925720d449b2971526c6593c1b0846d09f2233c2808577004e141c1ad8f4b11da240447f88f1108223ec14182bd11d2045cc49840b2ce6236c47b48cfae2a008400c82bb01164d8c46788d510dd233e00c835105760084045971526c6009c283835b06c2235c236964f26ca0a0c4678901120a23fc47888e90fbe23ec26f985d081207c40fa965911ee184446dc3651fed235eb8a936300320aec010808b06be224c46ad365119d0d7e1af83510a1600ac28082d511aa19e4b8a967891ab2354477830f11e1235618c831312ad233e3098f4a8fd73c7c3f548cb873245e2442c235053d220e33c830886bf0d0444188d506c20d7c9f08343110a0c6448984b1120522161b0835f27c20d0c4b384b112bd220e01581830032056c1a1836106be4f8428584f906ba198c441949f110a051418c88cb11ca236c46b8649083e42da465c4c31225221646584ab12bd220e285834309f2198c01581830032056cb8a802106b614041b082d30496418c441830f05e2232c272814120ed220e285802b05a60d0c27c8663030600640ad897d119e255c324814121060b64922905a90cb12ac4e14351910621941a183511302261425b88d291070d1c432c88313aa220c432835106be0d8425489a29107219425a88828d2319bc1888690910721941b0835f06a226249f0849f139521964dc836106be0d444c093e1135a128c4d846f3a93e11d2359d525206247a41ea902286a31acc46f83508d670d44a2e86b3136212a44e146b3a8ba0d4435984a313591ace25a835186a21acc472945d06a227541a889cb093e26e2359c35130ce158e4dc84b713a90c96269835d06c24cd4192986886a361841a8455d89a60d741b0933512d5128649c8957046e23ba1a8c9b706a212844d689c312521c2c25989910812267c2ae840f11091576a56880125ca5c54b65894a8943158c2ae84a08d63081caad80bb2879128624f84a11319158e2ae89b1094e26522aec351064600ac01080270812103cb8a80f9068e618c0e18475103211fa1a8c351136a273424f89c486a3271c1e489d70d960d2c4db83510de626b443289c312ea134c441899f30be102c4a588850bae081cbc19415306a2004b02855d0ac6204435886b30e35220e44192e50baa5c544a580e9196e24a2441c5d5100220a425b978311b62214441970c8de70d2c35a89d109aa275c4a689b712de1bca4ecc41f2c69274624f84a5068e23524a3c5d50bae251cc2f893c8de761b437949c793a2271c4d684b3138525d61ae83610cda19bc4ba49d1931a265424f8990938f128425389b0936f27444e3986113b212d44db49c793a226dc24f89c6ad5f15ac18a96aeb1270d741af80ecb123175c2ea889b30be22a2a5cc709297141a6823906905c241caa0ac207282959fe18c831f1689596601080270032043406a965908120af24ddc20726d126762eb96c892f3176cb3f496f86ba0d84336866f12f1251e1ae836112de527c4ce487986ba0d8443c493d86ba0d8449e949f128d25d64dd949f12e9623e0f781a081db03b4203588d8ace49c2c45c37727c5268e4e193e1130925362ea85d71346617c4a658898cf21a92c43d10722e20a1c80b58858a4a4c02b08c2b90115570e0f98700a723010c2929390aabf0a34808539187964e44ae147938a4a5842163c5210c320b1c3c9883d2abd61f633c8304b0cb) (ReplayFast.packedGroup 6 0x5c9a9987d112a0244043887101a2562c03d83470cba06ba048c21309f6085428181131e960aec2ba402180420c1410c8213004a085410b801711424d4c3818091046e233438e834101a223a443b88c9016e3f5c7f682891fe523a610e88ee8e3b256410e871c919b007c00b83230e3a022c4744091860a007c00b8955043a23344b4826d01160242466c18d06820d0c4b988cd096225ea381c8a102321c0a477c3050426085411b830d219123b67eb88ef21a52286182829711423b3a38ec305046e084c10a821721924314186871c9143046410984fb042a140c9318f4a804323b40104703822e1c0a010c021060a0a5c00f8213004a005c04382bd0c1e23a438180d106820244136871d10f6228403d88e1863226fa048c213042a085c04890c48e07084c10a96e911d2085c38188e104a63f5c477c28b218923b615d84fb004223ae281857691bf0c1414b8219042a140c10b88de8123084c10b90d904a60242474c213042a085cb74828911d2093c12c8f9891d3085410b8f6d049a3d82010c215003e084c00b802091c3084c10b96ea91bf0c0cb3c81ef0dea0cfa46dcfef04a2404a46bc43d2721234e33796ae918f0814b1c48c58a52550244fc89f1ecd1bfe15286fe917b010cc3d43918aa60e4245dc13514a908f6290823c91731494b8548b78a325ed2042c17101091a8633986a09167392cafb48af814651e2077c019052e0c1407748ad8072460a454c21129011bfe2cb86fe9147189c7d7489f84b25c1a429c4c12e61103e08b8853068e084c10a8217081e60a430981192e11214e1a3893510a624aa38ec30512b209b448c421f8442087c16282c30e39227692483f2913713ec284959291331c3444f4891896e25fa447c891097a223a448c8d909462372447c4b11381222e01e94e29103086410a987c90ff086410a93528d6b0a5c9614305860a0ad435a4879ae965d3243ac253219d21ce2b385fc90d305d4a2046b5860a0adc35a4865a0b20b6c87a46b58d6a1062429c4b512451fbe25b887e8f0745248ec825122091d168a2825123a51c0e10982170fd51b164c7970f1e351b067f78fdd049e3c8235ac0f70bda5db2182c91511d60c1449d86b50d8a24fa182c7831132086410a9517128a05a435a893f0052084c10b801730fa0c144a886670d82254c1a388c502b224dc48a81a9027e0c748258745050e41aa360c783113225440b486c10d6a24fc35787030fde253c42987a71229214e360885310865ff23f7c78311321b0415d887511d6080c03d831f25011e0e10c82150f064d4c49d47a78e0a16a436a478391d61ad449f89150d8b24dc16086c48d8324dc36089530c86254435a893f04320854c3e893b0582245447586c58432084c186821d21cd1b06360834711891b064a08017038a00a431b8161126e086410984fb089249248b9456388e6158a35ac341118a06344a483430962254a0c6c1c1031915c62f382b28ac719dca33817505765dfc96d455d86ee1f6c3f783f90dda5712285c1ad0d6a0cac14987830f4d141e22b8fbe8a030104290879089f35e1c6b8962a89432acc2d48ab4881b1a6c3804361814a4f6a032d53f022a4a6c032806324e90d7ec2493d686bb012c045435b84ae418a1a8c0190d821b142b8432590d601fc45e42b9922201fc44641e78956130c25b8d52831b086410b86c7067d02365f694a51619009e23f8f048043540c7a5401980320634013808111dd00660c68183057217c41af802109f20d6c280801906ba15dc04688a8831b009c15c85f106be0d4427c8501031a15dcb8a93632c9e23bc2508569228d0636013889c805744048ea828922d5009ec319715064a201c41388730572063401389b910b2250a013c50b09f206343318507057217c443985c5004e5c541418019248a0d7c015835b06c25bf48aa816103a610347fb418d89f200644399245057217c41af802b004e141c1ad836103ce07140b09715050606340a396fd2096422c8358e5b051260c20c6c351031a142c01583252c664d841a188050f320d84236835f13522604a328970864b0c94434855d0ac626c4c30886490d30ae410096288abb0c940e28873057217c4285802b09f2141c00c86cb0b5212f42e2964913610c9619288df064a0ae427c85070be2079c2e2855d09f20064439924505720d7cbcf89048abb0ae419284f90a0e17c443981e70b8a0064922835f09465174bcf8902864b079c27c8019248a0ae42f8850113aa5e0cb8a888f0aee4d8c440891283cf079c1a39715118d079e43980270a0e0a5c141818d03060d7c1a886870a1600ac4708347068658cc469826d0582457a0c6c18d116e079c100889128ba22cc24f88ac83cf063415c88b710e65c5444d941510d21c34c48802b0042009c00c93f92d9a16842d488a311765c34c308891094a22ca0c6c87305720d7cb8a888b040a58a44028801100620343a392e50e9e1c340c681e503be079c0b38169128e24f4a0a829d27f25b3443c828b0b421574acf970d06490636102835f296a05149fa82b92c5220143a3818d00ea0814088811726c60ae4b148807104e21cc0138507050613e400c9245128623fc4cc92c127f2156c870488bae2a0ae42f882bd023226c400c802b02be0514445489f840e504a44bc70d296d21ce28584f90a0e1404439892c9117))) (q (ReplayFast.packedGroup 6 0x23d60e988e711ea10fc21e88fd29d23b0c48dc69f26b123f66e38f0d0dba4df4784828d1c4523d6ad98ef311e756cc47e9358883f56cc0e9813d11e6107c6638dc3001a3a6447a95b326fa247470f862905b239f247ec69f11eb53a477f84491d6523ce0e9813d09b612a465e8649068223f447988f491fb56cc47c88fd1dfe10f4a748ec291fb4df432f95db0d3e388c16c8e8091f304f495a800d1b46374c16c95db1b5d23ce0fc81f703e636cc753800d0d3e3a72473c34711ce23e425488f318c123e647984db18ad23d632f8ea691e7239c26d84b5093e0d1c62d48e789b6312c473834718a5239e2518c4c91a3314c2518c4a916b12d424f8c5a883f137426d8d4b1aa6107c69d48a9946e12d452148a78cda1c24c464231846214b495a48819102229caf18ef71c560a2c70548a79aba0a342c3488f9cf6074c16f8df09103373c6d18dc30512120c6d5486b8906370a2c3ce1b0906387a1dfc8a7077e21ac2c3834716ad161e2c3886b89b60efc468888f10d6137c454888111ba384c14d88b51c3e5594af192e7087a38ac7058da3051630da14dc4dd09b656ccae59765053523760f98163045a4ad40ea488190d60efc37c84db2b9a0dcc46e8e1b0dbe56c49bd8e1f1102375a454c8a9093e30ec10e8bd6915322a461b48e383e60754736813d001923760f9911691b30114ab5808a91a3328424f8c9e914f0efc26d888f114e342245ac4db1c3e384c7388e1a915308745ea48a79a2212a467e488f911e12d424f8d0a912322345ad84a316a9223e68184a319f5223625284bd1a15221e77f82eb1c3d2206241844119f503ce0798e031bae0b846f140f381e63a1c16f8e2e90d70efc26d886b10fb21f425b96d690fb2d5424f8b5090e3141427b85c6877f56f426f84db10e20efc3088e8510f921c6308887090ff0044ab5487190e221f443f88811dd60f2c75f488187ae0f44757487f89ea4a0a43ec87d1b9e0f4c775487d87ba0f446df487189b6137c97395cd10e23afc1ee8db690e30f5c1ec8dce90d7136c2c38b6516ae129c5b8458789b6161c4298cfc90cf49941b58011256d204e12d82591f551fbe38393f68f0f19c4b1a45479fa60bac7f444fba0860a1c8c3446b8b7617044644327808a5142192c5470a5655241c642b9a84e04b43b6964f02bd082617481851589053e0a7817908d506b614e86e9280106ae7ee901705c2400a018c2eb20e9008686b828b21e9007e1459130802f00c401088e7003e084c27d8217002e184420488f524d648947fb836511f906361888326820b1c342fe4031af920c1200fc031003e04144c1818d0686223c4e94105803e00c408288d1031a0d0c46c84a311c5041625284bd112206341a189c8806300c400f886b0fde221a018c01f060a00c44d0892b11ba09b40ff80b718924fa4a074031803e23e401880778042239a018c207060a09b4c2c8c49016e1e3439b832525dd007e1828341068e007c4468935130e269c4e9826d040e31243c6873705724bba00fc341060a0d3c10c8209042a21c400f89a110ce24ac4c189630bb609b462487870f46591c16089772a2e21fc44089bd116a01dc4e7401f8682007c01088f2803f1c1c103830501c2007c28186af1026247c4ad826d071a21f44cd84e1096a201440088070fe24b943d08735053a0a641959647020a041c37681df035a06ac018805d1152114a43ec70704320854a8b896d1d4251544d28869114d204e357870709a60c141a78219042a176c43e878d102631241368927124a545c48d978b11cd249e28684fb0a12140c33686711266220448d487d8e0e21ee40494ac90e30c1443e888710e221ec38386af04da31243c6878710121e8ca0081d709c123e601088f8924716b4b734921836e4d3a48ec5290cc5246629385c4922f01c471d49158e3a0752489c8df03a91676057859d050519ee1f7952a88d303d4016414f88d23c1433d82d280030004004814e92232ba47aa9614921b1bec3514905a73a5b1a481c05529a524062a6857691ff153cbb848fb8e160814040984680330064bc247af80321eba47bc0192fed23c600c980091df0064bde48eb80325faa474c0192fe5237e00c9432919b0064bad48c980325e22450c01927c9225600c97a290ef0064b7243f180320fc2431c01923cd216e00c8b52907f006472148218032500a38fc01923f11c7600c94528e07006442d45cd80324d522bcc019107d15d600c92f28a1f006438f44f980324b62207c019247909c600c923a847300642e6402d803200b210fc0190a1d00a6bbd8fea804b555c4108c34804300a40108919061a0094286821909f60854477913705820b8448e914b010f0d0c3314029804a008410c801f042a005c48d891926a661f444a8319043e00a4438808700f63d8a10fc0211262009410a892f303e159c8a34159a11e094482540918c2613ec4754025804a0c1411b80210432007c10984fb042a140c00b891b12324d4cc3e88952cfe024401480870af23d2a014c40f0051024618282371236237c48e8215043261f44989353112a545c49288630472084c10b892f303e159c384916d231e404c88184f904e2025c10f402980422254b3f8931123200a400b815911820aec09f892f303e159c8474025860a08dc010891b0042246410a82190a1a007c10984fb004a) (q (ReplayFast.packedGroup 6 0x67e29182e12df103ce2b285691625030628b804106cd02d694b80412b31003e08b82bc801b0304006800f15da03cc05a8e8d001a2bb43bc800d15da02d47468cf307263a42079c25506ed00360068376819b1e4c29293ef2c4d00360cf800d03f207dc0f980f303b203320cfc61309be1212066c1a3019a0c6474e40b583f207dc0f980b505360ae40cf80cd1b1e37e40c28e9c819b003406695be86ef003406684db04610ae6a6580c08537392c0604231961a2fb4108c4a517d502d645980c0801b030426e80b508820844006980d0a6a364c6fc400d8182084405a8441077e003445983ed1b8d084605a843d0882030406681f70dfa37a475b815d1d1a066c6bf81d915da003c2118257046a384c184876d1cea0bc416c8baa83b3246c06040b5818256c406680b51d66112c6fa8ef302ba066c6c588f31b3502d606095b10a6a02d46c98df481831be40ec86df077e0f8406041d9819a08440ec95c68423136c0f38211093e12a45bb421189b6079c5b984b516e1030606082b9042256cc14d844d04610a6e1df8e0308960a6a15cc3bf087e10f414dc3eb1d8508461df8eff08920fac75940c18b4203341df84db03b2571c2df80c104222d8c5b3848909160d0c5a6834b09be2d742ea8b650e1a13745b081f709a21bf42fd857d105219c43d08b4928b20ca2108c0cd03b2571c1df85bf0b42136c26f8211094a080468b983b1a61084626d8d2f01e6120c1088aed189a058c5f6821d0536387a108c4db1a5e12242ad83bf019a0764ae385bf1a6e0d0c108834b19d1084615c84df1a3217542d084d10dfa15f438482108573137469586fd0cda08463518d38818303340ec80c12b8d076606684db03b24f0c5b241d989b630e2060ceef0182137469584df1a3203345b283bf07de36fc0e48377001a601476340c1877e16fc2d084db09be030425282011a2e34c42ea83ef1b7e0724006855b2a5d03061df85bf0b4203341e484df16ce2d741f783eb1b7e3abc11e803d0f761cb40de80c10686394a0dec5d50e1a50a49da40f3819a136c6598cb1094a2cf2066c3bf0df207cc26d81d903aa033415c80f311ba32ca079c55d019a084477780f3077e07cc0ec81d5019e0bac4268e1a819b157407981f303b20754ad880cd0882112c76f83e71d6503360f981d903aa0efc1f781f303b20754ad8855d077e033406788e7083e0e8c2c381bd1da635720dec289068e2b9473081bd1cbd161e0f981d903aa4aa42ae8ed31c35107e0f981d903aa4aa42ae88e70d962b947308e1b1dd6107c1448cb31cbe3b6c447455d81e60efc0f981d903aa033406783c90aba21ac2c392a90bee0e8c3658ae507da0fbc7098e2b037a010428e836730ea382a2c3c8870aba21ac1df81f303b2075437c84db0b0e220446eccb10946570465c45878aba21ac1d083bf03e607640ea88dd1c5e161c1d186d307de38aa443c55d10d60e8407981f303b2075437c84db196634bc24185f71102221c77f937f1aba1b7c3698d3a9103137426d843328f60a6a435c0f303e607640ea8441057256c49548e1e8bef15741d081f303b20754ad892a90b0d157647384db0aba17dc25a84a9197a08745fd45f791ce17dc1a38cc7043a30122fbc55d093e239c26d85f7043a136c1a38bfe8bef0d1c660455d8aba0e8c2ae80f3077e07cc0ec81d5019a02cc26f8489091617dc1a083471972346c51e8ced05be0ca43d48737287117de1a38d3a8abb239c20f88f91965107e47384db094617da1bfc0e30baa16a498540f383e607640ea88e709b6107c0798df506fe4aa46eb855d1be2120c2fbccb1043a2faa2aec4df2bc6595c6ef82891c010e8e26d83471a690dfe0ec80f31bea107c1df81f303aa1be426d8e03042237c424183ef1c021b7ca8e421183b207cc76981d481e7107c1df81f303b2075406784dd09b6137cae59765086639a46f18e030c2a141427b8ded0422398492283551be203cc6eb8caf196632c4654852309460dfc1d192f8883f0efc0f981d903aa033c26e84db083e37d4bb28230883f367c21f843d1c06550c6f443e58a424dbcb1342b983e607640ea83bf0462113422583ed1d8508c6701843f089237d47888de883b3239c118841f2b66074c09e86f909b6076400682b911c60f946c985350a621b7c6e9951d1b9d0f961f28880857356cc09e800d1b86368c57684db093e10fc21e8dd31b6e003c29a8055046a09446d982b9176e0b646d741d98462107c0e985f711ea184c25a849f03b2137c26d8d210ab60efc6aa870d0baa041441994e9276d07666a284df09b634842ad85a10c1e35542ea85f92c0a20a40ed81d90ab917de4738231083e56cc0e985f70946220443588290f420d1c0fb86fd1972602c2828341261233b4183925f19b921ae473823103a656cc2fb88810c1e168420f84a30ab6137c1a38d1b1a7e1c349c745f7868e136c26f8d1709ba34a42ad8231083e07dc26886fd1a6a1c1c43585a13016183c2828d310baa17dc414834119ce4c24a5e83070ce23352435c8e70462184c26d8d35196234c45f585a9043a38aa20fc41f1966107c1a3813d03a656cc26d8d2f11ce22041f2980b0b2223e42c343e5801a21ac1df800d11c60f946df48f9843a2fb220fd5b303a604f447384db083e0d1447a92b5001a370c21f8dd30dba22046d988f91979) (ReplayFast.packedGroup 6 0x27da210c4211b053b4e69c914e9d8f02acae84ec380fa281275fc32d05a214142ec4e7da67a5da473e40b5889e02d275bd32109393ace2cf821e9d5f22cc2bb4ea781560a1274ec5271c613a6629385c69d2301340d24e8d8e121a52743c5210a4a5b7c8984e85814a101a740ce3922e60e540d74e7d8a9a23e273dcf2b2d82409273ac527261e5d8c36d89269ce306140a94e6d814a167a734c6fb0d493986b82863c9cbf49cc4284e2f8dea38ba729d1b71f260e548e04bd797ae24ca721c9bf25f938ee36e852f1c6325042e2424ba6ce1a8c33c824a9c1b166c7064e2f8b3e34e2715c13113091d2e363874a9c4749f470fc0a3068209fa193c04519fe0c9a70dc9fd061e277261cc01b1871384e31e8fbe9c1b0cd41404e0b923e4c9a701cf9b2f522b9a700d0390d1a40f26fcc00d071d37d601180f89be3246c33084f30d0937b64ab82429bd31de447c4de3ac5e10ca6efc5bd0db6375e69c85869ba71bd419883069b9f01ac1244dc7a20e439c171904a9b5f36bc79283992d85370e1a1884d045e004caf34dbf89fe4c9a679d10519e642426ddc38f02392756426822f002227526dbc779049136ce2c387791a7209226d7d019203e0e5c791414f8e7a053a6d5c44b129d2b6656c867f043d368e25e8b3882870c440a1497da0fa25f4878912a9b3f11fcbcc8476915322a424f84a31479366e00c890c9b1f0a14657c4fd195d27464e88fb69b17247c6bfc86b264d35c6b5190ac9abb3f247e983cd1f993556225844d2371352e47f838c9a8b351484e8f45072a42926a2cd4507320e4c79e4d459e760e5c84a4d398d0219f410f4d29852e0c1413d833304e207ea690c2851a2f141416b4d0b8b32161a67dd3792bdd33ce16f9190995f14143424ca1a1f2440c1c990fa98b7449c88683932229312e7ac91270732443230ed173035e0e6430e4c39804606025ffc333015635025ebc33303f52d8e36d858696ab11742c349d3a61e17dc2c789d296a73c8480483952015119e038846695db47f48f08f9f07263e92465cf6f15da232c7b84aed87260e547ba45cb8b961adc10f4a8791921a8a52ac19703f5290e81c968d203928deb8f901281a3028406849d988be06024ebc53302452756279824893a7271c2e249d1830a42ea4e7d1dd089a424246fc24911be103c0fd49cd8dea1a8a4e5c05113930fb4a9549c7919215d24e2c53107d6171a4e1c45f071526fe0cc81fa937b3f9c3468fea9373237c0fd47dd825a00b2336c70b0cda1f724dbc9b7137227840a389da937305040a289f0936f2794510813f13e926d698f952c8fe7176c3f949b1839226b64d3876493530b94174912a934f00e439f872b28ad2696a82822293470724807499f8a4600fcad4499b97062e245c6884116fd266628f8523218526562c9963e932300ecb2643bf851a0efa4c7c6772cd926361468583275d26262c1929e8e4f54b4c078726930f42ac175911c8a8f151c8214985910e0b4a4c1c493130125d64ba898320520a1c8bd498385120a347fc46098c125a024c0c599078d124624895c291a7234c505433d867a0a124bfcbb517622eac5dc87df13f5203e475849a89e31aec0e1435186a2161a0f9c121039200e40f9873b02a1002e28d858306ae120c30b880f09e21f4c3f4800a92fb41f417582df234925ee7ee81c9209525de16f82e5231925d67f09119051643724b1c28921f515b627586390ad9119e233944c81a701340ca892512c6034c0e6c1cd10bd234e61188d3182d25ce0b981fa92e3175cb62496fb04e0e5cb11496d840a0204a4b46c387721b0cbf7840692d718344b4c5272ead259e19692a492c7005c492804d1042034a4afc5252c4d256e07782b292b30a842ce495780de01ac0fd495585c650c24a9c3cb30ed254633b84730d49253e4a790b7089242624a7c43d087e42824a6c0ab03f5252e33c86a28d27159c18f8692907b038c2ea93928f23148c16f803f29921e4441e8767135d15e629385792eb925261a18c9a922f189444842258a3e0892006c00d122d251e0069450864f003419348ff801a23fa48ac00d1229251600697d480cb0034032440d801a10324a1c00d2f2d2506006982e927f00348e6493d801a4f3a49dc00d2c4924de0068a86926b003493b4933801a5a42498c00d300d24be006961e925b0034b67492b801a36ea493c00d2d69249600692ca923f0034bc9491b801a5e3a47ec00d2ee523e6006917491eb00349d148f3801a5e82473c00d2415238e006929891bb003470648b3801a3b5a448c00d2619223e00692b08b4b00342d24887801a5062440c00d291921ae00694988e3b003438e485f801a4c4a158c00d0561207e00692748f9f00343e74779801a4cb2380c00d10bd15d600685748dfb003494246f9801a207a2fdc00d253517de006927a825300340944587801a1c020fdc00d03f515f672781a088770034bc9843a8abb53bc1ef85fe89bf232435244dd801a0734ace44db801a245c1c644d1801a085436b85bb265a087a245d4951121122601d8039209510ae2a5950088471fe4263441f8c5249721f3c18327310efe970803b29cd0e8e27f84f70aed0b2631082c886fb13fc330437780aa058215cc01128c10a6e00892d483f30a2c77341f7808e05820f9d26d0fc60df20ecc289302d002ebbb800b0855)))) (q (q (ReplayFast.packedGroup 6 0x1aac4534f61acfe0aec2bd821d06362bfc2b48fb5224e094c15a8bfd853645624e8ce23057615ec20b8b45177229945dd82b5040a26745cc441793a23bfc20b9345068e161c35d8bfd14ea3afe52484a514e52ff618e8c03162612945fe49d193a229e453b85a92b2927468c685a92d1e4e0c4e84e239cd21aa49898e231f1e1aa40b191011cd261e436f91d51ec20aec4ef88f305120a348b590111d7e620cbcd93329ec3042c7574f2b8da63e4a711c6a91cd24c4c97c98791cd24bb435481630dbe44ac9998f612f363d647b28289051a3dcc79582a11d5600447115333977227ec5de8a650e0e01f49b88f59051a3eda895d8790dbe4be473492ed0d52058cb479333043a0c647ac912b0da601fc4f553338d52058cb4789a930f239a497686a511e619dc9798e1b263e29ec53a8a7114ce16b43ef932d94d61024536531f861e01f45e68bc7178a1c1c0b48cfaa627183c2a452f9b0f239a497686a90576152436f92f8a5db23cc976930da61a0c641868a80a61b29841878b82a5f339a435482bb0a92058c2ad987925f223cc15a926f261a3d847b284a101023d62986cbb9177a2eec5328b990b52428e2eb90a2a5f30aec35481631cd261e4b4788f3056a49bc979821d10eb21d47ac52f3a5e60c3ca5352f3979216a45e64549a48a149c2e285770a922d8a976ca7f17020c4c60b52e78af64a648e95283826a0b52834c3f729b940e6b3f831b25052dce0f384b516e53e8e8348fa305be0bac8b04f25a0723c9490c520b8a0a482a961d2c3071d442e383816a9d1b5bec885485390a62d92133c2670ace1dcc4238e8ca5b3148c90f4145828e051452852cb8e1a1c1469d52c3a5fe23fa149c0bd05254b0636c88b2a4d7126c21c4e2f83a207ea554c6fb1c5d0c5e5a28aa9168a2eac18b8a64a28f0b54b3e892a82bf04a40af494f929e11348a35121b05a29aa7d1cfa321c9425e918926b07964032554c31f155135c6847910305be463a6aecd5d1ae20f541ed9096a1db14bc4a086d70b894146828912105c643b295bc6d90cc54ad60dc949ea563124449e529f9946329455588c718d14a6eb508135826a04c40fd5299968a15acbb752858b2a0f12941c30d157d4a06b3f830f179549ee2b38ad4a4ef2e54af68a609a1759f448d45958b2a342a723c1c928d926064c08e4711e530fe4798db6981f30f461f8a83118e303a93acc1b170e0c64541527386320a42554c3151551170e27985c2a4d748c48044fc980863f22931c59b067949769228e98a4b70feca8f949a97ef2fdc5f28c0112f22e92340c68127a5491627e84f50aed260e4c183f28cff00f433f4fc9807600fc7e44b7596ea15a4587523d807655ba91dc6fb0dee18d442d4caf995e161a912c5d72da1482e27b85c481e703cc5bc856b162147f697f8778a3f313ccbe851ed9a7222828f4c0152665479e61f8b870ace31028f0c80b24b653f22b6c5150ad913462e084d08413111c10444e3850e138a88bc4bb222d076628f81d8911b12ec4464501889e14020fcc03d03f1438e31890e28d871794361439180e20e428e6c32d09ee13d4b4f8284a37f15542c351bb8e124bb2562c4471589464638493a0a31b59fcb5c495d851625728c1c28d275d45ee1ab934aa2f312fc5bb5175a22a445c5b2516fa0c20b7c89c4eb38576005c759514d802a23d28a3c4411b5647b20dcc63303724a9224ed32b09392286b3a88a0a2870064352512997d22f845e18841174144667c383db1f25445e26084c51a753eb65e38c051772300c7508bd0885f0b3c21782d09d6717347594f279f5a3c9c1e68f2e9f5b0f6c1e78faca22b524488a493d90d624f288ad815096a12dc5ad510d8cee1a9a3e7c7cf003143c608781fa95b32b642c340d9809a0362871c33105a143864ab92d4985b409462648899112307a60acc2d046e305286ec6bb0b0d431654884b9150542ee04b83bea15b221c98450a592e657ec9a950998e2a612a84ad10123a609747c7507d87ba405a7b2c259049a3d9281ec77904891be627e85050d0a1be2818cc15185a31544208c46a05323fc6fc502598865882811c4a918ad40768a082571f0d40664e3935a91d323a424b41f3888207ca058c1ef0162103a7f6c4b91fd9196e297865aa0172a8411b8aba962b12dc25a8b149ff321f46848cfd09562d5a43ed84510f93fce7f98b0b09662c327f9c4b72d253fb62628b0e8cff01047e045598cfe15627f0d14121f209448da4fcd84aa096c8654faf91b63f72218c43124fd377e8b19009050e43e2302c6050b72377a7d5c04d11cd2dce24f8b729f4b0a241468ffc853708bc42684f305353e6e27993729f3302ac4df95f49d233a4443b4209806608227b8c59b05013dbe8db90090516458a7b3c59b0b0d3d867db825922513d167908f51051a3e4a79ec28d236d3ceeb1b8f1e9e4b0a348934f1f976a2eac5cc884117613c4612f82592dce3c367f3828b21c530e613f8c391265270e00689c303f523f64e6979911f93c266d788cb05162bb277fcbbd14f60c746054ef7a24e097c7ac4ef39f6e558c90c4eef848a090c27995229dd745bc775828b2e8d3bae7ee82891fe93b9e8ea955f2201039e14080e704fd3b7e0ba86849daf383447f8ed70666136a76dcf5315da0a346d74ed7850209fc27e968a830319dc0c049f78406) (q (ReplayFast.packedGroup 6 0x352557ce2f2ba52a3e150942494e7161c47f868494e3006c0e1895694cf14b4480401f9fd6007c8724a49822e272a521c03700823ce24f4c5970b361bf24eed16d1eda095c8994421a0263c8412b8fee86030fbcac142ad9c1a544cb4482ad0b0e0c045eb410d809a10840ad810d0251195636e95328c9f1954273864e93a304b4b194979856e1c524b8c2591f69245e1a18bac863b0c7453c831114cd0c7618e9280921f12d45d94571a6365c0c35388f30cea2324af5827d0ae121d6905957e90b30acc15e47ab81461e9e15296948d872e2c25b8b008c0b3d9443a45a3a0be093c79c4575928608dc16091368adf5c4c88344179e221faa202c24d1e690bce31495fa830f1a642ba4079839e255a001c00300f2229c7c789e90c0901e60018417288a15bc48b885900f20aec15b818717322d145dc8a6513f61ac4385807d305a05ac2048bb0830f105c001856f122e511442c8079056e061c53c8a750622299cc0d8a7105762774103870b14c61ac44bc932c830f0aeca228a8f1eb20b9416c8f431f021844ac5812d2bb20cb47f240798c6e01e45a28bb914ca4a645dd870b040a57bcb6488050dda583a03cc63700f2061c53c8a7514ee0c442b2977d14ce1b0c4ee41878c6e0c748c6928118061a0cb0a8f051cc218f410282472bb258a440188071036209c3d3888f1dfd01e603c8a7914ea29dc53885652efa52e44ee82b514c501e618e918d1806243c5fc82050e1a05a4b1488011006201c972881b104e1e9c77f8347162604fc67d8079151e0ad41a18ba7030e2f4c2eb84050b4609b44b885fd0f560bcc1cb845490b351147a58859056e1c5408e85350c161844926891b1fca197436c83430b0e544c1808932922f15bc20b9445149227422b7c003082e55a4a1f40038ade105ca2289170006042c7c7910123a6277c1cc803509de0e5c07d91b30eca46f49b5924d0e564714808809907a6030a001c9170ade000c15d89df1f1d000e20b86990a52245c2b794450aee1534b77854b0a9a51145c08b9114c22e4c3868f8f220245148de88b3006a01f41ca90ed2366475492a851f2022489c1ee875d0006491cae48240922f15bc20b9445122e290c524c10b1f1e44048e983990c2246cc8ea924d2abd290e20b856f122e51144e8c10b1f1e44048e9839923664934808828d050e47546bd916a922f511434c85292202182437e891723aa183c8764917851a0a2480888af22d515d62ba891b123915be20b856f288a216448b89d113be3d6412d86131f69274642c89d11e965c0c98d877911e648dc122811d0542184429a924d1fc9274642c801713a21894466891c93a31a644484917a88a0aec42cc9171eca096412d88591f69245e7ac825f04a6449c86788598a522402361c2b5303515be42c8417288a15bc5c08bb914ca27ec03e8f590d8618445fe933291ab2acc5d946c380fa2eec3869371051a0a1c7db8d7b1ee515be42c8017082e51142b7970326364bb448b8a7513ba1b0c53b86a711e619dc5338a710fbe29b446a8a7b068e292420480b701ae5fe452148d593ba1f7c5368409097229aa361c20726365c0c31b9783100a200c40387f11036209c3d38a7b0d4e196447986670cee23245378a6714e24f7c3c3816d08aa2354536841d06ea1b0c53947a78f4e2d3a48bd31b2e060c3c4e88b9b306e1a9c70d867700fa4c7c1728f588adf105c42c856e8f9f16a42fc456f8d32005c557856f0f9e14a448b8662955f14a4b4083a3256e1bf242cc2bb155e2e045dc8a6517760814b148807104e21645de8bfd97660d1c559c4b71609216615d8bbb10b20ad45cc4aaf882e2abcb81931b25da2acc53a8bfd14f629bc1a384b714912ff615d8a77097a29241a082b514d24e945314ab3a6365c0c18789d115662e6e18788f317860d1c25b8b0695670c3c15d8205306e0ad49798bc909422e6a3d3c6e90f4d2abe34c82bb0a525a042c383a3256d2746c1b8bc6882f388c20b89d113d3042c117909526ae5bba4e8cf8f23ae18144e891d50c22042c117910123ae4b9c1759883211a04b477d9011050e45ac4ca832d054a24aa4e8cf8f0c0a042c1179101051a404408b958b211a0bac5a28bb914ca582c4fd460593be2e5415d96610af6474a20bce23082e18144f48b450ad62abcbcd89d0955f0aec2bd82b51f6a09641298bfd224d27a64538f6113d1181675f8605168a27ec532807d1f721a344e8c6111cea3ed2302cebf002e274454789dd14f229d4103831114ce2acc55786051dfd2ace53c857b14ee15945594ebf8b420aec2bd82b51d7e2ee453292991776428c5cc4ebf93a22acc15d85a1056a061c53c856514ed2ace90d82e705d2449cad290b8830f0c740c3918d18062e9c250c5d72c09105e71188a70942105cb3f89e9168a27842b5807f26ea3ed24f4d67f0636274403f89e8882f388c45384a1082e2d144fd8bb914ca1c2c03e93711f723edc145828d0da63dcc7ac8dc31dfd105e71188a70942274454789dd14f229d4103831114ce105c5578eff0dbe0d1c35d8ebe955f1c2c25c8a6b056e1024c0d8a6314da25e453844179c46229c2bd8416951f0c7476149d19f720b9c1748f5927063d0a453d2772cfe2a3c18d8a7e8943388c15d857b13a259fc7b08b45062e4a645599595056a3c0478184a130362a4c36f8aaf0bae) (ReplayFast.packedGroup 6 0x2d4405b8a2e8d230adca2146858ef24382302d6d3202515268ec83991f2512764f68dae877b3d547614143826a0b4a042c3bd0006069424e834725b6055c0d1817102860214bb192671b7512762a48003034a4b6c0a1808527164c4424e86db11ce0154814811c893b0aec24e45498006068c0b8922f02864e2c0d283bd0a921b6c1a18db7057a239c0098d411c4515c602a88e68a930ef424ec1430b92000c0d1817125b602141f597631b750ef6308814287032f1c60183111771050e0018143034a4e0c91780850c0a0d1c1c081d3056a0d041de86a915ca0a048fd438182860d1c00181a527064e2c9178381010a18140e98341077a1aa4b81931b1ec2246c15e82b30cc64c8429a901b07e6114e5ec8bdf096a2f521dec65f1f5a3edc2a48bf1096a302a0a1c3bd0006069404281430d52068c0ba942f02de48bc3b6937d2636181498882b508a60cfc1a4922324fe4562229c4530686425413f445395ca3f140b043bd87020af40018017010a050cb81938b262248bc98d88dd05660ef4354891b034a04a496d860508a60d0c990849d02c2439402a83f31fe5114e0018017010a050cb81938b262248bc98d88dd0566068c0d286a925b64df41c08605069215c429a90291cf5050e1c08605000648bc96d845317222e545c98b0117062e34100814313f20ad44ce8b7e82875e0c402879902862e5c1a18b81170a0c44a3241438cde08040a18b8088a7114c00181a527063f9400181a527163eaa323c5ed2ece48ca229c0030346059496d922f0c0a4c443238b91172a2c045c18b8d0e1608043378453056a167470684a509c24e345c744538cde2c044fc955b094a20145c787f11086114c20e868506861aec75b4685972e2e2c3488b808c8f000c10b83bd0346059496d922f0702021430281a50c8e0ad43428343195d1a1600181a50c0a02141c0922f25b6068c0b28217077a191c15a8e0d26221a14205902920d23bca342c003042e0ef40d28605010a0e0491792db0346059432382b50d0a1d540018217077a06949c180850a911a16aba8d0b1f3617bc3428fb88c8f09ac9c1813d057a0a943238b6d06864c849198a730a92300c5898bcb140a2d145e98207016e06a41608753039529ce36c891b14e52db69c1865f0a921d566018b13097a302a323c64718062c4c5e58b6d140a2f9c10080b7097a0d340718c0b0eaa0d0c0d48bd28c8f4e0c2a4865f0db237c42c345499dce3804aca43bd81463a421c0c08500064e2c30281a526220aec00b854907021784323881902ae21dc9c18f1d0d521a9c33a84091bf2101c05783bd1fca00647b2d02517213c7600181a50c8e4e0c15d801702ae21dc98883810a9218147b28fe527762e4478e8b868c8f191c00181a527060e042a486051fca102486f46478702000c2f0938b056e3ee40d1859d0723119c20343818a920aec04280030c0a06941c086a92e064c6c353937d11e619dc1c88381010a000c0d286a90a920aec00b864702ae21dc0578413280e0fca323c381010a000c354938b034a0adc4738013050609fc1a18ae48703152415d8003271618140d2931106ee48bc40c93831eca3f945c88b9513f22e2c5c18b8d1702081c188864707013d96001938b2622206491782b7068232be70682812d1232ba1bbc5490576181400181a5245e4b6c9c1837707233f94867437780060adc30581a31c1a161c1c881a5271604a404283770239152600181a50a92074c15d840901ad152600181a503a6152278ec4b31715152600182bb010a035c1f692db0346395408e40858a923c743098003034a4d0c30280851eca44ac20591bd068e47ee7f28f81972e3e045c851bd9fca437e5c88b0109762e1a7b2d38b057a17b40d195470565021678e861326ea000c0d293432716181486f922f010a068cbc8817522563d947f282b3133545667f2913397222c042528b8ea257045c86fcf1d0c264dd4001938b057a48bc0d181712f223d941594f1d80063c743099245034a068c0b782b505020a0c1a09095802605820c3c217030d3c7686f861326ea000c0d29343271618149889095057a0a947b98f1d0a5639ec1a09321224f0fcc20d4e7ba45e39ec5c890cf1602101c252841b075e2e3a73dd0952bbe39ec14691fa9e3b0e8c92282170aee232449886a5066a1b64a1793211e3943965f68b0f09562fea86fd2db0005433e5c88b83171a27e43ef8b88a14716148c15095842e01340518271103d40765ca8b8306222e027dcce0d0b0d3ede5cb8f81896a2e2a5eec31117b93d86988922f11b918167b08003034a4c4491786050d524c6c9be88dd1e95181600181a5245e068c0b886049ee7152c6fc45498c1e18042a44f659cd214a4b404f61800606949c1937512e13cd679a8f209eb3437c7f1828b224518169a197910c093d0e615830d183d3cd6809825d1fb930be18d830d185d3c7624b86c89e2317b491980f72ed53c0607093689dff5aa4210901d22320f6c12b91488d871b0c5c84efba56207ea302c6052ddd3bde1f593ca9d8758541c48e550aa60c224f6c0bd017627b275fd4a91cc30d1c1804e23856617b420c4e01ad7e0a347004bad8bda2eb2709c677071d2ff6709923697f310241c64971a12a3bdc12d8970975b03dc159442188423c7412f82531fe1105e20b8eea973740748da4ab387c6))) (q (ReplayFast.packedGroup 6 0x103433186c909e606dc6fc82b71f7247bc7c049ed88ce0d2224ec4090711119e3088613001a119c895888f010a437c9a244678682119c309800d0006021423982bb01ae0adc3058a090d4627343488675093a4a441c78daf13da3bca24ec0d7267a60e4814849d1de5282606b869b288a246c2068fb91e96198c19b84f31bf23c2477949dd85d2026a4c1d72d26ba42cc221909c88cf0d04309800d0006021423980d12c9e0aec15b84090c16119c47e8691219e3c7c504809b05d247ec6a24691801a184c35186730006021423980d12c9e3d2c11693830d224f9c6bf898288cf1a6ca22891b081a3ee47a58663066e433c2798df923dd026e04d91ff23c60e5c8fa437781560cf2068c6110c26003400180d1270651144ee819c81a300340018085056e184c068964f057617c47a5860b177e0d1c1a08467032e055c4998377126d119e0428473002e067402c827108ce1a8c7dc858712362b9477588630d920eec8674bbf80060344309800d010a3d2c3058473056e2efc94888931f4e3ef451b838b07f60a342049852977f02140ce84670d463ee486f8eeb1de503465df81d300062efc0ce817102de4cf40068613010a11cc1a3860b1126382ca2f849701a12efe001800d0c26021423982bb01ae574c204838b11252776351846788ce224a4e8ce81193d00363088003001a486c0ab86130be20adc1a080852706074c49b81971e9624cc1bb89d11e3a3d0a4e8ced708063c221bbc8931f4e3ef46578a371dd6100c8c18b7f171216142c1975881a30d04961400d86ee0344309800313a2277400686111e860aec504840913da36bc1fd901b177e2f745d749dd81a2184c15d889313ba18446178ec32ae65872617c611056e3eda4e8d35327ae19f44e89768801b3d2c6e1938327920034bb48c2e9d870aec76149dd80063d2c9c1884d288a4f24117933d27ce00544ee84f710324562502c4c3161d0dde308837693fb28144fe831113f528267fe80848fe7285405c8b288d6340b41e6901e86ef1ac41bb926701a2184c00182bb056e1fcc7798f4b08423da49c1944507b65da47d08a0914293e8603f80b91f423e743468b2c9413282450b80c514191ac61bb926701a2184c15d82b70d221ac4c1c4a07946202dc5ab47f38eaa2e1cbb493831e951ac67f68c0b140e2ea43588c048d233d2c348800c86ef034420483f307420344309800305760adc1bb8ffd254e1fca7fec2b71dae1a449c18f09267a4f9c4e14ed79ffa4ac476b8ff70fd60e64ba096e6a5632bb41468f529ffb36bc76b8ff70fd60e647f38ffd051240fa953c0030c263d2c9c196d4a503445493bd8511a21499e068861305760adc90d93831e9632bc51b8fb713da2e1a7dbc2bb07e610241d0859d1f6e1fca761cb8713da28da4eec5f11e9610843488ec313b9034600182bb24360134068521badaa000a8fdc04d05760346068945b010a027c52a44db8806136a872d2c1241d1dae3b585b2929b029c4a642258b664a9c1124e339c661d8280ec0152b093d0e80e8c2f985e2d1418a8c169307260c7a14cdb86360c3466d4f619e862e2a7a7c0cf019609c278ed61508e9386e0cb892528b52abe57683dd1b5d24e61c4838b09fa563a494cc8304da33b2449c893125224e24ecc459127d260eb7e8f4104a6418a0bbc4771a9611c2001c0030c2605dc7a740038c22000a491cbc717720c3c53a400380064392006cf6908420a2c78e40039ec20adc3058f4f0006184c15d90df288a1a6c206891b1e963ee470d91bd13b23fdc3f5800d00fa0e6453d892314d500362048f0923f6006c4c1800c93b3246c00190df05762abc06b958903a2104c8f78403001a27647174aaf857610248f791fb00da01c455751fb871a13cc33151ef95da232c1448f529c2719d470951bda61a2e027b0c6131e9e3d840bbd87d110619e40bb86a32bb20cc48de4dbba57a36ea8dec60b11e53d867b0944521c9456699396fc9ec318443098f4f1ec244ac042979521bf1b642064f618c2602146cf82b71e9e184c0428f4b05761a6c3058fb91ec2437a89ac91b2f1944ae15d80170bba177c6cd4f619d223d841cc88e4a24301f410393692bdd0d861f18360a1cb184cbca8f4e93db27b458580b713fd437e5c189df14c22e44b218b969c37386c4fd5095ac2a11da61dc585187540e61fd901a9d0b027c7424f679aaa421422490929dff3d9c2ec4b9ba2323c82449d1b511263e1a4eeceff1c022e6c4ee803d1f8b16148f74fb7946e3dbc7d5828b0a913eae8b683991ed93d86b9291d89e9f11fc00140b183ea02c278ed72304be094c89a4b09960609b45844ef397222c0425e8b96995f32bc1ec83d720291fce5ca8b7f172227e43f98b8895ab60b48908aab06362b52761ce0113ba0a2c2104dbb9d860f5c6dd4ec3a36e0f2c8e34eb783fe279a18ec2070402276a18bc31d20720c5a3f9c70b0fe53a46b6d91b69cf7029406a4e23a36a3e1c12e90f89c033e4c8a4825723b136ee1e891ae995f46dc1ee90089877147caa9822a98533e541758f3897a743a416e911297972f2c17382dd1e9d2f2e7c282d91ebd2db68c490f905c246e218ec31d062d2d46008838e94e300745384a73acc22e542b48c62933b2e4c5cb85a7170d237658f8c3b095630da3aacc41170e0c5461447538ea602f405d89f48ea7) (q (ReplayFast.packedGroup 6 0x5b544e6890d279206740ba817102de5da40888c3f1c56382c1598f4b01064f2c4a793591715020e20583eb0c3a3c7a014d6d5033a05d40b7933d2ed2044415d82b51bda026c1a482c30746058c7b98143264e1d2c01494f1129e4d947408c1e8053058c0ce817502de0aec1d193272ed2102c0419365067e00a2041c40b0792058c0ce817502de0aec1d193272daa1a1cbb4818301f608241ef8083067f528481842c3921a2734715833e81370aecbb4933d056a37b40ce817502de1b2c1a182cf01360e8c0b18f73264e0824014894f26ca30dc5c58c2b183e0c346574029833a05d407d83c90816253c9b28029183d08260ce817502de0aec1d1932702c65b543439769030603eca7883c908160f7c0418841005348840d78fa31c720d54ae7805f2dd2161401494210e4e26d428f851b058643da014c029049e09647f74083a4423bac3f5897500be020cb74825904a6007c7ac90450a360822041cf1f01061c94936901881375da40ce816f059e4cf46f696d502ea24344e68e0b20524dcc9a3809b1e12224c6a282e917020d6c60f53739e964bfcb1b8b8086fb13cc1be4c219ea64b4c61051f5912a437a690c05910c50ce60558135067234824f6c9ed129d429620584a6a0a304d49b950199f46151c82898771eb13e960b8945f071e140c4314da3a6a64f5c31690a48a2b608c28a91f50a3647ca28ac5130a2a47da653cca720323e92653cca71b46328a9c6c3d729754e2e72986d32d494dfe15d8e552bfa102c8fc537994e636bc92990baa6e7050cb3e8984a6df13cc11753699ea636bcabc88caa6cb1fac7fb839512e94d8e1749534a2a309348a8535d91264d647a150bb9ea6232c6d78aed21da42ea9accf5311960a1c6d750ed91263d4c173809a8d6343b435885ad07aa47929aac0730aae102c1c6534f8576102c1f99245308144d61709134a6973efc1598bad2d39407e929901f07ae40fa929c3dd07b247ca876d2530b5a40fa610caed1b5e50844654c178dea43b2420cc1d1842305c4208c0ca66f423c0e49012a5ff3c343f5839712e9345e1968d172c7d151e14382890a8d3e965a384bb198d3c36b738fa51e194b6629895969f4b3e94b73521b84525b8496c5001a9464cda09dc1f5027611a2501d21b140629d275bc1fd1d6d3e7e14490009f2f0a8c6944c15982a2e42791c70709c13c167cf8f9707aa3c8a0a7cf05029d3d0622b894e9d43409425f8c609a3b30ac6288c53183e3a846194b7d813e03e24c1c0b716f90d6e7a0835b13052dde22091b096e346e41709188962b134c26b84d91a39281658a8a05180924c62f19700895f00644648930895b19e4058448b895e122c5ab8b77095a2dc28dfc2452e564bfc8df5019897213145a04fa19f4232cc66384bf19453e867d08c9f096a329a7d0c4b3097232e278ec1210882133a73ecfa11e3a331c2548cbc91df4f5473e400b87a2002a1bfc70506fd2236a8688ee895f223425744318e1a4e5a0ddc1bb08613e661f09536855f165c15747dd84321f724d9c017057626ca484c017057624226d5c6012031237e10a88de824b0b8c092496f8e1625ba005c43f001523c629788f09adb029c7cc4c2f86c636aa5b9cd6d16e630ba69acd6d1ab21ca63948d34a66f318462b84b116514cd6a04834302454cce40b864ea65b17fc35d94631a814c7e25e8c4c9a7334e4058531d812e538c98e8276934b00ec4d25313816e2d0297ccc27163212f461152f38f4e161a976d22923714b9e31e8478a5870d0c6a040b181620c1a2f7c2a50bdd4b0605c8a12a37717b407b91ba863b081418e4c1b816e306a95ec0bb13e10abe15796528cfb13fc33e96789c47388c1ec8f34a5631ec493683a6a54f218c0d15267826a0b3a90dca03063912beadd84aea3ff019c1ae5175a46e48cc8ba4de9a1c65a646f451fbabf607528a6d699229a0b3a7dbc1cf10bd22e67db88b9222614548874efb88b6116477d51e380d25bca7bfc691289923be00b956711dd324e3378c928ce30e4c7bf44af9a2212bc6a944558ce2115258acb15011937d610084e090fb4a444738df502c1214e01b80411e65129e43e84a710a501e61218079252146ee19d95c303f545d638a82432e5601ac2034ffd9ffa161a234c0f108d145664a097210b0d44d69698523045653440cf4fa19f4232ca5cfc5d70baa2e7a895d4e10455433e8cf83cf200d3ff63bc85ee8c9b148c326822a9ff31504ab74fbd91664c3a454c8a914490cee0fd833b25053ede45c85230a3247d248fc91f26553e8665c84a319613c7624f84b51981214e43e88531ff13b5e2b385f8894f3fe425384c116e13b0e0db8496985f2ddc2548b70919f0f844674bdd8ace46ea5dfd175302927b609b972e8d231bd437d8ad88b7b2eb491b92328b733c6c12f8fe68b5b0f3c1ed920888cf09143bc86bd08cd13c627984fd09fe4c247694467848a090c6f6877900360074278400da6063e7c1ee8f2280070aec00b800d0c26000c23385bd0b721b745434467801a184c00180d1001a184c001912b21be0212068d3450d45000e308860b000627b40068613010a11cc068964f08ce273415b8691141240a404d8aed0b5a0ba41738d4527063d4a2d6cf1f17022ef420485ad175d28260e7933c88cf184c006800313da021423984670d362b9489a8f4b1236) (ReplayFast.packedGroup 6 0x1f6c39a88270bfa3f0c58b85ed164205ac1cb87c49f87081407093fc963f2ca446085e10bba177c5908fc3165a0064259967b163d3f0e15d89ef0e1605ac03d8b009f6b12cc5914fa5856e2c0458b80e12789303e01482bb181d3e7601482bb253d38d67ce870d1c693e7660087091805225e01482bb14c22e4c5c18b9102ce225a005c54100153d9616782d100464b7a53fc029057629fa79ed0f91e7a40227a3d47925e509e62c282789e77164472d4f1f9f863f4c1448fc08cff3f2433f4a7f94fe2e046068c25118e308a5dac3192939281623585bb22851c868d994bb2201121e78f965523e10236502808c82db023c5dc89fb040e2eac03a848717320384083816d0e6a2ed4403955b2c522d142b18bba890f0adc5dc89fb040e01d45dd870d2c5205ac4038bb10e6a121c081923308360ebc5db8b81016e2c1425183471779121e40287f10f92023c5d5807506ea0e749ee855b25322ed4c1f84730d4d0d3691f810282db05b4269834d040e041c399872f0e6a1fc439088070f0e069c791841d090e2ef493f8bb69e4f023c0424f1f87b20f5c81d4f058a4e271c9874ea78a963f62750c43d12bd3a1e22583d70199308601d922697ff18447508e870db61844acb8bff042e30845b18ea7205248ca753c593042e5214b29801b1efe101a750c5ed26693a1eacd84090245104e20882bb08253a0617194689cab0a84a21408b802a00740454e3980c603e22acc4570ab104ee0f8813a933b41a44ce4d2188fe3ed268bc59b05053146627856518a132c63768848985b12946584c218db616ec56c454f9c1a1bfc2c340db8a9e036a52fd82114bd2f7e10298708f5b1594b6387ad07352a3e6918c49191527469d69763101d0c2e941830a936b116c6bf40298232045c0428029136a055c0888936936b00a44cad33d03a91a061818681229d23e675382b29173147c9de932e805304640148084914b23fc1c748639e4e3c1222ac16d08a921061fe8355815a0d54ae1474b8716553c1c4472781325dda392d063049a3a3232ad7172ebd18767758f0d04aa096c4764029823200a22b8c8a50c790eee1f693f285e7592ca948c26815702ac25b84b5165d00a608b802883830704990416f9d0e4baa055cc6109862ca2041cf4704ba4162014c02902220bcc01480830156164cc0596d50d3a18045b140ab8052044417980830052085c08882bb2ed2067499e96d502de05d47b9869f0d3a02ac1dd94f1082201641f880af24660e8c68b8d7f129e406c4e843bb8576102c15a8fb906b759acb4040abae5249842c3801328f1024615a808786865022041c0290222021c0418bff14a9020e043802905760ad4a04808306861722041d769151e0ad4a42801326923d2c0ce817505765b5404889950105021e0148087056a510a043c35b005204441dd808714aa02ac3d392630819021e1ad83bb0052085cbb48a8f1e96021c20597f900b20fc4057901b16162f6425e91f517bd021e014869b05760ad46858fb92d1259ac04343bb80520444179835b139a2434239802902220aec99e83bb08220ad42ce9029080d0eeebb48a8f1e9606740b7840b1caa0ad468b8f3a86b700a408896d505e70ad40cb8bd684135da499e88f880ef25041044029857600a403b82c38d3e15ea03bc029057601dc0d9c65501231a6c71d40778052044403b937d1c96295419f80910586102c0d98c2d222a3a8461e41b38d864df407d86cb15da224c6d78f530366096c12c83db1f390b0e048937d1c960cfc88882bb01f610441e4936915da224c6d788cb1ea6025c2c292d304b60efc12c82d9136a3e0c19195da8367444461040919c964df419f81b308e63efc04841b3a6fa0cfc23a86c31e9648dc179863c81233d2c361407780525114014819d03660b0c02c92ff00ee0fc4431809107764292161c1751f4a511402c41b3a68e5fe42058091833a05d472a933d2ed24bfc15a8ded1e96266a014c02901220b0c0d9435589260f12161c54d06a906ce04882bb03660b0c2e49355079200a4a8795a501f60d6c45c8daf119643b47a9809725a644ac061435b81220aec0d982c30b924d54014950f2b4a4d62161c02901220b0c9b38354858700a40d9809105760b0c20591f906ab0ad494892d4858711d410a84110b8216ec34882098db62d8c1548ffc8367024401482c308164e049c180fb036611cc7df8aaf217506ce15d80fb041206ca161c02927060aec20883c901223d5407d82c32175082615a871483670cfc9bc4091822200a452a82bb013602441618209268615ec922869d08e6602c1aa840b03665ba488a8d0c8367102c9a192912bfe06cca6a928526ca406c5c3435585761044aff934e84130b0c04d809100520aec10493830b923d2c19f8f6484130b0c04d809102220824014433f8fd63fdc1cc8f0c8413102c52a82bb01f64e0c94888e71e96004c19f9763071a082219fc3c921760e3427e83f32bfe4e1a161c1110ae200a204dd6152c9e11d2048c0290222239c02a801325224e0c52a812905760ad41a181c30d76024404d925d0dbd026e7a5809b08e61a8c33a838f04134d648768b80813711d49ae845d2de64372048c6bb0576102c3bb8d4b07c2125404884730af64d72048cd7f2cfa382a014c19d02ea0aec01493c926fe026c922809124ba27141f08d208137)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c8d09083267213fc2f78f04805f2ff487b802f2352184c6c19007265e46ac2938b230446458404881228447464c5fe90f71b06401c99791ab00764a7414391990446543c1729082964700bc8d48bfd21ee360c803932f2356149c309800f164622f48cc83eb082a565c5d682bc964700bc8d48bfd21ee360c803932f2356149c309828722c2048c36d8b228bdf2ffc2f74d83805e46a45fe90f7022e49548cc8525117a385c8d5828922c2028c6c19083135e464a70bc3ef06020d1ca7c402f805e202c8cc8bfd21ee0e4c1cc919d234a3e140348fef116e464a405cbfd21ee202c8038287051a45848d583eb0c224b62405cbfd21ee045c4e5916105123aec8d5402f97fa43dc28c88bd09de35a4610819323323e140179007210604541f680d309ba540a33dc04703365a9a06cc0450cf5030e8038bfd21ee467c8678990801f40c48d4854d001e0a848b082a9052e030c8038ed31f0a021406c91ab0c1e4d6c2bc893481b32ff487b919304b200d428f82890b0a489c3ae9269101609dc8cf809307c6036470b90829da7030c09590068187464c00782a122c20a5c0618f8500ce42e476991aaa17340c48d488350a9a183c9ad85792dfd030e81891a9001e0aa403a808526ea24d406191ab0c1e15e2061d03123520f740615031801e0a848b08bfd21ee40c47c290bb050e42e480350bb97fa43dc8188f85001e0a848b0829709de1d74934880b233e0e641cb919926d64672818c06717fa43dc00782a122c2464c12d92b923262ff487b8045008e401c84182871c2d3b4e95c8bfd21ee0114023900721060b94417400f801e46a48189399001e46a410a8715233a0e5c7c293d3297e13cc27e8ed2a1730e641dd9198a14b00a40aa901ca0633e1438a92409c3700a470d400fa062401c309800ea0634f3403793d51f0a153412280c307ba46acc0c935a818715340618245279a01bcc0c937481872ff487b902923560a3401a82a1206245843bd9269012e1cac3ae80c300fe4cba818c297054240c2814c54d0c1e5bc27fec04925712ff67fe8bfd233a40a41ca8f8497fb40a47c28bfd268e46640018399235214b4bab50698a96492a814d02926ee46a2814c049268e40a48cc5031a4a24582814c1192ec20e4c8ce501993561aa27fed34723311376031801109ba217a7f7d325210502b60568e4289b7136c7174fd3808a33fc47a4fc3808a33fc6c1809f11c64bf27dacad9114910be952949f085d3e964ab97909a0b0f8c06b450f8b0e1034a23850e98f3585438a8ae896ab4e640014b51a6a257c24b1d16512c647024ffc07d13fd2cbe8fd958905a92cb61b5926509e62d42595c45d20512ca62958900964f135c26a8d04953f2a9454f8aa323be2a6a592c045022a23d2591c5271d5d2c869198bad0bda2d547df4b1d87be4e0258dd73306cd2c6601d950718410abea3c82af0b0d2c5ea71941f302d2c06505807f17010e460fa839093df4b0461b48cd919a18442798085011e27bc2e483e108320af491994ff2ec205d4525c047034127be46686110b82106a3a8c1ff016e1d424a2c28722d923e62ea85d718f1233608c808491872eb420c48c1840e48e20dac1f1036a23e245fd08d217a42e43549534912b04643f7c0492ec11f1639e94b128ed1c6ea3c86de8c7700a420d430b91020c2a2eec5e32ced173e3068e98830323cc0c045758576023a064cb290192292c01489ef040e15d45978f23100e1cd42ee8fa5165515d62ee8b2b0192292c01489ef040e173c4608b010aea0adc58b80e10c762cb4320d55b100e1cd49e2463b91e61b6444a45758bba2cac5808b1b16320c342e782b706862c5c23385751639177632086cb0bba2cb40648a4b005227bc1039629100e209c46188bf16023b5c2b396d92efa3ed42e885d30a361c6c31d8b188c832cbc2ee8b2d0192292c01489ef1602159cbbe8641164517760648a4b005227bc103962910021e842ee8b1b100a1e642e787c506862c6458e925f164e437433b8b2528ca0c3458047c5965e12d459145dd8192292c2e781730bba23cc6e983488bbb173c47986bb128a2c8a064c5dd1656032459445df8e0e1f143f745dd9652177c59787072bde201c39a82bb13de01f410282b70bb922c640381e52765225647988cd1295177e58085df13de2ca459181830b9e230403d8895165a2c844588b1b02ce396418987432c621e5c37182f9046e0adc58b48b18cf223cc793888f119a273423b86592c2a22c45744b2193de01ec594820516561c34bc19497281a20f41ba8b17164248cc20d83af128b127c5934895863e177c4f7807b16521c2ca4787c583ca51fa2efcb2905762cac064c70d16022c64064808106324fb22eed239162d173e2e7860b1655173e2ee8b2d0b9e5b1c41988090bbe27bcbc18b288bbf177c2ee8b2d0b9e5b1c41685650052292c3b887471602020418f8269031e0bac58c45df8bba2cb42e796c7105a210c0148fc31495177659488c10f8a2cac7e985df0bba1bdc37d8019128a1b7a3e2c7c5149600a44f782070b9e1bec4608fd32db2156c35386a308e62254592947116413f4e0558b229f871a4c58047c58f8a2ca258fc70d274e46423e2cb231f8627bc3e2807d1656178458f8b2122162cba7e1cb0105762cac38685cf2bde15a49cf47c58e1a173cbc18801100e) (q (ReplayFast.packedGroup 6 0x41cc1f59596a32746847ea90c1268e416c146851304ba13bc3ae926d072e464c85451a1a182553482d80510212045c55989cb1d7642bc83990c3051213bc3ae92692f953c661e49264821304248508f191e92184c89fc399218104268d0810920e64d1c82d8f191e92447c1cb97e32151042678c8f490c26430489f8fd507da553482d911f072e42a40848714a27f18448618613218216148d2828b235618448618f191e9217c4c40839707aa44fc85451aba68e416a8d2d1a11e323d2412e905b1e323d249a391429e33469403490a923525cec78c919920b60cf486091a500ce419c1288069215214fc02d85190be2430c8fa8fd50076460c146956f0b0a160c14b91aaa3eb469403490a923520aec1f6887ea34b469485484e5235146ae839859d215d469615d8f19234a0d7485051a5857646ac85e91f1290617c48d2919920b60cf48c1828d0b0652ec85783fb283a526c1c58559185d47c619e90c12332416c12d90929e333c6485082bb06c646a485483d923573f540229760a353428419e8393218144fe9b590ae8213468415d80d711b20a9c7178f49227e04248d2513f84ba0e5c8549237227e2e028d2c6112185468630990c0a33f045c7ea410985120424839519d80ce4ae28ccd34721420cf4860804902324586bb08393215114e629c94ea867b0cf4a6390a0a29f5fa43ec433d8c26046485e82bd052e184c922857b07460464950808f01160d8c31d8473264e5fec20c923307fe17b41f083e3137e24d48618fd5129e213c3d8926924a20cf48394e7b808a39ea027c04f25a1447e88f8fd507320eec850511fa0ce453c88f803504ae35a43ae926d0a324584861914323274dac857916d87aa160c04c8b19117212c41d5516187323bdc850514fa29e3f541468287218641cc3088593138a450a8a7d14f218639861f78e60a29f045c14490731396450e1cc90a09cc3184473085c8a27f0bec849912b85b2003a885c3fb2a7143de1ef94f0936b189c4da50cf9f7e2eb4aac934a956702945594303a476101a0bdc17b0605408e9769229087e46c245ac8b520463182866ccc305762892703c03d1c0d42ee2258151808205449838366a173066c23f4e9d8a4e5d8c74e8572a10760f499842af814e0aba43bc029002e1c7443b4e9d8d3a3a72818d83d26cd401e12a825b21993f367e68fe09fdf3c34477c97507263fda125c0292c9e4d84bb4806711de092c314808b05a927a66418d3b1a7e505451e41878c2627a40c384011f330a94b9e4f8583de2f5a782cf9505c23dea769c03b050e54b23b7c6790ede0cd419696fe9d4f252c33c892f1c2d39c67389651160939c609f96869c2f60f4aec96789b07184c5334bfd8df61bd4008801503012c8e98d9703187d0426150810900d601bc5eb410d9c360432525c2b312b607d452545cb8b1e172a405c1f503411afe011801304f6256a2f7d29705d24ccc3db45b786fa0e32272c04b257108a612c82e51ce1030e2bd9357000502fe291803505ce0964114409182325d82017c24d135d003e5fe90f7001e44fc017824d232500be5fe90f7005e1d943dc80bf233202441e4895f01863e141cc8395235246948ce861309ca10d421e91a0886b152c09794d908ae10d427b86bf300a10042fb44e5805e1d943dc8bfd21ee02fc8cc80910792257c2259082818700bc3b287b917fa43dc05f919901220f244af80c323520e4c8d2919d00d2112c7f740c3823200bc3b287b917fa43dc05f919901220f244af8613273215ec1d1808b234a26ac239932709c9024605f919917fa43dc04891ab0a3e00bc3b2872b0bde03ec08c81171f0a401c1ca828d07ba467406195790b6e45822f7cbfd21ee02fc8cc8043012246ac28f802f0ec24b143b2872b0eba49b42f79007051a157c8cf880b1f0a2c8c8ce83932352184c9fd4b23805e1d7493685ef200e2ff487b80bf2332010c3b2872b0ec24b1404891ab051a147c2af919f07ba16dc1fd9161082a17c496b480b87320e548d4919d0c2655c22f7cbfd21ee02fc8cc8043012246ac01787650f7217bc0088045009a3e14841880b233e112cb0b480b817e46641cc839523523a9c8ce45ef817e46645fe90f7012246ac28f802f0ec24b143ae926d2a5645841448e7b233e0f342d895210be20fd420a40bf817e0eec803422387da513a05fc223017e513c7c24223812246ac1ee880b17fa43dc28f802f0ec24b143ae926d07be467c04c9279163212c4bbb40bf97fa43dc405802f0eba49b401d87650e561d8496280912356147c2af919f26d6088c8ce4091805e1d94395875d17fa43dc308809110160fac298973b2b2e3e148b080350bde03ec08b9007012e543c05f81c9210517beb9d8f850c220fac298959722c249b475d9007082a0fd4111919d26d6467c271c3d32a41088e1cb94f12351024630880911d7e401a048d199012203ec2714091844646a42f78f8517fa43dc0489161050e02cc01787650e560e54061919d1f32006c75344e3801e44fc8cc809122c22ff487b8223235217bc7c2805d09c60a5c76745ef8c2200bc3ae9247001e44fc08c8969233a5f247bb4223805e1d943dc8222812300bc3b287b9012246a4111d1a517fa43dc2928afd0732112c7c283931fde01a48ce40918b26085c3088bfd21ee149cc0585cf07920f844af932d087a) (ReplayFast.packedGroup 6 0x11f40bf8b0f11021dbc5e846b1933a23840c08111022e0ad401482bb15162be455085690b565d5441688290f324b94358937515f640fc90c885d017a11f455d8a5b02fe2204564876f926609b48c246b18302267401482bb15162be42d5856911c2045c08c8ab1043a1dbc8969347045e2bb41fd86b08edf26740148a8b056a060415d8af90b56238408b811902c65ba438a926f16521dbc9b24a8b933a23840c081170232020454585690b565d5441687c926060e7a545c8e1133a03ec866811702320ad47ce499d88160604470899d022e046415a8029010a2a2c5ed8a7e951700a454584bb01920d1c8624bdb81020c64790911929e25fe46cf499d856a0aec5c88bdb133a0d1c25d80c897b70aec07d874d17222dfc9128b9291c3102c15d85c923f25bc408c8029010a1b746cf41818816046415a82bb03022f6c2d085c918720d1c7ea8c0f279202044704bdb856a102c6078bdb056a102c0c081190816045c15a802905763e7454c8ad31faa0d1c1a08ad7274a2b027cec08106323e4c7a294431f393f5601482bb15a22a645698a510bae15a410096d89f3b020418c8f2105163db25edc2b50816060415d8bd917b630e41fb8f99868e3fca61cc02905762f645ce8a6b244a2f6a607cf9d175d06066078b8682fb5bfc36c985482f33dc4499876f2d1230e40bc817d03023ee2439c70910e53e161b884f32a013d2600e801525711b161e486c506e63f9a362c3c90d8a4e047e846c59d7e4dac813821b0b420f24a278f2d00be5fe4ad3926506d641048198013002a13d427b82eb07864c9c1fa84511efe267c3ff8f490d893dfe3ae87630f7a205c1c184eb10a13d264ac8f0c9d7f0f4475f83dd20593d06305841a9d7f3afc1eb91e49d7f0f249f94eb7822e54aa6f8c6fb1be122ae22588aa9173147c45c4e3b83e23e122d8c51d0b61191e07b86469a2f345c9ec40d9822a0362556c06b15590e4637d83908cff0d8c33f40f181e25e026d5c2011d6d27662c9936c810f0aec0434177931605da406c5271b5502c6b3a80b08a072764705433b8c620cea278c50309e11d36530802913f1006600c86de869f2004972880d069e1d3414f8165285530be02a924297ff2ffc02e8441206d2ffe21f844d1f9d249e493905b08824492493c43f089a414a489c5c1124e22cc50240878232021415a85930506006c04397630b92048c298840b071a24644eb89131af600a42d0811925aa3d2c8768a6597322c145328bbb1772175c0fe960492270ad4a438593042e5214b298013003624dc48944f98b8213e456c4989857638ec3514945928a440a055c0c901564c7c6294739820e1ce408248ab8796030244dd151221d172e9408bbe89c70a248b844a9a98661ba084cb45062a325202ed0bd09c6428402e90c307ae042219ec3fb08250426254905b067a3d2427190a102120e64860852d0aee152c5ff44a98952467c19e8f491312138c850805d21860a341cc94bb072a4304854889b0a9642bc1fd8f41071112a62e590af09c6428419e8f49006e01748618399072a4304854854b11363f5445584a91313096484948ab8212152cafe805d2186138c850828920e6028c45787a70bee13d49b685d91c5e0cb4ae9800f29ae235c85b44a98b06147491394bb0eba1d8493692c525d2253c2548457074a0fd41c4489b80ba430c19e8f4909c6428428e909304b222e22e5c33d1e92017486184e32142042475f90c1072a42a42a5941d07f6419c20a8389049e0f8c22b8fd5185e0a34a5d433d8b963f5408a8045067a430427191612141172e8cc905b09c6428402e90c30a3a47c445c90af00ba430c8cc905b051a0cf486084e3214252ec1c9894f2152115c1fd9554847f0feca4d405d80ba46647a484e3214204241cc8395218225a4854405d80ba138c85081191e9244fc02e81171faa04647a480fb09c6428482d85250212149c48090bd20ce3a74127823f0792102c2dd957920e639d436d8f99126908fe293889b23f259cc2e585f680bb01747308fd480bb22ac7a4905b2126096402e84e3214214940218109047e149cacb898920e6489c3ae926d09c64284084841522da2ffe1ca90a8847f22ac7a48ebf2181017684988ab1e92416c12c8ebf2182149c1f78fd507c242bc04c801709c6428402181091202419c02e80851d3a39d42dd86db126a23245ff9073050e08fc14b839522b242a25ffc52717fe3e6275fc4e3228522ae00b84e32142416c0848ebf1faa464c854806923c6106c20c83c907c20fd485780991efe5d8c85e9501216e22ac24192b09eff17042dd8f7f16c5464e27191a8a2db138c85083f507f642bc1e79520933311cc7df44e3a356464c1ef90af07d6430c27192551faa45b44cc88b8a32753c4271516d89c60cf47a4852b0212093c480906693130424143959720e5138e27183bb1fa9138e2718f49131242bc1ef944e9313138c7a4919920b65cec8618989265e1d74936828d218214648b6498989c63d2408c919291730f5404c932f117226228c9c4e31e92466482d90c104a247fc83348b98b060f541468b19096222e288fc5190fb249b43b3881d1ad215a496e44e3a18204248d08fd52326430c9a3905b223e4694277875d24da0e5c85483eb1eaa4dac96c83f5215e138c83951a5a68e416c8c990c30a6246847ea8109050e))) (q (ReplayFast.packedGroup 6 0x45c15d86fb06b62ae44c48f4b05760d6c014841308ee036c22b92ff14fe4c34b2f889681b700a423b82bb06b6036c0f7845f24fe4bfc89940db805211dc15d966b0dee1bec0bb84710022036c44e40f3804e039c15a82bb01e6057c1ad890c82bf03cc15d8119010a00a40af95ff02ca262c6cf8587074649143644165804e057c0798119010a00a419b89351b3d057e0148119010a057c1a082b501e60aec08b898b1b3e3ee43b4924502c6246480087eb011a020452c415f820a045c0ea834881e704140138119010a039c15a82bb1a16198c572966b081a03cc1a486c91242104a079c2bb023202141618027288a044407380e9056a342c331966b081a1a6c7dc85351aca045c19b89c300520cfc449930d14fd03a615a82bb0cf224bc0798d0b058603a47538663307a59acb3c833111e5041601380e702220ad401482bb0252057c0ae8341068e073c8a381fb17fa041470b9854820b04440738119010a009c014815d039e270c0fd82b5068205e41a39531025252249c18117057624ec22d8105248a1a7c48c802926ca29fc986938b2046314a082c02702320214014815d039e044415a807902be07ec5fe80e713860d040bc812929124e0c08b89891e960cfc8de889281e7252c33c985506b6161c198914681d358cc0be40c5acbe3512013c0e7056a00a415d8105004e32245d28c771546323438582050ad6020418f88fb27ea5994424837502ca321c3339684804f04140738029057603146938aff1aae301c0748c490f121e343a387cd1cb24f8cc458ce106ea009c6a640e9a6ea039c2098105018a0aec6938d5701d2318c1368cf106820d0c07984bd1ab503a615d802915fe301c0408c63022e046415a8f2d282213141ba8fbb010e0fac14940c5820a4dd408c82bb018a03a4600856b094103a6062810501ce104c1e482bb0e1657c440287c90ee203a45398b9301020c7c1cf8b5127da580413440e9818a57c440087db100a210c3a382050e1604149ba80e7022e046415a8029057603a42b58be517ee4f8c1ba896f004e2f22074d5f1100a210c385962310021f6c972918d16a21a54334866b01d22f945dd890712164e5462493e32836191412085890e4503a6af8880510861c2c34a86ed10024b943b880811e5a523c13481e5050e0a72062c10501ce044401482bb14ee2be456e856b018a134c38585db01d22af43368af10d0605fc0fd81a703022974100834f1be906060888029020a0aec5469375056a2204565893304da11fc8c0410581ce4dd4088811702320ad401481050302063c21885d523be464458f882d106620a40ed820504021dc43e692e507f20dd413180c5053e0a7411a842f15022a24064868302fe59bc185442f805209b42178a4f004e295a217c02906822b1c55b842f2a2d098e2b282b500520aec54f8a4d14fa0d0454b8a93085e0c6c10e818d04c62a5411a9516886315942188c1115360204af8831f1e5a13145ee4431918e10c42eb8a8510525b2497281db04020a74529826d06822b0a0c7c181020a15949ba80e7023200a40c784a115b5063e0c081050aca039c20983c926ea045c08c82b50052063c55084a181020c7c7c8418fa32220a497288330f9a20b48ef80e90f0a4f8c6248375031e402c0138aee831f210c3b887c90e8e1594040831f0d263cb41cf8269031e0a1cb004181820a159438480e7056a00a45cf96c7105a20cc3f888430f9a12845f18a75174658b4b1193e317ea06045e344a1856a039c5cf96c710524b9401480fb2d920814b8e874d14c629b41a096cb14d104169ba80e7022e046415a8029057623e40828a791c6a300c5f38b95174e0814af784a12db220042d092e50fb631249f1826b06ea0e5c3f593471e1104162b4810515f6317c0408f2d098a12ecbaa44c585160a347ba94431eb512ee0408d23191650441ba8c5f105a20a43e492e5073e2a3c1b1826b1e120a4e9e49358820b15a447c870d020a20cc41488090f9a4b94af78aa515be03a49f192bf27560dd455f802715e506061ba802681cf0a4c073818108160ad401482bb097212ec26285ad29262dec4638b348b5b039c0c084b305262674470811702320ad401483430b5a1ac43f5876f81020a42358d34702c640e478444c58526039c4ce8181056a0d041a384b30576608425c84b300520aec69f870d2eaa20cc414880925ca58a4af781db159a3314553429381ce26740c082b500520aec14984b9068e2ea46048bdf14f50a4e073899d03020ad414984bb16050a4e01482bb052612ec5884293b0e212ecb8d40e7933a23840c08111022e0ad401482bb0d6230045d185ab0ede21742fc80e710561e0452d8b0f017a40ec34f901520864ea414984c505ce09b448b8c0494b70ad45d182bb14b6300242ec2b5133a1ac415d8c011746217452dc34117a24e941a38c0490bb217401482b5022e0604470899d0d620aec60085ab081604645ba80bd1e5e3ffc1cc9021268e4e04bfc8fe90a8e299242ec2b503021ac42d6834106863fb460245ad8b3a24cc7b896890722161a073c181133a0aec3588c010b5623842058117056a40fc05e8b0f10ba16742d691f30682039a42ec6b10302267447082bb180216ac08b903f017a2c3c15a8ba3230a09b41a08bd08edf2e8c2eb85ab14ea4dd4601856515d640fc90c8bc7017a) (q (ReplayFast.packedGroup 6 0xbc6e8828d015a00d426c80f31dda1df494387d900fe5fa2079c0ad031e3b041cc8f130a963c2c0178dd1051a0feca0e83891ca2115c127938d087a3bf2017c18f1d8202b4017875d24da0f3477683e3022e0e5476c80f307f616641cc829d082a3c2c789845d11210f361e697b6805f02b401a851f005e489c12c8ea4805f217478981170a3e0a244248e6f00220134755805d1ca200bc752485d831e3b041cc80ac831f063c1dd8dd0831f063c789852b10ba43dc776485d815a13643be87d90c2624043b393b11ca1063e14680ad09b213bc3ae926d072e1df476c936b1dd902b66cc81191b3202b40c78f13298e3b041e4885d1ba20a3478589ab1d4a0174172928c831f21746e8818f1d820f7c4478eec831f21746e888970eca1ee4427822107263c2c0c78ed8912f217444d8dd0815b02b47a68f12815b366442e8dd1112e3b041ed80ad11374cbc12d8ea4815b1d7493697b31dda0e4c76c8f0b24b602a4056489790ba374401d828d0a3e53b478988971dda4dac76c80e523fe3942072c53f09b2135c1288061244e03941c14897a9da3c4c42e8dd1111f13643be87d90ece47fc99782511ca1217642e82231d81217642e8eed1103011408a8ab290bb011408a84d909aa135c2c183cd074a1f443df97610fc23b6402d806707061514728484989b213542698289156639bc776952b24fa272c0e985830792071476083a504425f72414c6f506760c1a40ac07d07f24fc40c54809804e4a8206dc28101b624cc27e850502e63b7a3efc47701091f36af291128f5314bc28747979356030a3a4c43d216908261048002829300fc0a4822a8e87363c7a346e38052005c201806913710bde17b87a3153a31ac18c8ba085ef009c50d87a3153a01f40478f8f0f46009c63e8a1b153a01f42ef8c8303225e0c63f95ef0dc6080c23b898b0f5231bc0b3933f0e861d243cb873505ee4bbc63a85e1111e31c41608c6a8f53585438a860b21ba15c20c8c07d0406201440387470e6a06440f283f88f47009c50d87a30f5231f42398c7b04960af463787df18ea17843e6834106862ccc25e8c828f9b31bc5d08c6b061a304c10e8027143601fc63889430582194c7bd47a98f462e840138c130496021415e8fd3297e184c35486a7288a532cc1f85392d56316c14686110d251e9634c891d0a521894bf885868f47009c50d87a318ea038c6408c7d004e286c103864117411e8e6408027143631f410387a318fe2e8419b831b18d51e8e2048c7d004e286c640870b295a201c39a8c731742009c50d807f30e6304a3c6cd9b138d1e264ab8db68f0b190c8ed476f8db2161a3a9cdd713091d3678f828b051a411a394c22724351c8e87e848321fd1c860e490528063371c018805d05be003a018c2e100611b3e28f86ce865306a419446cf8a36441a335c92717fe0a1c146866a8d9b05dc02e843f21611ac64a694788cd741c4220917e878b0f14ad58e612e76124c1ec85398cde3eba249c6b11fc10f161e4866b0d8614e465783c90cd614e4361804902324e6413492a103361b3427a8537203e095480d83c5245a123c24990630dbe2efa366d3b90cd51b0e08986958cda4b22335c3c90cd61a54a2786b19f9a226a34ac66b0792513c7f046938d2a1a4a335c66b02260f2446c4695849a096c8ad466f8cde093412d8ff08cdb027c0508e428cd719b4335866f07b61a4e896825521a519be7f382551fad19b63c183db1f5d19ae126825b1fe20f6c8ad41ef83de06644a3466985465a6a333c2a92e71194e8a692e321cd19161d792328bb701a43f041e796e635640f387288baf0b6c0074221889608822d6c393209d160616c82e520fe41dc1c990788a8f0b64172907e898b0e4c4ba44bb85ca41da0ddc023288e19840dd83c689430b9c02e445b93be29cc4538f90886307d4b59442f87764bfa1fcc20327f90d6e02387d68497593c1ad824b11e61de41fc82a927a65da49489700849705ccb2793610c620cec153824a87f3593c479877905524f4c504868486b705ccb279361065e374c0fd87791559092e9b09309049507f610281fd16ad0cdeb64856519610c7e28c8ff88617472c3904145838a0c2c567814515550c2e09f8141193d0be69c486d4853f0f5c368429d87f624e2149c457114509a601488f484c70144559422188920172108c60d13a507b61508e0d1c761a120edc027057906c601d851f162d06be0e482eb0e821cb43b388ad029a01ec4cf41a78ea627bc064418f80d254f20c0c62729b105f622b954482b3056482f415180fe02044f141258a5a41a2079c3fb25990256227804106a6186408f83db01e6213c05a81510d9e1b343d887b703fa071c3c7881712aa3a04a648167281619bc3d287a90f461e640f6881505f202542c0812482ef1134220921082cb06c42478ae32459057e29981058b2218441f085c681e7146c3299157109d03a6045843881b75a247dc4027820a009c08c808501ce044408b82b500520aec074905101e61b2c1a3834308ce05e406d90df02be1a740b190dd16c624f420983c902ca5ba40bb8a7f0fd63bac7fd825311d905de910802901f606bc7d1876f124e2ffc110942082cb00a43618eeb124623547d185471612249c108415f810a00a46cf40db80520ad401380f3068605e41a3811101ce046404280e908ce) (ReplayFast.packedGroup 6 0x151602981c502c113be02f84d909ae0e5c1c18eb90a8a38dc53386070a050efe1ee86d3051a00ec37884d903ba07ac26b8e8b05ce4b849df875d0ec213a427687bd258a19341c185b3000e017c48283be879f0f3c1ef8b1d21ee513c6fd83971acd0f3e9a384d9079e3754263cdef07d30a3492c43cfa68e136426b94e91b2613d427b93390bfe0f3c70c8e250efa496429f87d105161efc70483831096018470243cf89b200ec14692591dca039471e83cf072e36121e7c1192a950eb6049802f09b2135426b83ad1d7a3c1c1e7843f089a3be46ff8d93163a53a49c084f71dd23c3c1e494d901320e9c76a87d10a7e1efc1c1839700b64c946ca43cf81263c1c1d68ebd079e3b549b58ee90132024c01784d909aa0f4c09283a71bfe1f5402a87e924925efc27b97cc879f024c1e78f0f1e0e0eb475e84c71dd20f7c1f444c7812600bc26c84d509a602641e98125074e37fc3ea87e90ff25efc26483971df2071433d8d9487d3513c1cb8d94824b026426c84d502490f3e04983ad1d7a136426a94e91bfe43dc7748099024b0f4cbd68124875b024c783802f0a42024c1d68ed507d23be424e83cf1dd1127622b83fb16290fa601784432f7e1fa43db823c875b00f4017852101260e4c78783951b2a04641d68ef908865efc3f487b706ce0f247a643ad81260e546ca8093005e1354269823d07b211243db87f9099207140e4867b1bfd084e1ee97b884230a3427740f39cae5f4c75640939dee131c24e802f10920fa40798db50126379c1e997b30fb21f543e8872d0fd21fe43df821304223ac421f97be842304bc1d68ea911360842109c2170426005c72b8e1101f63b4a108c3ad1d52180c31782109137149c75c839722aa35f2108c12f08720eb4754821f11d616349e382110cf6225e75c8837872e35f2317c4d909ae14f41c1805b00be4c946be460389aa134c28284f70c5e20dc6be819b0cf6071426686cb0b8a180c2d2483789ee136426b839700be3ae41c1860d0a8a1ff64808e36875b536422b83ad09fe141427b850d071210044e38474898f0fa40178521098e0f3e22483ce898f12741f4809301e600bc6ce8449098d17de08c8d62898f136426a84d709a60f2c2fb87b10f6e1ef493687e30ff20e9c1d297bf098e001c2748dc10d960e0c1d68db88bef0f2c4af95a51b4112761f48ef701e600bc75a852108920f3c6e243e981263bdc42480f3005e36f47568def09aa134c11e83d908921ec43db87e30ff25efc2648edd038a127476283951b0a19ec1f4449d8ffa112411e87b10fc65efc76e86cb1dc20eb6a6c845709fe482c24e956081273bdc42480f3005e13542698093075a3ab4227823d07b2225a1d6c02f01e6212477b844d01260eb43ea85cf87a65eca1d6c0930ff2049626a84d307a65ec2049c3ad09b213546da8dbd024a0f2494b87b10f1e49b4be983a7074a36a4049857f050a0c8c1968e811b59049609287b71155049630887f9089e17243658124875b11341d68db51b7a3724293860d106e173c8fc96730b1e17dc6e2483787924a5c3d887b724da1fe4be981251b521b2c09143ad889a135426983ad1d5a3b9441b83c9252e225e44b87b6906f20dca7c43ad875a14841e743ad813213542698eb9075a0f24bef489783925f6a1d6c60d09b21354a7c85cf0d9615fcc0e83ad0d0e1f54745881705d2193a448c4d509a636141e997de90931644079802f07c2173c08285310c22172436588491b921ff475c484987c200bc07981050a62564430888491d520e5c9fd8d7c90932124447c3931b7121261f086110b9220de36587fd89aa134c224823d07b25cd21e7c3cf2f664abc9804435af7e185c3f1883726810fa6290803d06ce1ec493697b31dc10a7622b829c867b1d9c3fe4301860235ac12f8e248603096c12c8d9081e7045c079412589aa134c1e584c681e7184407980b30b420c04a5486f109aa07740f586e709a65d446a7930b148103ce30883e9083500be092802f1e2e03cc9e58ec081e703cc6cc802f1e2e18441ca83991db225a4789412581e636640178f1707d63b041ca83991db23c4c2a5860d024a5c9c7164125805e3c5c0798d9907920fac76083e11dda0fbc6e897b324da1ec41cc8f130c1a0e5476c98851d42088477e84351e1503ce0178f172e763b0407981251c5a0cf4776884907920fbc6e897b324da1ec4c428ea104423bf4bf08f0a9093223c6e8811901e621247df802f1e2e25ac789833d1dda5cec76083cf1e16184404784731a2521260178f17067a3bb4b9d8ec109a63944424888f1ba20f3c5ec488f805e3c5c08a885d8c22106a424c1251c5a03cc0178f1704a225ac789433d81e600bc78b818f87c20cf2092c02f2b563c5a079ced9005e3c5cb9d8ec109b2135c07983c907de0f846e88eed2f661f441c987bf1e26149c30689012c323942079c02f1e2e03cc78981190c1a106a079ced9005e3c5cb9d83931d8100be079802f1c5a04940c7459987c6496a0c7cf13005e38b42cc8d990732063a2ccc0f3005e225471640f3805e38b476c80f31e260e4c0c740f3805e38b4bd38ed9005e38b40798d99072a063e9a38ec081e73b640178e2d09b2135c02494c702324ae476097a500b63944785854513560e0c3de87b10442213a056c049233900be056818f1d8200bc1ca8ed8805f)))) (q (q (ReplayFast.packedGroup 6 0x371405f81651ac502fe6e2802f017e53cc1cc8dc882cb02244d58d9c817f02246ce802f0d96059405f84d509a65cd44af4165805e0734109852902ca37220e6c02f0c4e0732109c3630112367401781651b921a7c3cb416582ca073621e8dc082cb02240b28d9c801300bc36e8009005e02246ce94f31b9210f46e0862702cb536444740938dba00ba004c02f00121b740448d9d005e50bc22b8db929e6024a004c02f0a5e02246ce84d909aa135c6e081cd02ca1ec43de926d0fc61094ac0842709da13ac30a8dad00120e9410c95db070636f4beb86630d7a23fc6dc41cd805e0f241e58dbd0dba00bc297957a82cb00bc0448d9d12be02fe9be8da0811300bc6e280891b9253cc36586dd1b9a02d46da97f9268e43dc1e48da11b7a147c2d785f1058502d626a84d30896010428e83d72e6d02260448db9016a0e4c6da40b5805e532c1cb8d62811302246b1802f073236d4bfc936b268e0f241f58dbd1b423734bdb87d90ece22dc6d840899b8a00bc26b84d3299636d4225808901821ec43f197af077e3702044c02f299636d426c84d307960222049c3931b9102260e68dbc805f084c05f80b51b3a024c6e68089005e136426b844d06c236f41ef936b21ee513c1b98db91b92358c6d0805f2f8a0bac7bf40b5817e084c05a8dc101263734044802f10964e0205ac0890426024c05f8dcd005e135426981651b4202d46b1944f07920f7c6de86d32f6e37143ea867b0ff207142664165a68e022205ac213017e0224a748dc900aa024c6e6802f09aa134c05a83c907be36f4bdb86d30fb21f543b387f91e2a13346d681c50fad02fe1dd8088816b4e04044c213012600bc2fb8089016a0a746da8ebd089a379c1168e1102ca1d7405f8e8a82cb49b40b28ead075b0f44bdb429d816a112401740b5811217dc049802f016a148401b87f7053a08b426587e702ca3ba41e58367075a1eec3b380be875b00bc04987e71d450a7605a8089006e1fdc2fb8093005e1354269842b086a0e5493687e30fea5efc14e83c907c6193494b8ee9075a3be43dd87b72fa6141c3b387f91cd6393426481c52d0638a4127899e853b1fdc049802f09b213543f38f071df20a7422b8ee907965f4c1d28b271cd615fc2ff85d8886b02d404480370fee00bc29085f70e761d743d8839906ce0f2421a84cb011202d401b8093005e1f9c0b18f0e8feb024c01787e71da9132e049802f0fce38a221ac2eb133e0204be3814c8857024c01787e71bfd02d62fb8213012600bc26a84d31b6a3af436983611d5a02d43fa842a816b084c6da802f01263af41b08ead0da617dc26a84d3016a10ae26581c51a0902d601780931d7a0d8475682131b6a17dc3fd883b02ca00bc3de80931d7a0d84756808909b2134c6f380b51d5207361fd8d18816b136426b805f072e0e0c75c853d09d6214461a82eb0d0e50d470840898bee084c049802f011236d475e8d7d039a0d8405a8eac86c30f44be741cd811235f41098db50bee00bc226843f1d6a379c0e68eb0811300bc2248088839b54f40e6867a82cb074c1b040b587c639ea044c849012600bc44d80410fce36547838093005e01043f385f701123c3c0958e4d008a135405a8ed50c5e1f0c3de87e90f6257e494b8ef907920f2c774939904d2059444640b58bee005c26a84d32c1210ac03488e91a5d0226022802f00821f9c00b809307263c1c76a80690112060c0cc89251d4600b4174843502363be405a849d1155226e42485f7118e226c46a8043045a227246ac093005e1f9c1c98dff1b2a3c1caae8ed49137024c0178f0f1136010c3f348c78bee212446392ab113b024c0178e291c4237546b5889d2a7a552c3fa80691c0a1ef43178e14918f024c01780430fce37fc6ca80651e0d22ae1e58ee8913708b47124849805e17dc10980931b9a358c1eb844916de5ee43fb87f50082010c3de8da12f4a369431797c28bef212408b82130bed21261098849005e226c2248037005e1f9e29087e6913b0f5cbdc489b8426024c08b8dcc9093045c6da464d805e148432647f7805e148410980931b9a1f9e1eb864d96365ee21f4c3d71b2903ce05280a301e50f3e3df862e877f115c69543ad812600bc7838df71dc2010422783cd255e585a19ec83905d626b2109c02f075a146c1e7833d007a0f6c1b387b70ff2084a19ec3cf075a00bc32688490fce0f7c1df813d268e0cf21dfc64d10921f9c1ef83e9077e3b823f3c3cf075a134c1ee8cfc867b38646f78213067a20e21f4c64d079e0eb401783e90fce3b721f4c84907be4daca78944f2b4e3bd41f48d888fcf5efc3f387f70425212e1e48b6e9093193475683cf075a0f7426997ed2fca0ebc67e464d879e00bc1d683d509b25eac3be462f89b2135cb0c460390be540a2d9ca410a8b353c9c98bfa89df0f541ed8eac898f26fc9cc43e9872e3b221e7c02f075a146c26c86d3089210fc22683cf077e3ac46f99347163a38741f48edc879f1124369851b09b25f6475a9381268e0f7c71083e91dc10efe1d683dd005e1b4c28d80b309b20efc1e7934709de37ac6ea936b098d13be9a384d9163a364c27b94d91c2a0fa476243cf8126135c2698ea9093a115c1f98d06877f0f74369851b09b2135426983cf1bce04bc1df8e110a8a13343fa87bd24da13bc3be8eac89df04bc27789ab1af9) (q (ReplayFast.packedGroup 6 0xbc07c8627265603c404980ed275a5d44092815d00523d02092c1f109b2134c67b840708c61242076c4d319fa3444c28802f01f2189cbc684d31326136467b812f265603c4049813d03ba07a40f593c7036e049437b8ad1037203b440a8a30837300bc07c8627265604bc26c84d319ee264c07881b7024a024c0448363001253642328385070e352440788f1269a14a41df8c4a824b20640ab846881f303c404984d301f233f426995a11d8649da07cc09301e202241b1802f2b4212541f986252afd03c626a84d301e22bd469784d91a3e04f404481dd03d207ac1b28d090816205452040f189aa134c69784d91a3e135c6a1802f298a022431b86f10dde1b9c2368d5106ca342420497531a9d024e0d1813d005e136426a84d304ae03c468f812519a6024c07c8adb053a19dca98815d071a38fc0db983d24fe04bc49f40f981e200a420c809309aa134c26c8d1f0346095c0448363005e03e432f983d08e6263cb4b848f103103e6a0e86bb11fe08fc001409381f2134c07884d9024a334c26a8d1f034633dc1da83b704ae02241b18361012611fc014819b00061062049c02f09b2134c04940f989a603c426c812519a6135468f81a319ee0ed41db8257005e0d8407c80938d3e21a456d81b91d1e024c74f41b989b2134cc0140f98346095c07884d309b2135468f8cf7076e0ed40928cd306c2348c23f8029032e066c20c8a3503725bb4246848f14aa255c15880f8837317c426a84d309b2347c0d18cf7076a268412b8009011200f41b1802f0dea11643488e79296214a429b81b916be224c7a980b726420c4461d88ca86c3136426989a1011200bc1b08adb28ce1a442948ecd01263c0a1b0c4d909a6268409e829d0cee3b34b2e8395008e363214ec4d309b2348c017863703ba1b9ca9d41258346095c092863c81e3068c12b8125005e135426983fb01e20a74a62949f19bd0a7612b84d3075e18f466840f187f60ffc1fe81a304ae04f40448363005e134c14e94c5091a123c07883b9075e264c1d2842b06c219dc37e965d008e0472215c4d31326095c017946711c61a44294811c86c3134c687802f0c6e07743738360874b04f4017863703ba1b9c269840d14aa343c1b0d53b15a10a761fd81a304ae04f4004802f0c6e077437384d3053a0ebc1b084710dea19dc73c8d0f2a762b440148a0718790d860d184d3027a095c0ee81e903d605d45688815004e28c214ec3fb0346095c09e808909aa07740f481eb09a634242058409076229046a7829d08e205d440a8af4853b13542698d2f138200bc33b86911aa214a42b297fe84af135426b84d3162a341c1d78d42834702241ec8008824b0494017808906c6576c314876d0432061c0088013008e068c33c81b90cc61af4479859507fa1734ba4871f07865cf41f08aec837300bc29785291e1e0e646ca41a38c52509ca1f837d0a5e3f645764187abb60d043eb4125805e4df401795db0eda135426b84d3024a52c40c383fb293e350a0c3c4d909aa134c68f4125805e02241b1800907b60494aed83230c5204b410c803d298a06e41d783b70e3a061c0e2895d083e0d146b9891d0732399a0c3c02f0eda18a4995817f09b2134c0ae81a329b2616c449830117c5049601795db0eda0494314812d0eda4cac341841307fa24fa092c4d909aa52c45938cf507f6527a072c6271ac9024e1c980898012024c0728187079200bc1ef83eb04ae532c0178e4b024a37bc6ff8089268e3752092c29d11220e941b09347024a38621d2c1251dd10d8626a84d304221d940e487fb09910a760178535268e492400a802f08820a741d28627264e0efc22b8361072e5fd40448d84877f3b840448f06874b3b740448ef886c33b540448ec4853b00bc6b58e211c3a0e5c313932708ae385212bcee51e1e02249a38e24830f00bcbfc809281cb00bc049853501ca0f7c1b540e58126531c01785351c96002426a84d3268e488407286131202095c6f78d851c3238f41ee81c9049e0a34997875d0eca1ef43f1872b0ff618bc21594e3099a3b1476e8e5d0d96152c0c394f484af00bc26c84d509a60f543be80890faa37543fc81c9099a1b2ca798e2081cb184c01780e50427491472d40e5805e0b0c7834093801200bc0728eb90a52184c4808e3704ae3ab42e787d10f7e18bc754854b2e4e15cc708869904263af404989413015095e309802f04ae3cec75e42578c2600bc29485770c2600bc29489011c6e152c754862f0f8e1d9c0178e8b288a3844146824d2cc503962168ebd001200bc0728763053a4cbc12d8e8a81cb1fa41b08ead085a3af475a8009005e095c6be8119074a3aa4a228e111d1614fc28983dd09b2135c01d828d04b635a4072875d0eca38dc3de872b2a960e0c7238de6874b10b41df4257805e13641cb8ea907f6507424e8e371d62095c2158de71d160ef43b683a517810d8621683a106c110b675a802f0a5e18440498c172cee1034a99442b88825eba1dfc02f06c208fc1df86d911fd0d8600483611d790efe017983d047d0e961788e7286c300bc109829da88a3842109cead09de02220e6d445005d022626c877d24da20743ec87670e5a1bc40ee81eb0dce147c146932f13224e4c96e4009805e02246ce80091c9636d205fc54b2a1200ba004cdc5001237341eb80be82cb1884093842c817f) (ReplayFast.packedGroup 6 0x68c75c8e111d1609740608eb108ae05f428384371c6e51d473982f1178903060d18eb9000a0734708825d0a323a2c0608de701ce04b473982d902ca545498240e78346379c1bc800881830b940c281210882536a05ac02f0c4e115c0be849d0866007409b93ad1f360e3a04fc3991e0501961cc8005800a0004004802f09aa019474d8d791d1e045403480f10cda54fc74980b51bca0fbc044844b1d463a5c6fe97ae80cb001407c8517039a000401780651b1a36046b58301013e1d943dc80c112be3a842258d890302359a060c0011b0200241e483e90796442c6c2409f80121e4c4d782d91ace1c446ba4065800a03e428b81cd00120194710811504b6027c3ec8767135e3f0c6fb409f8012000476680f11dc25f4c1e6809e80cb000400480e7018201946f540c181f20734000800501ce385400481150cda22dc3b287b90896002400280f901820f2496440f98002002476885db1b2100160e68001001200bc02f80f929963aa47088069000a54fc3ec8de71d161d9c45b8eb881f30024017836f1af903ce33680b5822a005c0508045016903c6052859881cf176c00440d986de3aa2002c009022a005c050804501e6001405ac2712d761b8c20940a180d25ac204fcf0701b2398a02fc1a31d69000602f81a31d6a002400083e3013e017c05087c10fa63c1c1e68ee08143017c1ca862f01cd027e1f780088003017c0008ef1016a0464017809f0116551204fc119001203c404f80a110324bf2078d2c90011034e01a824f244d02d602f81a31d6a017c1ca8d8c80bf017c07880f9072a02d4069815b1b0a0f340a087d1079e35ba069c6c3001102d607c802f01e253cc36580ed09aa134c1e480b502b63b8c0698e4d1bfe18bc22584230f8502d607c8395005e03c4a7986cb00be0504092862f0f821f4c1e68d8501a602d46f741259ade034c05a8dd881f3017c0d18ead01e203b475e802f0a520f44bdb87d10f7e184c31787fc81e3002407c8e61034603c207cc00903ba045402f81a301f23ae47568513037218bc71b8e8b2f4a049470841b98f821f4c1d6412584b6002408a866d002e0114033954b2d6200b46f38183023622dc172928b0eba071493680052acd03e600481dd00be0e4c75f8ee52f6e1f443df862f0249017e02f80f9037207760ee8393072a36420eec1a3112d06e6ac3802e82b7068c0ad8ebd1afa03b41cb8eb882b70e4c1ca8d9101da3652078c0f11d7903e6440800880bf068c0008009005e3ac41c983951dea36240768ee3008a045477c8e410c5e1f043e983cd15663b72002c00907920fbc1f18ebd2f6e3ab2000c00902b60014000805f1bcd000607c80051d6a0024bd787ed0fca1d043df862f1c6e05040008eb9022a20da000c62f1c6e136426b81411d7206e41cb853f030635f41c197a500023a2c1728e10837318bc71b80091d720e5c42b8d7c81f3001402f844101f1017e0028eb5083a0dd400481dd02ca1f943df862f1c6e017c0dc8d7c80bf00bc26c84d700be0e5c1c18eb90a7a483a0eec02f09aa135c2698e730eda576ca4f94b11a85068e004815b86de00ba07cc009005e0dbc6f34005887a0012069c02f0d3e42e2002c0050f621ef43f183950c5e5ebc0d14005805e135426b80f92f5e05942138425000a046c273861506ce0e4c1ca83c901a6056cc2d8d9082b7056c6fd80ed2aee37fa0adc009008a066c0e9815a81a700246fb8d8d1cfe045402685fb01a613743ee40f98fca1efc1ca862f01f2068e07383930c5e00bc0d181dd0d3e3b8c85c8dd883bb00246fd8e4903730454aa541a38c5e0e546b78141072636420a0cee3005d03e63f287bf0c5e0e54017839301ce03e46c88ee31add03e602083930fca1efc317800901f204960958e4881f318bc004812b01da55dc72640ed805e1a7c004860d26b60fbc36e85c281cf00246c6812b1c89024e87294f28113115caaa840305250026049800909aa134c04483651a12136468f840b148207740f586f10dce10242a2409389aa134c697800981da022400484d30126039c09280f907b22d5a092c0090576022426983d9146103e6049800901da0aec07384d3016e0492073c093057603b400484d909a610245af8a35016e311a049c08906c600bc0dc80e70126332c1d7840b07e6005c2978c1713a2518c24a81f11a82189c42d840701f205042318e3082831bac0f184d709a633bc51f8d470c8e4bec64240f98a5e16ec47f821e8127039c0dc80ed001213642698b5f016e28d40148adb03460f841db80f905165f9404981411bba37dc4c58f468347136426980ed16be039c0448363005e0fcc36e81e881cf136426981a319ee06e40d184d3001203b40738a06837306e426981a3187906e60dc84d909a6102c62341e99a4a130cbf241b981120d8c01784d709a606e420c83af07e614bc62a8c17092a189c36e865b0b8a19dc4a041b981da002426981258fe630f207cc093001207246ff40ed805e03b407c8409024a06e4a458e5a837300bc09280f90dba168407684090c6e1bc437584d50dce134c6a78d530daa21544138b4f18ad049607680f90816102404483630de213540ee81eb0dce134c1f983af0b6503e604984d509a6068cb2d8d0881e30e4c78740ed89a6136426a8d1f036e0754049c1a301da00bc07c809301120d8c07283f281db))) (q (ReplayFast.packedGroup 6 0x6b207fc0e1046e52ac3ce879b0e6e1dcc3c580ff04c20a1c14c41fd85622d5c17f8b59060229440fe9629100e1cd44028747161601eca1d81e5176a2ce2180c02908360bfe585830116ae0aec4f9820705fe138479186e516b60adc0648b3101c248e4397834325ca32dc5a542ff86020aec4f988070e6a0bfc0834301857601fc4f942ff81c20adc59842b1804e27ca133d74523b508c689b8251231d085e21b96150e7907be2e085bb0f19021e2f385eb052e0c144868d9b0a5e177202cc2670c22021c15e82a5054239842c989c513b23b1c6bd81fb03de172448c83e1042e1afc1a085ff1e8e118421d84c71e960164473894f161a2fcc2588bea80b301640dd815c842f18442c989c504ce07bc76389d91cc235040098349126e07520f7c5931d8e27640fd80870686350400981ef057a0a9499086db09362d8c230843b068e35ec150826b0b4224dc4a782170a4e17047a581a717d62f3c2858b8a842f0d1c04382bd0542164c10b88c91f7a3d2c11842678c22021c2c988cd010a17141a192a11a8105de4e688f2828708e40d081f52896218499884ff1afe15542798835056e01d411a814327721a9c1be897d168a22fc6498177192232d45d9831504cd08e60338d6083d70d0427841dd87b600f428e87650ec21cac3dc92c5111620c4261981681ab200440387a10e6a51cc19540a18052005c0ba92db2632068403492a10f5d01b61a6955a805f184c0ee802f01420aec43f806d0fc2104c74280d500a204720eec0a105763d02017c3bb0576028434a887f000624c415d80a10d2a000c309887f03ba00bc0f541dd8576028443f86a900ca1a5400140a183ba0fb405041dd85763f4a050c0030256184c30582bb002e02140ee80cf0196074c1f880a083bb077401782bb2ba607ae15b983d25a9077615d80170d461aa44e680651b3e19e43808011003607741f840f38d46273433c903c8143032c0678409077611dc5aa82bb002e08e471782bb00d60a9c5be40718e1612a2036c61300da01c470986a680e301b470980a1057603cc1dd80031f7e155c283845f03d638bc06b406d81420aec038806d1c5e5432050c4091eaa0fb415d80032afa0284aaa847305610b2e305858685631a9cc1f8002853b532c35442938bc20c92138c063080d095e28f899f0da638ca127c76309da4aca01ac0352dc508a601f899f0eca1cfc3ae87e305d64bc4afc84b12525087e67f885e83d711c4201843083d30ffc71c41e385ca12820eec197124a005c70d881f00d620820dcc3db2975061e5058c23181a06161038f012ab5056e2909718828300449c240e781ce24ac0118137026904e6051947c82233c4415e40eda58e0762075c6d901d6056c47981110c52196410c85cd2d0260da075c15b022218a4afd86dd027203ac3b782ff05fa509c29485350a6e03b40428347030a612c1ad84370216316c884909b05ca072459e8e27019103b6878808481d704e431480eb0cc2061c08886d90a520d0c31482d5003a022c07640eb8c521b6407583430df60b5400e813102ca0c22075c62901d60d0c9414139822218a494781392c6504460a0815b0c5257ec08881fb05fe1dbc0bf802905762314c21847c82831b740a081b8839b0bf415841bb94aa26fc02c41b98c5258cc0988023002a0d0cc2b81bb0dba061c0c2834702b657ec09a83c1026e406c11986dd0db223740dc8eea8377056c31495fb068658ccaed801504d25da20dccad50cf202d444141418282056e1a194e48283050432c8187030a0fcc31495fb02b64f041fd96b70de5056e0a084f5030e06141f986292bf6056c16581b90ede140c17f927f078e02a40fd415b8c520b54c2b815a8373182c20c4141830e06141f986d90c5208640dc8141284e23cc2e684188373061c0c283f30c521b6410c82d30f8a008c817850e834744048ea9011117247120c3c62906860b5400a9406830b0d0c3148347203a0b520bec5291d5d05963bc92d482b7008c1e3898109ea06ea0a0c85b0762375a09bc2a304fd049691f9782822b10041c440f98576005c2e640ed914a0472073c2a52d1103660ca819701090006000834e812b000404a40c1800249c205fc001102102d61588684813f255c1244065939a30fa02fc47d1e4d00be36c86110cb20aec00b86570b9a10342c388f30cea232402f80650b3e028c4e595d328fa00ba032c2bb1a09017e15d80170b9a161c33a88f30c22017c75983e3057639ec042405f8cea0aec02f80cf19fe2c94042405f8576272c051887f259200beaf980028013097479c400583a2136a000c001017e0012000c02f0002002402f92a91c29017e00080051d9a00bc34f852900be1a5c764405f80023b3400280ed1daa002492a8ea907ae00bc34f85291d421ec43f18165284e39da002c001001200bc00280d9000200140328ed0800b027c02f800500ea073426c80b501823a7c77a8301087a039c77283fb17c1039e00480051d3e08a46fd804d005e235c0c38e828183019402f40b580be00140e680b4813f017c00281cd013e02d61cc8e24813f07340028075013e25c4283889e813f017c002809f07323a7a04fc05f000a00bc05a817d013d02d602f8005025e04e406087930ec60e643cf8f031bf63a0c28380b5030a0c8472440c185ca0b646f0405f800a073401784d700be) (q (ReplayFast.packedGroup 6 0x174892800f0c420bc416d92f481d30934074904920a64dd417882dd0d0e0b1a074c521049a0104174850121de4dd43438ac481a76044ab6400b8016034c11193471fb9034e1dd80d30012086c005811923fe531c29c900f088208a4a65800481a70024005811923fe531cb9d94cb000a034c0748763102e088c22686d3033e400cb5b8437289e58542ae40e985d600fc3948fd311b5034eb9d83bb2029002e08c91ff298e5cec00480b30072002ca65800501a6086c29182eb289e0dc41e483df09ea13dc07491d922921e0c4e791d5238e089c0e48f850eba2c6426791c1248e3bac08d8f771d8e4db421c82971c86345a074c00905d60a3441c876501d211344d340e983920022069d73b01a64d1c88240d3a68e532c00280b3298e0024881897b089a1b4c1b884f70016532c0598119298e5cec0698b6b268a1a8c5b4856b1619034eb2d80e88017012c78c94cb001500de28f828d163100ceb508230801700cc08c91ff298e0014a2783df268e0024005844d006d002e0048121088e002c17581c90851002e88190c921fa083400540378166268c87f828d067900ce025800929960014932973b239e0f7c8e381f305d63a548824005800a3e540258009268e441c08c8033024627240694033a68e441c01f973b23ba1b3c02594c7023247fc8a5826703261d743b292470e5600cc8e4936b1566470c80b907d1eee072414b94e30b3a45c2019d73b23ba4d1c3679107298e04648ff826703261d8496283d102b24b741f6917c800b00149a39106800b086c0048033000a476c92a852b202e048c0e490f723920f4ca7d872d104a53c41f591dd0d9e22e496e82150add00168eb80090a32097401b936b239205641f6924d09e657f4002958282b3405c09181c907a62c62091d0170436621c146805923b9034e8b8821b310e0a2475d91dc806f0e5c8e14009806e42140048273006e421400486132e4e152c843839526ee3ce201bd34700130d3400480d3210e0c940ac80371e72048cb0483f327f500de0ac8009006e412a0acc009210a423c0ac83991e7105660699087069a3f1c004908507b20b0c158815921190ac60918119064a0d34004912682b3412c158941d02b252ea192c0d3210e0d347e38009210a0f64161904b0c22184c848908f07323ce48468325117252ec84482b1a83a0ac2192c61312f20562069c34d1f8e002484283d90586412c0698f39024642441c9908f211a4dd434f8f67064a1b42069c395210900261a68fc720963bdc8488009117242241ef8ef72122412c1a68fc7001222e4844936b210e53c484780d3072e3ce2004c0090c260d82004d08f01a600221b0c52b1202531c2d142c3a0960a341619090869f4b5c35a9250869b39841a68117211a0eec8428093211e0d3c1b08f38869f423c02297610726421a1a6c3bb210a0d3c825804321220f5c02e8f670da6056c3dd87b70f6a1d9c40b92c5033e076483a906b065a0d34a6f87930c9e0a84343937502b10d3e1dd9085255609ce847839907263ce444a9086842b17c448041238246046442e4123842a56ac0918527298e42141e4904b00b20de48354215870608541a783c904e50d3ead5904b03da41ac7308fc7050e199c1c1908f00ce5cec308834f23f2163c2c8824911e648c48f342158cce18441c181ed20d6019cad5904b070e0d9460b852f211e08d410a828715c236dc6eb859121120e241e991e687131344a994387982e019c61f4383906a183c9ea92f70af20aa4479434f8c22171c1a7939886f3010c292810507de18440ed90891f8e0a5c04c8589050e09dc8f0931d0ef612ac3dc8afc824756ac0ac973b024509ce0f6906b04e60d967308fc684e756ac244805d2096423c28c82730f62056c1b24273ab56412c033821524d25cec84282730b8216ec36d8db305520592139c287012e08843688e07006207141a48323066209cc14b816486cb5cec842434f8a4e423c299904b0a62421429784f30726423484380590c223984a8094ff20d63f1c7b3846d050e3142091c3c907de0f847e390892b56412c09182c3850e016483541239f8e02648428525117a52ec58c875d0ebe10f47b384ab24da1c4c846908b0a5e1b74a7e83ab29e653d483584e9211e1a1c92b81228563478c03483fb047e0e2c2ac843d2115034e848944f07be422408c91ff01a622e49a3904a81a74d1c0ac40378c2642141ca90870a9600dcb789090806f0b0c842908d072a421c1588525043600dc1eb88310f761d9c1b280d3069e417cbf1906a86cb0a241b2906a8563152cb7e8457022a0ac21b2c613210a0e5484690870a9657f437f86b1126a60749b68ec703f50b0e3098075058602121b0c39921090d6e14b81da869f3d9c02e904b210a257c3da92c50da607621a6c32100610c96842805d2096148c018828d07b60c94835832d12ce4c84b7e9089109e02642c187b51c0e4b140e285b50d96162a192d08507b6412c146805d0a4600c42c28097064a16d440e882324d21ee413c884f06464a94b7e43258d9619240fc92ad038a0c8c1a44321865a17640518505026e4a0a184c76f1f350c169f394e900050c0687196990f1109161228ded309a40f217fc2ff03c630a217fcf511cca3cca17cc55700e6237a158d4d708ae007470542999e461c1c17c4261896a2b3a0d6c1a904da) (ReplayFast.packedGroup 6 0x149c082916724da149410583530c220eac1d4875b09020fd429e97e70a4a0f9432582e10d96457c90595ad00e719940a7961500e64c8a03bc23f0772436404b83b5077e0f8487e85890c2206bca878ddf07b2056c87f80e5310e08f43d8926d07520fd43db8817089214841078353078213fc30a920b0c561b2c3ad864b0d0e01dc9ad90c90a8225120adc3d9007a10f44a9926d0f620d9c0ad85170426621a1e0c3d9025e0394c438439047a1204b7b43bf877208fc1da8611035e543c6ef83d921b2025c2e488710dba621c11e87b124da0efc1e090fd29fa120499c872287830ed429383b92a1e564465043bf8c2204142e390fd0afe0ea41fa8410835f06bc77b83b4835f00241dc83b5047e377c1df8525050e07241ec844b15fa1eec3a083c1310e06bcbe083e71ed90f06004828703921844297836122be047c16f83c6877f0ed430883bf07810f1e1ec90bb0a2e084e109894487830ee46ef823f07b243644bd848900120ed4c43815b0e2e1ec4873926d0c220f041f090fd29fa1204b5b8722878317241a381fc877f396c2828d6487734f241da423f876a3bdc80483b90c220efc08283e1257613cc80983991e4208fc43643bfa02e40243088ff5201a425c1df8009078256947ee43c18b120274224895f0f621edc93688170756254c240900f025e5adc21c900324161b2c0cf43bf9fea40342c4809d212e405c8048611252e1ec493683a907ea12148049017212e4a5c3dd8767077e3f744cf8f3520521b021dfc163146d0ee61dc94451fb90ee62978105201a184477b8c1720121b74b3b802b081a1584a7a900311ae403a1dac3b9077e0ed480443bf87723bac1df83c11e42225443643c187320efe1b183b91dd6404c30993770a5a5d5c5a943b987720ed47b743b9877e3bac0b183b905163eaa1dfc36307723bac2a486130a5a5d5c72943b9a5c63baa1dbd1c1072647621dad3471dd50ece15b834118f10e9601383a50e0e064425a8a12874b0c641d283ad875a27e415d81da875b0ad44fc43a586321c1c03e94ad097a200440380c90f421cd41fc81e103ca33ec16d8341295e2e120c8c19129590e2e5d58bcd0c922f0a179c2f32b190e2648d8f30870f4e14354427180d209c21c1c05300520694c4788f480a7012402981a486f3106420d83b3080d02860ba80a108dd0d8631480eb0cc506e614681b8861701645d641dd82e654620d1d44b10164a6a05cc0b90176032208bc47f0055042e0fe92bd019103c6b2f815d001100ae1b08f8f0056019c272802b06c23e3c0788119057a050c79340f18c22042c1b08f8f00564ee403380f10c26474c5918117008a3b9c1bc819508123d54b5541958ad6310208bc02b06c246747c740f1a20203c41b08f8f025600aa078d1d50be200ac8088379230616142c1916b12b24712015c3611f1e042c1c1910102320e1c8ea83890e8a00ac08b91b3032a22f42f88761258a16c48e296ab07f601a40788d4b20224e3491a81dd091a57848b541178706440408583611f1e04641c48745070e068ca75402b8706440408583611f1e04641c48745070e00ac77392c907da045c8d9419586c23e3c1c18119057a0a5c8a2810b0712474c2a091010e8a0e1c8ea851f1e4e022c950830b008e065495c80ef00b6207c8088ee724790c2e1b08f8f07060464793910102160e243a291d3070e002c405988f164a2064773837914e60c2cb818d8a8713005c309939926ea1824922808b25420af44648f4714950e1e1c180590c22230c15e402b9dce028c015438386c23e3c08593b886f30d847c7810b079253acb38436b811607da1b2d2911ac1045e8ea8117220200ac70780091d0e0c844bb436180ea02120d1c3df07da068a1a6c44b16ed0d169cc8084867b1064322841a864b3c147a841df839e07ea0ebc04310a5071e020803f2ba905460a889ff14d504060eb81df03c201f408081c703150b1e6068c23141660d461242c38e9a3c7c82c828720e10ac6bcd979c84e70bac0f1800484cf549c4cf42578b0e0cc4495422988a6089eb9f8c05097e2fb2108d3f3279653c49c0822704225fe4ad39217242608a4a278fb084530dcc891825d06e6448c81a90b5089a0724175899f0eca1cfc395814d26d648141e9807d1159089e22b8b2c8423513cbfc837327e6569ca78886707ea0dac279926500220e3c22b8257002613d428893810b4208447f1936b223a0f54493872103fa1b4c92c8d031eb20d141424211aff20dcc9f995a729e2219c1fa836b09e64994008838f08ae095c9c0922126d6089c114828d04ce480c7d490ab130e084422689b08453089c8198bff0451099e146877d07aa1f643b3911f107242ca12bd125242a40dc7d9821126d61d746ed920684530dcc7f190371f9e3ca49b586d305d60974be2902b0ec6160c40b82570aca193a113c3d107ba4dac8154223851230ea10ac2e72255083645a88d11899064e6f681b7237d0566103873882470384083939b28350486239932681d34e649bb872501d204849ba8687024644e4830879122a5048e9ba868703c64e640c180430a4a048c007905d158a44ea091d3990c26078c0c1812300ba047c76592890c761edc1e4895e8247184c9ba86870c320f941e493fa8243411486590d50a02431a074c183049a03a4874917305e23242074c24d01d2))))) (q (q (q (ReplayFast.packedGroup 6 0x313a05cc10b017202f2018c03107720b9c1e34219a22a08642e5442594be313c52f8c530b4e30da1e8c8c90d4d0e2e161844b1fed0c16a5f82fd07b10bce5578b86853729c40b24227a68e4b8c14d8002836306c41a38226839f0784a5741b18362073c2608bec839f2c3c0d8c3c91fe506ae2048b8882af20fc49a415581463d1a0a7c8930b023d4a077c3d12eed036606e81e1259e0aca03cc0e90af500961a080d902aa055c01481cf03f603bc03c82bd004a23d47258002804b009421380d902aa055c0e781fb01de24cc0d8938303a60d1c01482bd1dd601e40f5946b0042053c5a281ab062a042464b84b5192106ae7d6890f1779053e01486a311ea0c12010c2150356007c16e8020804b0d1c213938301b205540ab81cf03f603bc49981d303623bac03c81eb28d6009432f814f042a0bcc00f815b061a336cb258ce2829f1bec37a8155068e39f4212814f2c050bce188831b042a0e2c00f40258df61bd421380d902aa055c0e781fb01de24cc0d8938303a60d1c01482bd1dd601e40f5946b0d0e158c48f8e791cfa10a47ac82f30356007c16e843f0c2e435c01290f488530854179c69b1fc906c60aa80d902ae073c0fd80ef068e01e40f581d31266109c9c181c5085610a432f82f31a3a45c48ee914b202e441c83e8c15096a06c2214c15501b2055c0e781fb01de01e40f58029002e11a49c18429057910ae0aa80d902ae073c0fd80ef00f207ac014801708d24e0c15e8f430853158c47a899b000653a47a541eba8de4f5a03cc1cf00f207ac870442782aa055c06c81cf03f603bc0148ece884b05540ab8e7d1f4206dca31887686ab0fec1f942ad854e255c46f41e9840e190201bc3d5006d043e08781e884d309a49cc428f8dea2caa0c7c2a1055904de2ca8354826704cc14740a78cfe063a021c0a7026d00d602180348847181cba1441d8a6a1a5a19cc1f10671039615d80e4882316ec27c440b85162c5a1f7c21516e10fa6349878287cf113c2f7431f84a20c7a1f2c59510810f660b98680879f3bec6c5432782260c9a1e6c1f513690f2e0898fd2876b0ed49cc42fd930a0bf412b43c785ba0ba4824425580120f1c12d825520890f1e82b824d20c90ed630883b487830bac8ed43bf9cea180474e869d16c50ee602e800f05b600c21dac029057a0664ad5841b08320f8402c85bd01ee20a459041b38c2206ca15ac2b5213a10f485942b5889647aa147c4651b7e5de2107d4ff1f7e000a0d5c1ab042a083c7f54209a68e4dbc15b938325c60822136c467048907f62c08c5a817b306c50f40b9821602e405e8a0a82b7300c0ad81fd1625098605b93b5273650e20adc34702b6302a0fec4b717e1056e5f884b5180505160a28ad704c22b420a8c82f04c90516541834703fa051405b802713c505161a3834315562a0c535815115a6056c15a80d7028a51140b192e327062134210801505522754495894b24f656e20a2c1fd155629ac10e814502ba3f020adc1db02a30aec4f18aab02a20d0c1a38ac103fa2a0c05b82b7153229ac070826d043a056c3bf828e82a32b5c55582bb056e0ed404781510772192456743b994d62aac54183a70006087414d8f5e876b0ed454197f915560aec5359445011e054410e80031ea225e456a869f1ea50ed615d8f2687574c2459743a7874e513c042938107535b5423f43a7a9e2513c1d397f906e64e041089265002200544e6890d11e60ea40328f4b175d0ea64c29636874f53c4bfc86a8847f044c06b421f85d20b9c82c4219a22e45e45df42138c760572107c2dd1fb506be36c81ad8cb212ba0b0c6f51ba642b418340e98c26046420c80e902fa1b643d240e98242184c08c8419083603a4922808f002e202c26f98791cd21a942798527307e101c1d7857d0032079a090c1190116011c95c8fb702c103a630983a30232023c04594c703361a7c0cc81210832083c2f6982b2e524f5416981af27aa531c08c855b0f4606b401880e914022fb4c1a8bee841f24d410786c70d7a0d040f3420f926a046404784732ff6184c20c808b074618ec34f924525420b549b08835041e1b24b7a80f7175a233c38d41ad835a1e8a107c1192ff60cf415e41afadfa3a34074821502d906b65108cb3306a32d20cfc46b0b0d063e7e48fdf007241320add2e50f4206b20a7c5031cf1045616f83611ef504167c383d707b23e4c7308f2081cb178c2f0963a80ef0044089821e80e70ee41da8611047e06bca878ddf00ee0a1c0399887182e14bc72d80e5020a15fc284858d0f5248d48b49167310a4abc79f407387720ed40d7950f1bbe08fc03b8287047a1ec49368073128a04542bf85050b22459c79f916902b600aa08ac02b047a1edc40b87b10fc611241438611029e063c27f84f70a1a482c35b81050d96459c0cf915f025a18cc3a991690726120c8b2842508a204520c7d26d07b20a1c0ad9169072645940c791670132120c46b83a722be0fd41de866482b753641c99164829f185430b916929b245944d583971ed901ce308852700e63a7473a86db0c1224d2039c527020a459c04c823d0f6e205c3d8926d08920f64308807322d23cfc46b857f22be602c74c82190db6244a039c527020a459c936815b0afe14141d583a9029e12041fa86192b6a01cc8af415b8a4e602c36586db033e22ccb34915e829f) (q (ReplayFast.packedGroup 6 0x482c9e482c12de2252a160ca2d144228ac16882c121cd0c4e2d483132f3e01d40b193471f4d0e0e1d081bc86ef016403943138b523e4c971979e85db0bb45f682ed039e0d1c96580870522080c5f98b8b08a62ecc2d4819108ae0ba4b0286e905310bb60e7808705220d1c96582ed00f615a41bb819112da0c4c939837506823c9c6488ae908ed0dde6598c4d24e61f3c10e877485db32e469d927303210af69d282f6835f49cc5864087839e092c0438341068e4b2c0d78a13189a081c15e8c331856307c1608b8b1ec215a403f883d188a03dc933918f077e3dea0d7c087068e00941a08017039e06bc6768ce9145a16a410384a30972339cb2d808f036e02cc7a7837f113207ec2318ce4835f021c1a38025039e092c0d78cd719ba28ac10384a30b523354b2d80b3285a2f0a0d7c087068e009400b81af17e62fb4251822917d6596c06780cb07960fc20d7c087068e00940e781af1972288465985a9040e50b473e80b32cb506be01283410496087418682c10ca610549f3817124ce439c20c8163288a27543518e130221021e0e78087049627d40648b4916ca1c341038b0d035e0d0c59e8b4d043a0c34a5982c10f2a1e6417694650c6e25445b041af96ca03245b585a9222a079c1a481438bfe332c1d081bd16b9021e15e8087038a10b46298a3d1a76079c05b8201049633745f981af010a050c7e980e90a7251141c141af9a76073c239833d1a5a0dd422a4087838a0d0c0d78087083217b486f80d10bda11cc12583bf126a11841bb933d175a4a449b3824888c33dcc7d28110833f39a43529879033e4d120d7c085002e3f4c07486a107063594a6581af083610641d883f2885b10b425e8bec885b073c25e8a39189a07fc2d480b728590fe66c594b0839f0fe40e78cb5085610b4701815d24e600221fcc3f91a7d10b60e7846116cd0fe60e78b67097a34da0e7cd37039e10b457341cf996a0d1c69f8707004e28ecaf7807d0bbe2004403845705b61e8439a834107f2073c675442d885a34dc1a38d3f004a596c2518d30885b34dc21683471a7e1c1c0138a3b040e26cc05981d11e9e07ec06e93eb30dd118e07b82f688c334dc65a8027147602f405b834319d606a42308d3d0496336416080bd085601fc10e830d0ea2194c09e93e724ce3dea230c027147601b403f842a88af081caf788b119f510b61a3808f1a7e12e469b4415804a067218ec6e10dd217f211bc91b0cc5077e20181de842700943eb41ef9206009461741ad80d222920d3cab10626325207fcdab063a27da043c0872de2180433a8b62810f0af404385930b7625042c886770c8e1052043c017057a0d1c07f86a312962a1c23585310a660d0c0f784150d4619cc16880d70d520ed4bcc89cd057a021c07b8f11080e01641098789085a27b444440ff8dae06b207dc15d136e0022047cbd501f60aec15b83a7145e0bdc67e807f01c22304397873525ca201c07f8145011e57bc00186e5110903fe5ea80fb057628bc03f8cfd056e0bdc4608735100e1cbc972820701c21904680824b199e08dca5686e50a8503ee31d8bd501f649cc64f40fb81f60514014841b17aa03ec0a28029145e01fc61b82b705ee33f407082070c8234042b1824b01fd03ee07d8027145d03ee5ea808101f6069c67e85df068e340a0d3c183011e2f5404080d7034e3c8207fccf901fe333a229c453010201fc4f24453940201f4537409f854e25cc04f4451968a234c5c04195832a2e1a0c3cb451602061a223c1ed1fc91106a7f93111bf105363a0814c887f3d042c3443b89c6477209cc113027110e621c86711f0510e61ca839923350b3e31982ce829b112c0a644358a6e505a0acc0e30baa05620fbc02503ed10ce7a3885888630f8c203442da6b2083e013820e82f310ac308842b121205e4017842a82f305e415b8227068e3e0415d8613011e3c9c6cf8477307a2b9419f853511ee182c3128ad882f30d0415b8178874b2e445308b81074a2e5a072c0e5128510ae2158b11068e30245f784b5180110ae5f784b7180110a6012857c884f19cc31a4275a4d209d2167c4572f76535a072c2cf01ca499a038cca3143e31a4070807086ef166c1bb43bf879603a21c1c24b057a1aa44e686a30e0260fc20c8f1101ee2eb419984c686d703a480c41538482054a177c02500520daa15cc3d9297d0a1e02395031f6e0ae2120c01f051a3e7a0f9d3830705054e0a9913103e6487c02492b900d2480412083932c8109060a993b9226107ce0a993772261054e0f984e5243a47dc9cc8183033601748ee81e3050e054c90b8241243e0e4c900950108ae13fcaaa84031afd09061208078850f4774120825b00f2487a120c7e103e74e640f983bf00ce4574034920103060eec12041f3877e019c8ae806924024e640c191dd049a078c0f98241a3ba078c126805d043605bc8fb89af02a61d7490b924704820bbc178873d001d07cea2783df077e017482181c9289e0f2400e801b241a02640f989a5242e0a1c1b8918709ea13dca3c8ec724d50efe4d5921c80f3184c03c420fa19e0af20f7c0170db623fc10793cb03de28142df83be841f005c36d88ff084e11ac33b820f0835109e00b86db11fe1a8c4a0880c878f077c15c43b98b72096c12c8f2c82171b1481f40bd98ba313c05e84b7019102f61a38c65096a) (ReplayFast.packedGroup 6 0x1c61e2815a809306d42ba819b030a02ec1e5861300e6184415d81df137e23d41518043009219a42ce832d068210240188191168a02e403841b58576012c0da829d91ea077e15b8e3a836b4d1c309818501760f2c05680730c2218740ef8152830b02ec1e580ad0c2615d430882bb0522092c176890d10d21a8c35489cd081219cc0cc819b030a012c9a3837107be1b7c6f184f52c5e0a74187866b1a6a07540da9128861f253415a936d1a520a1214ec61d1d8e09a20c2c18525c60a720c2c5750176184c354819b03321a8c339829108120bb412580ad00e60aec15a82a3137e22ec76384f5277200c40c2816c856b253471c8bd68177530405d94cb053a0aec950947929820a8404582b501765a84309829108120bb42ba8869015a01cc0c2897f0b02316c3d3840c830b124c1c9900681770aec9508575056e02ec06d8283068655d205dd4c1054201cc15b83cb015a184c30882bb00ea18741c0815b13fa0b2403680690b6e061405d840917390a761e5861305220bb414e43039fa20a3485f42f783320ce4196804303f50b26a658fee854302b42ba93530382184405685750796026c7f241c1865a039a056c0670fc20aec8ff82bb015a019c15092a12a3502b63098611015a3c347fb81c10e2a13120e0c611015a184c3058ff71e1a15d415383931fca25d40cc8029105248da039c3cb00e64b8c30982c90c2218140e08f3d2e9e32841c9828d238107060e0800b1c960daa0e0c1c10aea0aec9508409056e036c71c8e3b050620644b986f885930b2430882bb0fde3baa176c575307e102435384732aa90b26a41857500560664358802883830bb400482c90826178415f85750576005c308808b005606640e0806301ee11a41ae80491dd64db4021859d09ea14141a1961d0cba355404741c1880e07ec03981c106f50bb62ba819b00550b2620985750c220b2400980491dd6100ca3c81ad02ea0adc5eb42c985765d82160c029311d0a76308829d1e190afe3098290832306446ae93630d650a46a278291056b15d415d808b03ed0a460178575052210a435386732636443415d988f01164c9c24c84a685230afc2ba808f08e6066c01782bb1e82104c0458e0b05220ad44a7869b058209c47fe932904b60b240f8840729fe437cc1e42c997b2022c9508017122a3fca160c3ff07ca26fa15fc611056e15d412594bf005e121c1e281b0853b184447742919ece5514070427b808e21f20d2c025132904ee012965a81eb0094b6a40298b0e11740d640198052106c1f583df0032009472580f508e6364ca7484f7139a0344b1781e681eb392c02a838680330694014841b07be106407a813b0032532c148401988e600647df80290832100407a841b07be04ec0ce83912bfa13cc9248013005210ca00cc0f50052106420d83df027611cc1f683eb002e101c37b85e50bd2006413d94cb1146067499e84991c9e079a13dc02908360f7c20c80f50276101c37b8473002e0a741488303267a126c496413b88e600a400b93e700960dc4a6594c7027613dc13d40f581ea009402a87d681eb00a407a82bf28960b0439e86cd00010b06a25929a857f0afc29a8360857f03d431d802908320a441ef8473033a4cf415f8f730846101a139c27300110afe014841907221a8a14ec63b00521064148933d08e613cc29583691bf224341bc961a85230f7c2398371298e2434279840704e20e3a07ac029083203d40fa84e5033906960d294c7053909ee4e68de2847f0f2411f4213849a3daa0fcc04b0c05078613d8f4683bf1a340ad40879f263e1c0438f208107020c85f41c78aca15a40ad41af80fa1a9a0c8cebf2c0d062e0098f468313009c012847f08ee117c7bc81890c16184c2d297991c96000c0b092368313077c20c4127824e0b220b4c1131c1d059e0e9810c82bf1554556414384262bda0a0c14122ed0306344868b0d1a030204ac2e3012905060a08e130d49046684b8caf0792184495d9097195e057c08c8e230361046608c81430792106a0a1c611195d04fe432910482030b9416c908081ff0ee479a40fdae2215ba03ec07d01260d1203ec07d079603ee049808480fb01f430983a3123901f6294807d0d3218243b7407d812601e40d28e4b00f903861a680088187071c826408783f23db203ec5290185000607d808705220b040e7800100fa038459e8b6102d25e0c4028747161a01ee03d8bb481c3021c160829101fe03ec000807d039e0384bc188070e6a39c498b965e81c3073c1489783100a200c40387470e9e1cd4070943b17d205a4c0440e183c207940c580fd039501f60ae807d05210006160808702ba0a44000807d96ca32cc09f800924e62fb2000c0fb010e0a4416080ff00020d0c05581cf058203ec043829101fe00041a1807d0e1a0bb203ecb6b019216a488a814303cd00060e7815d00022cf43868291035e0642000c1cf0cee0a440b38ae90c7a0ef415f9783100a200440387470f421cd403e81a906521aac37485870bda0bdc070800080fb326409f807d02021d44619416785220c3c64c8ccd02ce30cc0c48bce861f073c14881a9062604fc1878c2b0ea201ec5e1430f852204fc187800886271c3460f82ed816e4dc207dc2c1010e288407d927314010b061768a0105da284c5108087039e49cc10e8341068e28f418988752ec6))) (q (ReplayFast.packedGroup 6 0x1661c881b304e24f24228830b0c2201641c88e9d04e2114401397991f7d0166b5e805908a601a41f5861129520e4474e84552b4a083c876935925f1083e02c8611041e18440ed839108ba09c4201840100b20acc308845507225d8cafe847f14aa09c4b5e83e10c22482c8ba95fb060d115603483a90721016630889d700b1114e034861129520e440d2847e886f10dc746443f85520bf21dac9a903c641521c8c069010909c6308830e80d3184403483b508720c3c1f088cd2cee09c47188391087e35840d040698c220c3c22886db087216ec2e080270bda01a41f344518c22076a21fc3b5068910ee4dd9782887318440c2443383c6613c174904c804f18442f680f7004e0612216c625256d075e30885f1236e458c24990f9214640220b6d4cb07e5010e02182a70c39030e86b828b1fb500d60eb80350185009e013816c87a3009c4544017802e0f42000c0270001108e00b92a68837009c21f419f802e067a0abc01702ad1066013927c84c7009c13142b1804e0ac2163c027058d0d3e013834e867b009c19e4111804e0442208c027119d017e013805e881f009c22d4405802e10421f8c02713d10f9e00b8fb487cb009c58043ab804e0eaa1ecc0271c710f1600b8d38877f005c25643bd804e280a1dcc02710f90e1e013901c8703009c4fe437b802e3d3a1bcc0272ba50dc600b91ec86df005c554436b804e5a0a1b4c017150d0d4600b835086cb005c3d74361804e277a1aec0272b110d3600b88c88673005c42d4317802e1c72189c017081d0c3e01384188607009c4f242f7804e2882178c02714390b2e0138a288577009c51242b5804e2782016c01700590a8601389fa853b009c505429b804e2852148c027142d0a0e0138a0c8503009c507427f804e286213dc02713d509660138a3c84a7009c5134241804e287a11dc02713e1089601389e68427009c5234209804e276a0fcc027148907de0138a10837f009c5194195804e288a00bc027002d061e30c8e5f12a905d60ba825304b241120bac4051e65054e2ec85971dfd04fe21d9106825f441c12e91da820343e417591b881fb3d2c03e80fd1f2a084c7af40fdae2603f2078ccf3020204fa06dc12f008e07dca69409b8f1e047c4aa8619047634ca045c09b288a0adc04d80d70c220aec1a180eb0db2022cb7f8c7901b60f6497e827f08f200ac7f288a681b70adc04d80eb011619f41a18c790db25bfc1a380852846000c14d868502ca06fc008866108f24a44b0d408b813601f406d86fb068e0adc233808b21be443404280f1009221e44cd40f188120afa045c09b01b6188c308807d068e0adc233834301ae0aec35c8661050214d4078800302a61024024808b01923d0c0fb9337195e06520a9c0db013637c430880d7068e0adc1a186b9050203c40ba84670c46198429a80030576054c13d81a082a70d1c15b84670136036c31186610a6a000c30880d706861ae414080f11be203ac36582bb0be211640cd8049030e104c05380c91e8633cc1e4897b01c21dac86d916e81b7026c36c82ca8137184c30880d103f2082415b86110686035c06d809b1dd63c340a9861d02b61a3400fc01f048213ea0a9c1f904120adc308834301b6035c04d8f0d1dd60d1c136817301ca0674161936302a5026e11281f9068e082415b8343013609b463c847481cb4a4427892d481370aec04d80e508a200c40cd800300aa4e04204887c844b0d1c042836503f21aa41a180850412512c07280310576012422841f9856e07e4112828308f203cc5aa4283856e0d1c0fc834318f2119c5aa4225856e0894308834301ae0aec1a38085044e47a497e827f052200c414142918c1624aa141c8bf1fca597a0fcc61106860aec1a38d9f010a1ddc0fc40f1862e3bac07841f9a3d24bf40e181f8844b0d1c0ae40d7844a0aec1a380d6844b1b2c30883c905061b7c457861308120fb411683cb00063d5430885f1112643b47a98aed119647bc112822304b2096cb06428385760a0c950834726750a0e36c82bb068e0adc1b780032ba605920efc439232e3df48ca41b587763c820c8c17300e21052050c4730cee02820c2c027083505b630888ce8227509c44196a081db044c336947c8173044c7e140ad81da20c2039c34101c901c60248575068e0f2c09d820c80934b8c3098071052210242ba80490796184415d8f0d015a066403940ad80920f2c30986111e4901ce15b82b480e302e402483cb015a184c03985750c220aec038819903364b8c78682f7017605b489690d120ae0bc416d82b70b3a0ad475f8409191d05b63088613079601242ba8073015a02e4038819b25c60aec18182e5030a0a341f4816c830b0aec337816c817743cc802828d234d01c603880b9a5c60a82038c5750c26012415d808b25420f2c00b8611056e07cc7868e3b0e3a202c05c4049a5c615d4038819105764a840248185054202ea0c8c2bb008e0a7205dc80b311e02e615b80db0506206437c4071830a01cc2ba8613015a0f2c02480710d1a18440ad81f30c3901c602480bb079615d430881f302a5012605d83cb0c22012403892e302a501c630883cb0aea066c0da8049017201c497182c281734b8c7fb407180e60614174868d0c2202b41e580bb036a012430985150be2113c038929707ce1edc3d988170e2619442b692e30c39) (q (ReplayFast.packedGroup 6 0x3e4a01cc03d1f0e00e49a38f508073168410d805700a2021c07d809b1eda021c01e8f870072392c0044039810e03ec7c885a10436015c01e8f87012a3c8401c8f8b07be0394aee87650ec21cac96281048073021c07d8f910b42086c02b80951e4200e4072c03d1f0e14d408a403987aa57743b2872b0071021e04a8f210b42086c02b8f95010e00243ff8761258a0394aab8f6c81cb168410d805700a2026c10d808705fe3e5404a8f210076168402b803d1f0e43dc79595111f15021e01e8f8700aa3e5404a8f210b42086c02b80510a3e082ca7480871f22227caee875d0286026c7bd8f6d0c32161441782970e2a53dc7c44095807a0eec7c34057807a3e1c7a28a4911c9014601e8f87036a147c01e8f8700764cbc04a875d0eca1d84936872b258a0144927805701c904162c2803d1f0e0f741b680391f2a4dec0044051a65e1d9439580511eda00f47c38055001203361ee8038812b00f47c383df0199014601e8f8700a2025479083ed1d6d02560288095019b22e47c54095807a3e1c1ef924f00af3e5410d85a1007a3e1c58e8f2b00120bfc1ee809480a300f47c3805500a2002479080cd1f2a015c7c689671ef618640fa40e58abe3e2a069c3d50e4d033601e8f8700a23c8445c8f8b07be5fe204dc1ed113d025622681248073072401c8dca810f050c0ab403d807a006c7c9403d812a4e0c1b180cd010e3c8428e85a11ea23d1401e809b1e56112411e91350f6a3dec9629279065a4c847c540cd812a074c086808481370d8c7908f5100063e5407e80fb265e1d74449926d01ca0c3a04ac36301360254a228f94812b026c0048f871aee0334790808704d602547bd91cd045d0336116809b8b42034c47281ed0b42034c7a288e51ea222bc3d580a3010a04140048f870a3a0d4c0018f63032203ec49a8f9505fe07a494b80cd0f62026cc0e95a31ef5034e7a880090b423e1c0ec8f211736034c01e81b92c0203f20eccf511f0e290c004851d03b20f5c2259577053e1ed416f92c51ef607b47b6956d0be2076c111c2a703ef04d421f41e99f0e11247ca41d99ea2064407d8f951f0e002417f844f053d06467c381911f2202140c0810d03120e4c7c4419180063e4400086548303112c00440e587ea0fec3be8f8a81a7112c7c340879f0e034c22580d31e4216840e4808681a7034c7ca80fb1eda3c841458f870b422e6c00480e526fa3d4401e889f2975039600480d31f2a3e1c07d88930056060421e8f8c81a73c847b689971f0d00f67c385a117363c8401e85f101a601f47ca81ed1eda0d6c928882f0ef649a43dc881d12be19240ec40d39f2215a48a78893283a3d548538f8a807b16845cd8f2103223d147c381911ea200f40f68f6c807b00f428e809725ae034c7e28223103a07140a392690012494413c815d25220a5c19180e5048506467c3851d1caa3db496b881d24d2494414b87151b06224a0bdc18502f605fc0458413056e17841238173049606440ce8f490092513c84c9583003611d4a4f8503079e406c06e9839187a07dc0f48c40848f104c2f082b702f605fc84a8715048e19e423b85710ed231e2123c17b08fe05fea258344816b18f40bf8683016a0cc43188911237631e205ac63d02fe1a0c2c380b5048e4ad20bdc17b02fe1a0c0b0841a82f70c940bd805e864b061415f824b0fbd05ee23a922f008e202495c8269233a22840bd862d2bf50c2e23f834485c7003412f811882173afc08583d324110b1e16c81de84df03e43544265803e11247fb42358882152c2a986a684430e9c001420186f606920cac0f90eed054640388270e6a20143e4807f0ad25d54081839f063a14741ed803d08160352056c08b068605441a3801b01f21b2c0ca8b41057625944b08c9b1772330c0ff80b7035201fc2b4942d0ea2040c2d5813d0e661cbc39b87c90ee21e84419839f073a0c7402082212aee0cac19480ad0f6209bc08f826500c21c3a0cac34701f2080411d8777094a0652100c347040e080459b8b05168601fcb148569100e60cc39a88270dd2040cbaa828b01a9080610380f9094a02dc10088070e6a040c03f8777176d080607c96290eee32fa0a8c34718460a7406483e5170208040458343017a3064b14870d0ad2525c0ac81a9100a20044039775058e60cc1ba8c1d0ee21e8439a88270dd23c4419581032eaa08d40a8416d861e06141ef923281f305b407c808482db05b407cd0df0cb2195c19c80f9061d05b6171807d01161a9c98d816d072219641a68347008a4cec20c8e6c82db1964353834d07220c3c0c283b102d90b8e03e970283d705cc0f54227844e076a0c3c2e3030d043e1a38ae4815302a40874307804a386a159c6112415099e9cc840e812b146c04a424f8b1600c2069c28b01a5073617d81cc82c31bdc0b041f585d6099a0abcbcb0649049628f92e1049e4efa013c20103fe0a6a00dc01b087209c402c81250c22009c0ed4125870a1004202401b80360162034c12530dd006e1c8847708721b7400d834303ea01a41c886db0b8216ec159819d08ea56bc1b48157049651ac213401b84e2184400d85ed03b5006e36d84390b8216ec308841107ce006c0ed92c3219d0ace21c861103b60acc13883af265a191a159c6112ec6482c21c80692de202140d98475139a0f84b17420f9f7e57f422e91bb0c79) (ReplayFast.packedGroup 6 0x15c5cc40058006021402d8051005a00140128055056e10241dc405b809600b4a119407083a13fc31196ed00222fe2002c05127ce012c3098003268e3d2c0ad802f0062001418881e3137a368c7a1838100e602dc583400580064d1c17f8051267a4f9c3098085005a002400282eb22060e5c87d840913850146185804b8c260adc02f804b268e000ca2280f280970adc02880630096092c136404b80c60adc02880f3005a102402f805b079200bc30885f100ee0ef40418f5300962bb46d78361131a0182041c08b280e004481892d480ef018c15b805101e6017c045802f0c2201dca0380110026546c20b80aa80ef017c031805b009605740624063856e014402f808501160d040c983b3049611da028c05f0be23d2c031805102f1018e02f8f4b0116023202fc02d2732202403882b708120f64305856301160d241fc81e680b700b402d861305d9016e4bc808b005a000c02d840911fa182c1c4405b92f2000c149800300fa016c04581410d3a0d441a4405b8c2601c44bc8003056e089c045802d0be2102447e8f4b1e6205e43a5966712350146016807100a101167259794805b0114016805b0442104c0bd917480b700b4022802f0c22016cb0e860b00be53c410897f92702104c20393e71b3d017e016808480b700bc0228611203653c4022802f0c22042c02d825f0361016e0168045005e184443194f106e6016c40981b080b700bc308805b1eb90116309802d00c601dc02f8045187a022c812407780c6104c0168045005e18441fd82f280c70e9c0d8806306e600b44b8841306e600b47a585e1005e069403b82b71ddd01debfc817708fd018e1d38373005a011401786112702018c07f83dd01060724064406383620e9a030c3ad1712048c5bf405f805e1844171901e808b017c0168061005e1844309804480c3017c0178611268e4b8c0b1822f109a13d400983c307f63c2202fc2b70b39012e01786111db500b6017861100ea2024038805f0096018403180072c3a00b492d886f07b60eda031c2bf009205ec7a1406180e2017c0238061001201d4003844b011d018615f804902f61d5202fc08b04d257fc245402f879600bc1dd800300c2035c15b834112f2074c0c98ae92ed2017a030c2b706f2021408683bb0006090cbb4847e80b73c6c1ea8f5680af4b943ed8c4927c609ac1ba842f23dd01461008414808b0cfc97f82111fc900fe1f185fe80774e6401c403780ea00b601c807900723d249cc800706c61f842ed80630c264fec187857b074610c443486f7264e05f48118000800f00e400383cb00f1001e00580510072015c8d780072012011400d91b7005a43e4c1291b50172024400491ad007e04ac8a0849300c235a418f8761052e4b140ed85f100e208fc96e400780ae001c005803900a2006c8db802d21f2609401d922b006e07b48b1805b00ce076c038808b02ca0cc41a4403780ae00e40058051003648ac8db91af0b0600b487c98252282124c6108037075a460c3ae81ff0be2491c93681db0efa0a5c7bb82f480af001c005803900a2220402b916300ee02a404381db03ae019ca5f816505f60cea043c881023101de00d91b70b0a2204804809721f200ec0169825052e09dc934875d265e124c08c805b8b0a025c14b827724d220743bd872b018e605c0e286cb06920cc419781cd0601015e38c8007801600e4028801b236e00b487c9825236a46240438881201200ec02b804700120b7c97087650e56016c8b189590b3a450424982970a8255bc00381192545016e87c88812012006c8db918900ae011c00482df25c21d9439580cc80af22048049189003646dc01690f9304a46d402b875d0eca49a404a805b09262564adb9163286e0ae202dc0770e56491c44090090132002402d80cd22c5016e4409009007625642ce9141052e55bc7bb805b235a0fecb08830e81331e3c440900901320a5c2ce916301360d646d3409b81b646c204cc03b105e458c4ac9321015e4504191956f024e016c1b291b0812b220480480570eba46d403b9189003646dc87c982504160b7c00480db23620d64310875b1b2e15fc8b1936d1d8e238c1434057803646dc87c8057265d021e00591890072014401690f9304a46bc0439009012a458c04c80bf007e026a04cc09d001600e4028801b236e00b487c98250eba1d849368099258a0324aa880ee817f08ac16f809b8172002204cc00b236a00e4028801b236e00b403880bd0be617d4804804500ee160c1ab90f9304a082c74492690eb64c5430f861b058a02fc3978103053902568c4802d21f260940b481390012071408f82df0292060c1934087801600e4028801b236e46bc2c18357231200b487c9825236a082c744803b245602640439163012a1d743b2876124da1cac962877d01a6031c7e592dd0b6a038c35681ff020e17d42f982f50e5e02fc29f861b0eb5025687c932f03da124a043c00b00a243e48c48039003646dc0169825236a021c99792e109260b7c03380091abe011c06d82b900ee46c414b862122f5021e3ae876124d24b141a740778a7e02448d64057a33a124a016c02d1cc20dda016d0f9304a3cf4748804502d2028c09c8009038a01dc0f68e1f005a124c151886b026a46c48c482df1e3901469718038801700e400589ab005500f61758008807300f47c380391dee)))) (q (q (ReplayFast.packedGroup 6 0x94852922280c7018c01a8341021900d61168034807f03dc024403580c60eec1a08343070e0de401b80ed006a024c02c807100e6012401f808b23de0cb40a7408b8686022c5d6983d0719022e199828f02a900feac180c9172e12c401f8b8e80e7012401b843f029e48dc7df843f0c7901c6031834101da00d40498037070e0eec7a58049087e0aa448d814f0aae48dc1078f54806b0eec01b804906820d0c1278387006210fc5d68271052e560c1e4837905fe00d403880731d2204fc94b82eb0f62432492383951b0e258c991910280e7078c21982e907320e548979323223501c617f800903c610cc1cc8395016e4c8c8274035868203241dd8035006e01241a1824f070e00c421f8bad04e20a5cac183c900e2002402e8175172e19245c5407187760c8c0a3807101fa2e2a038c16f05d20bac080910521b20d9c2c282750f61018e1e5808480af089402b8209096e0c0a02fc3c90009015e02b834704f5015e11284b50605012e98d807d30f100de01b804b183d00de01b84b500ae012c0648347184d015e25b8036809700dc02581c500ae12f402f82cb0692329c2528cc1199617fc65683a104c1017e01b804b00be018c01b8057003606545a286bb0dbe18dc045977c80c700dc02584b71859017e25b82f680af00dc02584b7017d012e01b806300e201cc1a3805f0972015c02480f7009606dc1d793d103f604cc919404b80e200dc0398347009501c6056807104760d1c1654071815a03341a38bbd015a03341a08347193a00dc03880c0819b01c40568b4706862cdc01b8b0501830544b1440ad80c600dc36584a3015a2cfc1a48ccb194d02b63658063015a012473e80f7036e04ec0fd837b1f4102b61a08037096a02b415e8c98815b0d0401b84b5193201c405680630bda1abc2d4803700360ac49cc9629053210ec400880701aa18dc3d08735104e09ac06c81030f9e02cc2ad808b0fd6252c4ea40ad815a00da038c063006e081410382b500e208ec1a38341059603ec13f80f7059600dc1e884b9027609041bd8e2e80c700dc031823b068e0b2c056c4b505ed018e03180ad167600dc0398207003603040ca8b47069216a41c185fe818301cc01b8b45163e2c12056c037068e02b465684b5195102b605680c10166104c07180370e1a06dc1a3801b01b6075406683a1037a16a401b91211569033624b81ef07e503060568347006e081c1bf80d2815b0d1c01b805f096a02fa031c063068e39f2025c04b0946017a031c03700c6006c1a4807316761c342ea8b05015a20cc2fe91910ab603445a240ad80e61c3443d406386820d0c59f84a3168d00de6118063015a331c2d48705006e25844b2801b01ba2d1406681c50682326c1a586af17720424b3f85671dae2ac4416882b004a1f2440d97690daa01d4060863f0c724dd42e985d10eb20e7c0a690be819b03746118063015a331c2d48705006e0aec5a080cd03fe12c4a09837f197a31b465595ff01ee2ee40fd81092cfe05cc55840dd9846018c0568cc7006e0aec06e8c9b068203345dc80ff020903766118063015a331c2d48bb90216037439b88332ea9042e0568bb906460d2401b810b034e044633c81af3111042e15d8063006e308c0568cc7177203fc08280b3085103766118063015a331c07f8bb90d5e16a438280dd273215a4baa80a1049620b44158cbb192a32cc3e487f110360e7c3c384430da9037661182bb00c600dc0568cc7274a31b45dc80ff020a02cc1918349034a2ac40d38203287619e497780dd195624bc2f682570c7a11da082c1030b521cc439b878110660a5412d87ce815b02b44a48c2317720aec01b8347168207fc0668063168a0c54082810780fe040a082c5670e1206a4399872f0e621cdc42187a10e9e20cc0e588731dae0c743768329030e1a3a07fc0ff057500de15d8105196600dc088802a806f00dc0048107050d00de03a800706c6018c09e844f0056042c5dc8f490ad200dc8ed95450889044603a8007022e066c0c0410ba5c6006c33b84732bea3d1c61183271dd5041e012802b05765124082c03901ff01fc5dc40fb85e24e9414e40f3816a2e0c5c683ad27fe2e22068c0f901a103162b580c481df0b1c7a940b7a0ae0ba489740618ace1e1202dc05b016e0182072ceeb05ca0b0a06dc02503a9034e069805e81af02fc68d8d3b30ca0962069c2cb198e619465640cda6260aea063d6a505c2462a062c1c70179000e001816c8033000c00c40018006000205fc003039d02f6001842a8173000c21240b5800602f2055c003067902a60018110813b000c133409b80060fc204cc0030c75025e0018e34812b000c52f409180061952046c00314e5022e0019298810f000c1d140838006343203bc003061d01ce0018b4280e3000c12940638006330a030c00303f1017e0018cc880b7000c5bc405780063292028c0031a29012e0018cbe8093000c0ed402f98ce260c1094005830a000e001804b000a022c15b8245016a11d2016c1e3043e44c2002c00301160adc042919d048a011c0bf40038c26000c03a92e30092001443c804b005e00b2002c04b0c26000c024807101924b8c03a802d28920014017c15b075a2e44385816b03550016017853903920952001c613009600b43088003268e3d2c0ad800517022ee4150870b295a200420482b71762) (q (ReplayFast.packedGroup 6 0x1ac022802300e2007c037807d006e070403d804b0d4e021404186770359020e00d96ab18b6442416c828d234501ee34d8f47055e004c49b406f803e01bc354801b0d4619d4022853b00465e6403b8369003a0124151827d009e0044788818911cd01be022802300e2007c00d8079010a1a747a380af07e60012022c023003e0064a7480448047008c9a3806b00de0704026406f80d601bc011801f010a1a6c0c5940680df007c01180192731019e03b83550009008e01b802300de019c03e801f003601249cc88091e920f2c12580a12d4200bc7a390cf059100be34d983f03fa5aaa011c06700fa007c07c8049010a1a6c0178f4703c2008c4a695d900e700dcc1e95fd008501be033807d003e006c00e92e3255214dc119801500de107caec96a102263c24198983711fe57f2037c067006e14dc971801f01f201f40218077080208da033c06702c600dc01881c100d7007403b8bad0091019e00f801b121a2734033853b009a0da403b8005076207042cf406985d2175a033c01f0d4619d4bcc8064809f00741c7804e80cb4b8c01b884d00220e3c02dc0731125010e6a2889305b6077a017c01d0081008619694ce803f0074024801f068e0c2c012834101ea4b8c4048f4900ee2eb4788828506be141416b95750099007e024815b26ea007418580210086007c7a58077175a0dac01784208087056c9ba801b003a4b8c40483e9267614e4017c05b0b5200ba010d375003600741a1802125c604841e588091e921874021947903d601dc152874310320b04788402180423d2a027c0a900ed00b60169105007a4772020cbad00ed008603b8dc31759007e00d801d1ed2380200ec037003a07b400d80410042275477582c305b60ba4027801f1bd20a9c94d40218042007403292e3288a058cbb480491296088c9734065806e00740f6801b00823bac16182db05d2013c00f862905f657ec028c0ad03f500860f6801b008200847f2404f81ca030c078401789e613f42a685510aaa005c1844021a5c6021200ec04f003a011c042401d809e07b4002801b00820074032802106fa019c0284021808207b400d93831dd600dc0a1802080cf511c0a196130789019602587790222014612493311b9e01bc21183c6809f07b4020801d00a2013c0328143077e09242798779085a4d9a032c01b000a010400e8066809f006c0028041003a07b4027806500cf01541f94065828602c40af893680a300440358936809f27540278dcf0492004449b404f83da006c2a8837d009d010611680650776019c0b38063031e3984028835d2b0657641a38041006e002474880f1089602e2028c04900ca018c0338167003a0aa415383cf00a207441a380cb019e3b0c8fe82ac80a3018c1bc80ed069203e436c876f1b6e1a0c028406782560212032c22d009201c415381f7009b00c401b401d809a360c02692e3010a4e0ca22804905524d1c0348065003a019c0004069809a4b8c042938307510146bb48478809b01341f0804d07c60142033c503129d0146026895900a22564033804d07be01e41c58f0d00020242033c239009a0f844ac83e300a301441ef833e80a3256402683e107c60f7c03e826500024dd2027c0711dd600dc03d812d00410136027804d00a2560c1a3865e80a30134a228051009e012415382a900fa006c4ac8067082e197c0d88f9917b1019ea228067299605ec95c93991b6e06ec37a813680a3013400d9445010a604c223404f809a01f4027808500ce2c8a027c04f009a03e402482a70552006c4ac869b026e07ec1e680691dd6086407c80db006e014418c822880d303e400d835d2b06098c03880632bb200dc02080f101c20252027d445009b01340b1804d02f64b8c02793470036256491b8f08809f0294027404d809a2564034801b00920aa4153812900f73bac01b82fd004101a64ac801b1dd6007c16182e9006d0136052835d25a253340268059806e0bf4018405180be0512020c041045a0d1c01b807100c602cc0d9865f000201641ae95d901e2020c62184b3096a01440df978300d220140f280990e8e051403d83f680b360f4049803707760164952808b01120b6483f907707323cdca80858081130eec0458093209a415c1cc8f330126415c04485ac81170b6c172844b21d1016601b83bb26520b9416c83bb0366016408785d903a2022c836828901360832045d83d0cbe10f4837907b05125764a72820d003a04c412593d1071a61aa02cc749213d01061168347006e0eec038806300624a944a780410116026c04780590059026e1f18ec2811f01c401b8347045a0eec0318031254a253c020808b0196033c1f180bf016608342d483210136035c07b8bad05f248ca045d6bd017200b2020c3bb00e2018c01b822d00624a944a781d1068e01041ae96bd0756023c94a85051b75010606580cf00c60d1c116803700e200c41dd92a5129e002404583131c5e0104056c2a70091010601b8071045a00c4031834707764a944a780090116033c06583131c5e02b416a811b079204040208001038a585405b851106ce1eec3a0814b030611ea05bc0cb019e2284031803700e200c4073804901ee09c41f1836e815b13fc28284f7059a1c0c1b8408b817e000401b82d11eca499c68e82b3027e0bac44390d9220a0aac2d4892880e727746a240718eae) (ReplayFast.packedGroup 6 0x12c04283cb0029004e0058019014200340008009001a01dc01f88a30025002e36580b5006e0e941a283612732003417f807d0015001e00392e30239002e02b85690015005605081ad003203a4003c00718b5004e0039328801f001c881400b800e3d6a004c007086e0132003c00b000e021401b800d001e004c1cc80088017001c0428015001600dc0068012802b0164002400b800e096c12e80388013002400584bb2311004e005821b006201f4011400f8012002c003803905ca3cda004c2d905be0022005c00b0c52003a005c0370016001c027800d0109003e0058f3101f2508a005c00f001a002a007c00f0c5257ec31b80070436004c07e830105f60142009c00f0c52001c00281dd0339003e005800f00260054001808700921a7401a815300820a9c9414015806e001c10d82ff03c60e640134013806e086c0f1803d309d003e003821b006e0bfc0f1801b001200b41758101202e010c003821b001e15bc097937500ae2664b52400f800e06e4b5283992dfa0b3c8ed400b810a001e1e58003000e011c0068287004a01e41379703069246747a480491f2e256a003c03700ea002c00980210d0e007c10d80a70036003c9cc80790496444491387650f72017c00b80f9002a420c0034015806e086c0d1802f0d4d001e00d821b014e1a1c00f93990496003c03c9111244e1d943dc805f002e028434d8007101203cc7a38bac800f1a6c0cc854f014203e4c1e94ff0d0e007c10d80a7001e006c88892270eca1cac1258037013201dc00a8581000d005600a929a802f005c9b393308017002ca6581e2800f00dc0078075000e0024a5d82df028e400c445915e8047086c2a38d70802f00dc03a821b009a078c0168217000e5bf44184013800a003e7a48037043a4e64007855b04a2096c177800905d60b7c00b80130066452a009d399006e087400780171e92004caf49330802f092c04640138cce4e640098199043600dc00782ef043a00c415c82a7011a092c0fd80f9081a61349984013806e003c12d821b27320944177800905be0bac2ad8f49311e06840098667060a211404f80170061004e8a581a30461003e7a48809006e4e640078317047207c46d19699004609340094023827a00aa007c03727320f2c022800905d60b7c011918f00fa003a011cf4900f2476cb5080eb004501167a480372732093416c82e503c601f4832907f0cce10fc182401385b2085403e913c800b00741d28005000600dc00d80f900924d140cf801315724e641b0800d05fd00ae015800d0011010e1da802a802b006c1ff83f2801b4e0c00a800d060e016402140238496197a00ac06500aa00340cd8037002a018c03e815700460e540308215018d0056001806500aa0054002800d060e066c01b801b04961db416990ed0c62011449a4065801a0094473803f00ed018e077889280c31f34aeb82dd21d5016600c8002801b003402c8687003e54c40ae8d5f068e0d0423b8d9f26fa576c31e8637307a092407e83a480b3003400e809c801b0124038801b268601f4a749399006e4dd4009869d06c200e40ab800d24ea04b412b804587e60ff403b4029a9aa2734452402787820022001d3750006011401093990051008602c8003003a018401080bd01922e4401383368043018c03080590006011400e80b500920324013833700ee17b401b93751e924b8c0108343024224ac6b84021803a02d49ba802118c1018e0308059000601149ba801d1f2201fc05a80c9004e0cdc14d40618006019c03096d5006e000c0228061010a065c05e801b003a3d0c0b083ad17225df431b86430dbe2e5a030c1210006019c02c801d00c20d0c779406180b2000c9ba804910124cec05e92e300ea011400e829701922e141d68b91004e58f4b1496d900da5df440386e905ce209c06a882f0bf101660018045003a0c2c01280b500920d040328061075a2e4407a8159040e4b8c7a48b89280a5df42f683750c6e0164054406180060c2c032937500d600e40318025003a01149718f49006e0d0405a83471ae23184aec806080d7019c001406380c6019e18d803680c700941a08049003a02d40228337040e0a0403192e31e9202d419b8207050200dc0c6828303d610fc6b84063816a5da4031406580ea03d2031c283031a00da02bc07f0102015a014c01d06c23482001c049003a02d400e8063038e056c00d9375003a317c1489629005201fc402880706ea10ec3e48735104e02ac00180df073e041cbaa8c5924a61474252849f1c0d018e62f82070521013e0f182728087006c033402980fe525a010c65f00c100760248013803a0104009806b0689004e151801f0d0e4dd4037802900c601ec9a3944527064cf40ce9769103205c40108013066a00dc03288ff0085004e00f86870e86013c009935e80c701c403180a3267a5da440c874280f7007c3439375005200747a580450036181403d80031db501ee00f801b0d0e4dd4002807706ea0fec03d836307e501ee3438097017a011400d839b0f5a1f2c37688470d1e00dc0e082dd017501be04283cb003e011400d868726ea07cc79240458d0e0312014cd6d25c6007c3438029008a0a140358025068e00dc0e09575006101aea85801e808b0d04014cd6d28f20a9415193991e9226fc01483330156070a011cb6d07de2f4a00fc0232706))) (q (ReplayFast.packedGroup 2 0xd849cc8005001a00ec18c930d152219e407c8ab905fd001e03e800680270034014805a8017000c005816300260054354805304650056125803702c64d1c97186cb001a06749f380010c92005421a8072802b0004006890d00ba38ac1e7806923a1004e01b800b02c60d84a22803b12964c32005c00b0026) (q (ReplayFast.packedGroup 1 0x60028019014200dc00092e302c62134a228011002500060028001006e003400c80a1049602d4004807d01f22e5c6188569061a003a002c037068a) (ReplayFast.packedGroup 0 0x3a002c0018005014200640008085046a0f2c00380790d51)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39711 : (runProg 6 (evenMask 217) (s39711,get4 s39711 0) p39711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h90 h94 h96 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s39711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,Z6945,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R (R Z4777 u84 84) u106 106),Z7796,(R u15 Z762 15)⟩,⟨(R u104 Z2009 104),(R (R Z5307 u84 84) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2886,Z6164,Z2886,Z2886⟩⟩,⟨⟨(R u36 Z161 36),(R Z4024 u106 106),Z7105,(R u36 Z161 36)⟩,⟨(R Z1071 u86 86),(R Z4939 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2295,(R Z5492 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R Z6432 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4232 u84 84),(R (R Z7233 u44 44) u92 92),(R Z375 u40 40)⟩,⟨Z1387,(R (R Z5057 u84 84) u86 86),Z1387,Z1387⟩,⟨(R u113 Z2532 113),(R Z5800 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z6677 u44 44),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z562,(R Z4488 u106 106),(R Z7480 u44 44),Z562⟩,⟨Z1783,(R (R (R Z5194 u84 84) u86 86) u90 90),Z1783,Z1783⟩,⟨(R u49 Z2701 49),Z5995,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3528,(R Z6813 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3814,Z6999,(R u65 Z27 65)⟩,⟨Z879,(R (R Z4819 u90 90) u106 106),Z879,Z879⟩,⟨Z2095,(R (R Z5334 u86 86) u90 90),Z2095,Z2095⟩,⟨(R u49 Z2932 49),(R Z6215 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4074,Z7136,(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z4962 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u46 Z2350 46),(R Z5554 u90 90),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3118 u128 128),(R Z6484 u92 92),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4284 u86 86),Z7271,(R u1 Z415 1)⟩,⟨Z1418,(R Z5080 u86 86),Z1418,Z1418⟩,⟨(R u49 Z2549 49),Z5831,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z6719 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4634 u112 112),Z7622,(R (R Z614 u80 80) u92 92)⟩,⟨Z1871,(R (R Z5215 u84 84) u106 106),Z1871,Z1871⟩,⟨Z2753,Z6035,Z2753,Z2753⟩,⟨Z3589,Z6847,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7035,(R u1 Z44 1)⟩,⟨Z941,(R Z4894 u112 112),Z941,Z941⟩,⟨(R u46 Z2143 46),(R Z5388 u86 86),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2977,Z6271,Z2977,Z2977⟩⟩,⟨⟨Z269,(R Z4126 u86 86),Z7171,Z269⟩,⟨Z1236,Z4993,Z1236,Z1236⟩,⟨(R u46 Z2366 46),(R Z5580 u90 90),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u127 Z3163 127),Z6567,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,(R Z4342 u106 106),(R Z7333 u92 92),Z472⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5111 u90 90) u112 112),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2598 49),(R Z5852 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z6742,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z660 79),(R Z4694 u112 112),(R Z7658 u92 92),(R u79 Z660 79)⟩,⟨Z1919,(R Z5239 u84 84),Z1919,Z1919⟩,⟨Z2796,Z6079,Z2796,Z2796⟩,⟨Z3645,Z6884,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,Z7058,(R u1 Z104 1)⟩,⟨(R Z991 u24 24),(R (R Z4921 u84 84) u86 86),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2225,(R (R Z5414 u86 86) u112 112),Z2225,Z2225⟩,⟨(R (R Z3015 u90 90) u106 106),Z6328,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4184,(R Z7197 u44 44),(R u15 Z308 15)⟩,⟨Z1297,(R Z5036 u106 106),Z1297,Z1297⟩,⟨(R (R Z2479 u40 40) u44 44),Z5650,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),(R Z6611 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4405 u90 90) u112 112),Z7422,(R (R Z510 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2657 36),Z5946,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3491,Z6764,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),(R Z4737 u90 90),Z7739,(R u15 Z732 15)⟩,⟨(R u104 Z1953 104),(R (R Z5285 u84 84) u106 106),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z2840 127),Z6119,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,Z6908,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R Z6972 u92 92),(R u1 Z9 1)⟩,⟨Z811,(R Z4784 u86 86),Z7815,Z811⟩,⟨(R u104 Z2059 104),(R Z5311 u84 84),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u88 Z2892 88),Z6175,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4036 u112 112),(R Z7110 u92 92),(R Z189 u100 100)⟩,⟨Z1083,(R Z4946 u86 86),Z1083,Z1083⟩,⟨(R u46 Z2303 46),(R Z5503 u112 112),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨Z3075,(R Z6453 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4242 u84 84),Z7248,(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5061 u84 84),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2536 113),(R Z5807 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R Z6684 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z586,Z4512,(R Z7568 u92 92),Z586⟩,⟨(R Z1812 u100 100),(R (R Z5200 u84 84) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z6007,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R Z6820 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,Z7007,(R u65 Z31 65)⟩,⟨Z888,(R Z4825 u90 90),Z888,Z888⟩,⟨Z2107,(R Z5343 u86 86),Z2107,Z2107⟩,⟨(R u113 Z2947 113),Z6227,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4092,Z7144,(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z4966 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u46 Z2354 46),(R (R Z5559 u90 90) u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6535,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4296 u86 86),(R Z7285 u44 44),(R u65 Z434 65)⟩,⟨(R Z1470 u30 30),(R (R Z5084 u86 86) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2569 113),(R Z5838 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,Z6725,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),(R Z4652 u106 106),Z7631,(R u15 Z621 15)⟩,⟨Z1894,(R Z5221 u84 84),Z1894,Z1894⟩,⟨Z2768,Z6043,Z2768,Z2768⟩,⟨Z3595,Z6857,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,Z7040,(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z4904 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z2153 46),(R (R Z5397 u86 86) u106 106),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z2984,Z6283,Z2984,Z2984⟩⟩,⟨⟨Z273,(R Z4134 u90 90),(R Z7176 u92 92),Z273⟩,⟨Z1260,(R Z4998 u112 112),Z1260,Z1260⟩,⟨(R u46 Z2370 46),(R Z5585 u90 90),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3175,Z6579,Z3175,Z3175⟩⟩,⟨⟨Z480,Z4350,(R Z7341 u92 92),Z480⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5120 u106 106),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2622 113),(R Z5858 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,Z6747,Z3436,Z3436⟩⟩,⟨⟨(R u46 Z689 46),Z4706,(R Z7666 u92 92),(R u46 Z689 46)⟩,⟨Z1924,(R Z5244 u84 84),Z1924,Z1924⟩,⟨(R Z2803 u86 86),Z6091,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3654,Z6891,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,Z7069,(R u65 Z118 65)⟩,⟨(R Z996 u24 24),(R Z4925 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2236,(R Z5422 u90 90),Z2236,Z2236⟩,⟨(R u63 Z3019 63),Z6340,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4192 u84 84) u86 86),Z7217,(R u15 Z320 15)⟩,⟨Z1304,(R Z5040 u106 106),Z1304,Z1304⟩,⟨(R u49 Z2514 49),(R (R Z5689 u106 106) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),Z6623,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4422,(R Z7428 u92 92),(R u15 Z519 15)⟩,⟨Z1757,(R Z5176 u106 106),Z1757,Z1757⟩,⟨(R u36 Z2666 36),Z5960,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3498,Z6777,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z737 15),Z4749,Z7747,(R u15 Z737 15)⟩,⟨Z1960,(R (R Z5292 u84 84) u106 106),Z1960,Z1960⟩,⟨(R u127 Z2849 127),Z6132,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,Z6915,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R (R Z6977 u44 44) u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4790 u86 86),(R Z7836 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z5319 u86 86),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6195,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4052,(R Z7116 u92 92),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4951 u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2340,(R (R Z5514 u90 90) u106 106),Z2340,Z2340⟩,⟨(R Z3094 u44 44),(R Z6460 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4250 u84 84),Z7255,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1398,(R Z5070 u84 84),Z1398,Z1398⟩,⟨Z2541,(R Z5813 u112 112),Z2541,Z2541⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩,⟨⟨(R Z590 u44 44),Z4604,(R Z7576 u92 92),(R Z590 u44 44)⟩,⟨Z1817,(R (R (R Z5204 u84 84) u86 86) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6019,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,(R Z6826 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7015,(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4872 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2128,(R Z5351 u86 86),Z2128,Z2128⟩,⟨(R u113 Z2956 113),Z6236,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z4100,(R Z7158 u44 44),Z244⟩,⟨Z1174,(R (R Z4975 u90 90) u112 112),Z1174,Z1174⟩,⟨(R u46 Z2358 46),(R (R Z5567 u90 90) u106 106),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3137 63),Z6547,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4306 u86 86),Z7292,(R u65 Z446 65)⟩,⟨(R u94 Z1480 94),Z5093,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2573 113),(R Z5844 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,Z6730,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4660 u106 106) u112 112),(R Z7646 u92 92),(R u79 Z645 79)⟩,⟨Z1900,(R (R Z5227 u84 84) u90 90),Z1900,Z1900⟩,⟨Z2776,(R Z6055 u92 92),Z2776,Z2776⟩,⟨Z3632,Z6872,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7045,(R u65 Z68 65)⟩,⟨Z974,Z4912,Z974,Z974⟩,⟨Z2189,(R (R Z5401 u86 86) u106 106),Z2189,Z2189⟩,⟨Z2989,Z6291,Z2989,Z2989⟩⟩,⟨⟨(R Z294 u86 86),Z4142,Z7185,(R Z294 u86 86)⟩,⟨(R Z1283 u90 90),(R Z5025 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2401,(R Z5621 u112 112),Z2401,Z2401⟩,⟨(R u46 Z3189 46),Z6591,(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨Z484,Z4362,Z7359,Z484⟩,⟨Z1659,(R Z5158 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z5864 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R Z6752 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u94 Z705 94),(R Z4716 u112 112),(R Z7677 u92 92),(R u94 Z705 94)⟩,⟨(R u46 Z1932 46),(R (R Z5254 u84 84) u112 112),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R u63 Z2808 63),Z6099,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,Z6898,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3986 u86 86),Z7080,(R u65 Z129 65)⟩,⟨Z1038,(R Z4931 u84 84),Z1038,Z1038⟩,⟨Z2241,(R Z5447 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6348,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4204 u84 84),(R Z7222 u44 44),(R u79 Z341 79)⟩,⟨Z1343,Z5044,Z1343,Z1343⟩,⟨(R u49 Z2524 49),Z5705,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3244 63),(R Z6655 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4444 u106 106),(R Z7433 u92 92),(R u79 Z543 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5183 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2684,Z5968,Z2684,Z2684⟩,⟨Z3510,Z6784,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z748 79),(R Z4754 u90 90),(R Z7761 u44 44),(R u79 Z748 79)⟩,⟨Z1969,(R (R Z5296 u84 84) u106 106),Z1969,Z1969⟩,⟨Z2859,Z6140,Z2859,Z2859⟩,⟨Z3719,Z6929,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,Z6992,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4799 u90 90),(R Z7846 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z5328 u86 86) u90 90),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u49 Z2921 49),Z6203,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4062,Z7131,(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),Z4957,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2344 u110 110),(R (R Z5525 u90 90) u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3099,(R Z6472 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4258 u86 86) u90 90),Z7263,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1408,(R (R Z5074 u86 86) u90 90),Z1408,Z1408⟩,⟨(R u49 Z2545 49),(R (R Z5819 u106 106) u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,Z6713,Z3323,Z3323⟩⟩,⟨⟨Z600,(R Z4624 u106 106),Z7596,Z600⟩,⟨(R u36 Z1834 36),(R (R Z5208 u84 84) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2743 113),Z6027,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,Z6842,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R Z7028 u44 44),(R u1 Z40 1)⟩,⟨Z924,(R (R Z4885 u106 106) u112 112),Z924,Z924⟩,⟨(R Z2134 u106 106),(R Z5384 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2966,Z6256,Z2966,Z2966⟩⟩,⟨⟨Z262,Z4112,(R Z7164 u44 44),Z262⟩,⟨(R u88 Z1218 88),(R Z4984 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u46 Z2362 46),(R (R Z5571 u90 90) u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u127 Z3152 127),Z6559,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4316 u90 90),Z7322,(R u65 Z452 65)⟩,⟨Z1490,(R Z5106 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2577 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3399,(R Z6736 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),(R Z4672 u106 106),(R Z7651 u92 92),(R u79 Z656 79)⟩,⟨Z1911,(R (R (R Z5231 u84 84) u90 90) u112 112),Z1911,Z1911⟩,⟨Z2781,Z6067,Z2781,Z2781⟩,⟨Z3639,(R Z6877 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,Z3880,Z7051,Z87⟩,⟨Z984,Z4916,Z984,Z984⟩,⟨Z2218,(R Z5410 u86 86),Z2218,Z2218⟩,⟨Z3002,Z6312,Z3002,Z3002⟩⟩,⟨⟨(R Z298 u86 86),Z4170,(R Z7190 u92 92),(R Z298 u86 86)⟩,⟨Z1290,(R Z5029 u106 106),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5635 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3210 94),Z6599,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4374 u90 90),(R Z7389 u44 44),(R Z506 u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5162,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R Z5870 u112 112),Z2645,Z2645⟩,⟨Z3465,(R Z6759 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R Z7685 u92 92),(R u15 Z727 15)⟩,⟨(R u46 Z1942 46),(R (R Z5281 u84 84) u112 112),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u63 Z2820 63),Z6107,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3670,Z6902,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4000,Z7098,(R u36 Z150 36)⟩,⟨Z1048,(R Z4935 u84 84),Z1048,Z1048⟩,⟨(R (R Z2291 u106 106) u112 112),Z5486,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3051 127),Z6416,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,(R Z4222 u84 84),(R Z7228 u92 92),Z349⟩,⟨Z1366,(R Z5051 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2528 113),(R Z5796 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),Z6667,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4456 u112 112),Z7458,(R u79 Z551 79)⟩,⟨(R u36 Z1771 36),Z5190,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5983 u92 92),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3519,Z6792,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4768 u84 84) u86 86),(R Z7788 u44 44),(R u79 Z755 79)⟩,⟨(R Z2002 u40 40),(R Z5301 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6152 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3746,Z6937,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z6959 u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z4780 u84 84) u112 112),Z7805,(R u15 Z763 15)⟩,⟨(R u104 Z2010 104),(R (R Z5308 u84 84) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2888 104),Z6168,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z162,Z4028,Z7106,Z162⟩,⟨(R Z1072 u86 86),(R Z4943 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u46 Z2300 46),(R Z5493 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3063 127),Z6439,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4236 u84 84),(R Z7235 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5058 u84 84),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2533 113),(R Z5801 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R Z6679 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z565,(R Z4498 u112 112),(R Z7481 u44 44),Z565⟩,⟨Z1791,(R (R Z5195 u84 84) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z5996,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,Z6815,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3816,Z7000,(R u65 Z28 65)⟩,⟨Z885,(R Z4821 u90 90),Z885,Z885⟩,⟨Z2096,(R (R (R Z5336 u86 86) u90 90) u112 112),Z2096,Z2096⟩,⟨(R u113 Z2940 113),(R Z6216 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4086,(R Z7140 u44 44),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),Z4963,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u46 Z2351 46),(R (R Z5555 u90 90) u112 112),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6487 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4286 u86 86) u106 106),Z7281,(R u1 Z421 1)⟩,⟨Z1447,(R (R Z5081 u86 86) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R Z5833 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,Z6721,Z3328,Z3328⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4636 u112 112),(R Z7625 u44 44),(R (R Z616 u80 80) u92 92)⟩,⟨Z1885,(R (R Z5218 u84 84) u112 112),Z1885,Z1885⟩,⟨Z2757,Z6036,Z2757,Z2757⟩,⟨Z3591,(R Z6851 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7036,(R u1 Z45 1)⟩,⟨(R Z964 u84 84),Z4897,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2144,(R Z5389 u86 86),Z2144,Z2144⟩,⟨Z2978,Z6272,Z2978,Z2978⟩⟩,⟨⟨Z270,(R Z4127 u86 86),Z7172,Z270⟩,⟨Z1241,Z4994,Z1241,Z1241⟩,⟨(R u46 Z2367 46),(R (R Z5581 u90 90) u112 112),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3164 127),Z6568,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z473,(R Z4344 u106 106),(R Z7334 u92 92),Z473⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5112 u90 90),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2609 49),(R Z5853 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3432,(R Z6743 u44 44),Z3432,Z3432⟩⟩,⟨⟨Z669,(R Z4696 u112 112),(R Z7659 u92 92),Z669⟩,⟨Z1920,(R (R Z5240 u84 84) u106 106),Z1920,Z1920⟩,⟨Z2800,Z6080,Z2800,Z2800⟩,⟨Z3647,Z6886,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3911 u86 86),Z7062,(R u65 Z115 65)⟩,⟨(R Z992 u24 24),(R Z4922 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2229,(R Z5415 u86 86),Z2229,Z2229⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6331 u44 44),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4186,Z7199,(R u15 Z309 15)⟩,⟨Z1298,(R Z5037 u106 106),Z1298,Z1298⟩,⟨(R u49 Z2509 49),Z5652,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),(R Z6612 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4406 u90 90) u112 112),(R Z7424 u92 92),(R (R Z511 u90 90) u106 106)⟩,⟨Z1712,(R Z5173 u106 106),Z1712,Z1712⟩,⟨Z2658,Z5955,Z2658,Z2658⟩,⟨Z3493,(R Z6767 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z734 15),Z4742,Z7740,(R u15 Z734 15)⟩,⟨(R u104 Z1954 104),(R (R Z5288 u84 84) u112 112),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z2841 127),Z6120,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,Z6911,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z6973 u92 92),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4785 u86 86) u90 90),Z7816,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2060 104),(R Z5312 u84 84),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6176,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4040,(R Z7112 u92 92),(R (R Z190 u84 84) u100 100)⟩,⟨Z1086,(R (R Z4948 u86 86) u112 112),Z1086,Z1086⟩,⟨(R u46 Z2304 46),(R Z5504 u112 112),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3084,(R Z6455 u92 92),Z3084,Z3084⟩⟩,⟨⟨Z380,(R Z4243 u84 84),Z7251,Z380⟩,⟨(R Z1393 u95 95),(R Z5064 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2537 113),Z5810,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z6687 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4593 u106 106),(R Z7569 u92 92),(R Z587 u44 44)⟩,⟨(R Z1813 u100 100),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2724,Z6008,Z2724,Z2724⟩,⟨Z3540,(R Z6821 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7010,(R u65 Z32 65)⟩,⟨Z889,(R Z4831 u106 106),Z889,Z889⟩,⟨Z2108,(R (R Z5345 u86 86) u106 106),Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6228,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4094 u106 106),Z7146,(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),(R Z4970 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u46 Z2355 46),(R (R Z5562 u90 90) u112 112),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3124,Z6536,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4298 u86 86) u112 112),(R Z7286 u44 44),(R u65 Z437 65)⟩,⟨(R Z1471 u30 30),(R Z5085 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2570 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R Z6726 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z632 15),(R Z4653 u106 106),Z7632,(R u15 Z632 15)⟩,⟨Z1896,(R (R Z5222 u84 84) u90 90),Z1896,Z1896⟩,⟨Z2769,Z6044,Z2769,Z2769⟩,⟨Z3596,Z6860,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7041 u92 92),(R u65 Z65 65)⟩,⟨Z969,(R Z4905 u86 86),Z969,Z969⟩,⟨(R u46 Z2154 46),(R (R Z5398 u86 86) u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2986,Z6284,Z2986,Z2986⟩⟩,⟨⟨Z282,(R Z4136 u90 90),Z7178,Z282⟩,⟨Z1273,Z4999,Z1273,Z1273⟩,⟨(R u46 Z2371 46),(R Z5586 u90 90),(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨Z3177,Z6580,Z3177,Z3177⟩⟩,⟨⟨Z481,Z4352,(R Z7342 u92 92),Z481⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5129,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z5859 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,Z6748,Z3437,Z3437⟩⟩,⟨⟨(R Z692 u30 30),Z4708,(R (R Z7673 u44 44) u92 92),(R Z692 u30 30)⟩,⟨(R u46 Z1929 46),(R Z5245 u84 84),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2804 u86 86),Z6092,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3656,Z6892,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R Z7070 u92 92),(R u65 Z126 65)⟩,⟨Z1023,(R Z4928 u84 84),Z1023,Z1023⟩,⟨Z2237,(R (R Z5424 u90 90) u106 106),Z2237,Z2237⟩,⟨(R u63 Z3023 63),Z6343,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4194 u84 84),Z7218,(R u79 Z334 79)⟩,⟨Z1308,(R Z5041 u106 106),Z1308,Z1308⟩,⟨(R u49 Z2515 49),(R Z5690 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),Z6624,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4436,(R (R Z7429 u44 44) u92 92),(R u15 Z525 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5177 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u36 Z2667 36),Z5963,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3500,Z6778,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z739 15),Z4750,Z7756,(R u15 Z739 15)⟩,⟨(R u104 Z1962 104),(R (R Z5293 u84 84) u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z2850 127),Z6135,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3704,Z6916,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R Z6979 u92 92),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4792 u86 86) u106 106),Z7840,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R Z5320 u86 86) u106 106),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6196,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z194,(R Z4056 u84 84),(R Z7117 u92 92),Z194⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4952 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2341,(R Z5515 u90 90),Z2341,Z2341⟩,⟨(R Z3095 u44 44),(R Z6463 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4252 u84 84),Z7256,(R u88 Z391 88)⟩,⟨Z1402,(R Z5071 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2542 49),Z5814,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z6707,Z3320,Z3320⟩⟩,⟨⟨(R Z591 u44 44),(R Z4606 u112 112),(R Z7577 u92 92),(R Z591 u44 44)⟩,⟨(R u36 Z1821 36),(R (R Z5205 u84 84) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2733 113),Z6020,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3561,(R Z6827 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,Z7024,(R u1 Z37 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4875,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2130 u106 106),(R (R Z5356 u86 86) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z6244,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z4104,Z7160,Z247⟩,⟨(R Z1181 u95 95),(R Z4976 u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u46 Z2359 46),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u63 Z3139 63),Z6548,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4308 u86 86),(R Z7295 u92 92),(R u65 Z447 65)⟩,⟨(R u94 Z1481 94),(R Z5095 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2574 113),(R Z5845 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3394,Z6731,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z646 79),(R Z4662 u106 106),(R (R Z7647 u44 44) u92 92),(R u79 Z646 79)⟩,⟨Z1901,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1901,Z1901⟩,⟨Z2777,(R Z6056 u92 92),Z2777,Z2777⟩,⟨Z3633,Z6873,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,Z7047,(R u65 Z69 65)⟩,⟨Z978,Z4913,Z978,Z978⟩,⟨(R Z2212 u44 44),(R (R Z5402 u86 86) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2990,Z6292,Z2990,Z2990⟩⟩,⟨⟨Z295,Z4144,Z7186,Z295⟩,⟨(R Z1285 u90 90),Z5026,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5628 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u46 Z3194 46),Z6592,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨Z485,Z4366,Z7361,Z485⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5159,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z5865 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z6754,Z3456,Z3456⟩⟩,⟨⟨(R u94 Z714 94),(R Z4718 u112 112),(R (R Z7679 u44 44) u92 92),(R u94 Z714 94)⟩,⟨(R u46 Z1933 46),(R Z5256 u84 84),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u63 Z2811 63),Z6100,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,Z6899,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3988 u86 86),Z7081,(R u65 Z130 65)⟩,⟨Z1044,(R Z4932 u84 84),Z1044,Z1044⟩,⟨Z2278,(R Z5474 u106 106),Z2278,Z2278⟩,⟨(R u127 Z3045 127),Z6411,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4206 u84 84),Z7224,(R u79 Z343 79)⟩,⟨Z1356,Z5045,Z1356,Z1356⟩,⟨(R u113 Z2525 113),(R Z5789 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),(R Z6656 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4450,Z7444,(R u79 Z544 79)⟩,⟨(R Z1763 u106 106),Z5186,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2694 u100 100),Z5971,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3512,(R Z6788 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z750 79),Z4759,Z7766,(R u79 Z750 79)⟩,⟨(R Z1975 u110 110),(R (R Z5297 u84 84) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2860,Z6147,Z2860,Z2860⟩,⟨Z3721,Z6930,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3808,Z6993,(R u65 Z24 65)⟩,⟨Z864,(R Z4806 u106 106),(R Z7847 u44 44),Z864⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R Z5331 u86 86) u90 90),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u49 Z2927 49),Z6204,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4064,(R Z7132 u44 44),(R u1 Z212 1)⟩,⟨(R Z1151 u24 24),Z4958,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2345 u110 110),(R (R Z5528 u90 90) u112 112),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3100,(R (R Z6475 u44 44) u92 92),Z3100,Z3100⟩⟩,⟨⟨Z406,(R Z4262 u86 86),Z7264,Z406⟩,⟨Z1409,(R Z5075 u86 86),Z1409,Z1409⟩,⟨(R u49 Z2546 49),(R Z5822 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z6714,Z3324,Z3324⟩⟩,⟨⟨Z606,Z4626,Z7602,Z606⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z5209 u84 84),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u113 Z2744 113),Z6028,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3577,(R Z6843 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R Z7029 u44 44),(R u1 Z41 1)⟩,⟨Z926,(R Z4886 u106 106),Z926,Z926⟩,⟨Z2135,(R Z5385 u86 86),Z2135,Z2135⟩,⟨Z2969,Z6260,Z2969,Z2969⟩⟩,⟨⟨Z263,Z4120,(R Z7165 u44 44),Z263⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4987 u112 112),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u46 Z2363 46),(R (R Z5573 u90 90) u112 112),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u127 Z3153 127),Z6560,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,Z4318,Z7326,Z455⟩,⟨Z1492,(R Z5107 u90 90),Z1492,Z1492⟩,⟨Z2593,(R (R Z5849 u106 106) u112 112),Z2593,Z2593⟩,⟨Z3412,Z6738,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z657 79),Z4676,(R Z7654 u92 92),(R u79 Z657 79)⟩,⟨Z1912,(R (R Z5232 u84 84) u90 90),Z1912,Z1912⟩,⟨Z2787,Z6068,Z2787,Z2787⟩,⟨Z3641,Z6881,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7052,Z88⟩,⟨Z985,(R Z4917 u112 112),Z985,Z985⟩,⟨Z2219,(R Z5411 u86 86),Z2219,Z2219⟩,⟨(R Z3012 u106 106),Z6316,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z299 u86 86),Z4172,Z7192,(R Z299 u86 86)⟩,⟨Z1291,(R Z5032 u112 112),Z1291,Z1291⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3212 94),Z6600,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4390 u90 90),Z7395,(R Z507 u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z5872,Z2647,Z2647⟩,⟨Z3467,Z6761,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),Z4733,(R Z7686 u92 92),(R u15 Z728 15)⟩,⟨Z1943,(R Z5282 u84 84),Z1943,Z1943⟩,⟨(R u63 Z2826 63),Z6108,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,Z6904,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z158,Z4002,Z7101,Z158⟩,⟨Z1063,(R Z4936 u84 84),Z1063,Z1063⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5488 u106 106),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3056 127),Z6420,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R Z4224 u84 84),(R Z7229 u92 92),Z353⟩,⟨Z1381,(R Z5052 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2529 113),(R Z5797 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6668,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4466,Z7459,(R u79 Z555 79)⟩,⟨(R u36 Z1773 36),Z5191,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z5984 u92 92),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3524,(R Z6806 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4770 u84 84) u90 90),(R Z7789 u44 44),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u104 Z2004 104),(R (R Z5303 u84 84) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6159,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3747,(R Z6941 u44 44),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z6968,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4782 u84 84),Z7806,(R u15 Z765 15)⟩,⟨Z2015,(R (R Z5309 u84 84) u112 112),Z2015,Z2015⟩,⟨(R u88 Z2889 88),Z6171,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z172,Z4032,(R Z7108 u92 92),Z172⟩,⟨(R Z1074 u86 86),(R Z4944 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u46 Z2301 46),(R Z5495 u112 112),(R u46 Z2301 46),(R u46 Z2301 46)⟩,⟨Z3068,Z6440,Z3068,Z3068⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4240 u84 84) u112 112),(R Z7236 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5059 u84 84) u90 90),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2534 113),Z5802,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6680 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z579,(R Z4500 u112 112),Z7486,Z579⟩,⟨Z1808,(R (R Z5196 u84 84) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z5999,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z6817,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,(R Z7004 u44 44),(R u65 Z29 65)⟩,⟨Z886,(R (R Z4822 u90 90) u112 112),Z886,Z886⟩,⟨Z2104,(R (R Z5337 u86 86) u90 90),Z2104,Z2104⟩,⟨(R u113 Z2943 113),Z6223,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4088,Z7142,(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),Z4964,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u46 Z2352 46),(R Z5556 u90 90),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6491 u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4290 u86 86),Z7282,(R u1 Z424 1)⟩,⟨(R Z1468 u30 30),(R Z5082 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2551 49),(R Z5834 u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,Z6722,Z3351,Z3351⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4642,(R Z7626 u44 44),(R (R Z617 u80 80) u92 92)⟩,⟨Z1892,(R Z5219 u84 84),Z1892,Z1892⟩,⟨Z2762,Z6039,Z2762,Z2762⟩,⟨Z3593,Z6854,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7037,(R u65 Z62 65)⟩,⟨(R Z965 u84 84),Z4901,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2145,(R (R Z5390 u86 86) u106 106),Z2145,Z2145⟩,⟨Z2980,(R Z6275 u44 44),Z2980,Z2980⟩⟩,⟨⟨Z271,Z4130,Z7173,Z271⟩,⟨Z1242,(R Z4995 u106 106),Z1242,Z1242⟩,⟨(R u46 Z2368 46),(R (R Z5582 u90 90) u112 112),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u127 Z3165 127),Z6571,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z475,Z4346,(R (R Z7338 u44 44) u92 92),Z475⟩,⟨(R u94 Z1536 94),(R Z5113 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2610 49),Z5856,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,Z6745,Z3433,Z3433⟩⟩,⟨⟨Z671,Z4700,(R (R Z7662 u44 44) u92 92),Z671⟩,⟨Z1922,(R Z5241 u84 84),Z1922,Z1922⟩,⟨(R Z2801 u86 86),(R Z6083 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3649,Z6888,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,Z7065,(R u65 Z116 65)⟩,⟨(R Z993 u24 24),(R (R Z4923 u84 84) u90 90),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2230,(R Z5416 u86 86),Z2230,Z2230⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6332 u44 44),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4188,Z7201,(R u15 Z315 15)⟩,⟨Z1302,(R (R Z5038 u106 106) u112 112),Z1302,Z1302⟩,⟨(R u49 Z2510 49),(R Z5680 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z6619,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,(R (R Z4407 u90 90) u112 112),(R Z7425 u92 92),Z512⟩,⟨(R u36 Z1723 36),(R (R Z5174 u106 106) u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2664 36),Z5956,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3495,(R Z6774 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z735 15),(R Z4744 u106 106),Z7745,(R u15 Z735 15)⟩,⟨Z1956,(R Z5289 u84 84),Z1956,Z1956⟩,⟨(R u127 Z2846 127),(R Z6123 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R Z6912 u44 44),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R Z6974 u92 92),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4786 u86 86),Z7817,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2066 104),(R (R Z5313 u86 86) u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2897 104),Z6184,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4046,(R (R Z7113 u44 44) u92 92),(R (R Z191 u84 84) u100 100)⟩,⟨Z1095,(R Z4949 u86 86),Z1095,Z1095⟩,⟨Z2338,Z5506,Z2338,Z2338⟩,⟨Z3086,(R Z6456 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z382 88),(R Z4244 u84 84),(R Z7252 u44 44),(R u88 Z382 88)⟩,⟨Z1396,(R (R Z5066 u84 84) u106 106),Z1396,Z1396⟩,⟨(R u113 Z2538 113),(R Z5811 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z6688 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4596 u106 106),(R (R Z7573 u44 44) u92 92),(R Z588 u44 44)⟩,⟨(R Z1814 u100 100),(R (R Z5202 u84 84) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),(R Z6011 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z6823 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,Z7013,(R u65 Z34 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4842 u106 106),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2109,(R (R Z5348 u86 86) u112 112),Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z6231,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4096 u106 106),Z7150,(R u65 Z238 65)⟩,⟨Z1167,(R (R Z4972 u90 90) u106 106),Z1167,Z1167⟩,⟨(R u46 Z2356 46),(R Z5565 u90 90),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u63 Z3127 63),Z6539,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4300 u86 86) u112 112),Z7290,(R u65 Z440 65)⟩,⟨(R u94 Z1478 94),(R Z5086 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2571 113),(R Z5842 u106 106),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3380,Z6728,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z634 15),(R Z4656 u106 106),(R Z7643 u92 92),(R u15 Z634 15)⟩,⟨Z1897,(R (R Z5223 u84 84) u90 90),Z1897,Z1897⟩,⟨Z2773,Z6051,Z2773,Z2773⟩,⟨Z3613,Z6861,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7043,(R u65 Z66 65)⟩,⟨Z972,Z4906,Z972,Z972⟩,⟨(R u46 Z2155 46),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z2987,Z6287,Z2987,Z2987⟩⟩,⟨⟨Z288,Z4138,Z7179,Z288⟩,⟨Z1277,Z5001,Z1277,Z1277⟩,⟨(R u46 Z2372 46),(R Z5591 u106 106),(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨Z3182,(R Z6583 u44 44),Z3182,Z3182⟩⟩,⟨⟨Z482,(R Z4356 u112 112),Z7353,Z482⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5131 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z5860,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3445,Z6749,Z3445,Z3445⟩⟩,⟨⟨Z702,(R Z4712 u112 112),(R Z7675 u92 92),Z702⟩,⟨Z1930,(R Z5246 u84 84),Z1930,Z1930⟩,⟨(R Z2805 u86 86),Z6095,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3658,Z6893,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,Z7072,(R u65 Z127 65)⟩,⟨Z1025,(R Z4929 u84 84),Z1025,Z1025⟩,⟨Z2238,(R (R Z5427 u90 90) u112 112),Z2238,Z2238⟩,⟨(R u63 Z3024 63),Z6344,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4196 u84 84),Z7219,(R u79 Z335 79)⟩,⟨(R Z1310 u30 30),Z5042,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u49 Z2518 49),(R Z5692 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),Z6627,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4438,(R Z7431 u92 92),(R u15 Z531 15)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5178,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2669,Z5964,Z2669,Z2669⟩,⟨Z3506,(R Z6781 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),(R Z4751 u84 84),Z7758,(R u15 Z741 15)⟩,⟨(R u104 Z1963 104),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z2852 127),Z6136,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3706,Z6917,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R Z6980 u92 92),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4795 u86 86) u112 112),Z7841,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5323 u86 86) u112 112),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2912,Z6199,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z195 1),(R Z4058 u86 86),Z7128,(R u1 Z195 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4953,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2342 u110 110),(R (R Z5517 u90 90) u112 112),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3096 u44 44),(R Z6464 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4254 u86 86),(R Z7260 u44 44),(R u104 Z392 104)⟩,⟨Z1403,(R Z5072 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2543 49),Z5815,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,Z6708,Z3321,Z3321⟩⟩,⟨⟨Z593,(R Z4608 u112 112),Z7588,Z593⟩,⟨(R u36 Z1822 36),(R (R Z5206 u84 84) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2738 113),Z6023,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,(R Z6828 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,Z7025,(R u1 Z38 1)⟩,⟨Z917,(R Z4879 u112 112),Z917,Z917⟩,⟨(R Z2131 u106 106),(R Z5382 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,(R Z6248 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z256,(R Z4106 u112 112),Z7161,Z256⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4978 u90 90),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u46 Z2360 46),(R (R Z5569 u90 90) u106 106),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u63 Z3140 63),(R Z6551 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4310 u86 86),Z7304,(R u65 Z449 65)⟩,⟨(R u94 Z1482 94),Z5101,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2575 113),(R Z5846 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,Z6732,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),(R Z4664 u106 106),(R Z7649 u92 92),(R u79 Z647 79)⟩,⟨Z1905,(R (R Z5229 u84 84) u90 90),Z1905,Z1905⟩,⟨Z2778,Z6063,Z2778,Z2778⟩,⟨Z3635,(R Z6875 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7048 u44 44),(R u65 Z70 65)⟩,⟨Z979,(R Z4914 u106 106),Z979,Z979⟩,⟨(R Z2214 u44 44),(R (R Z5404 u86 86) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2991,(R Z6304 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z296 u86 86),(R Z4164 u106 106),Z7187,(R Z296 u86 86)⟩,⟨(R Z1286 u90 90),Z5027,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5633 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3199 u30 30),Z6595,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z486,(R Z4370 u90 90),Z7367,Z486⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z5867,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z6755,Z3460,Z3460⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4720 u112 112),(R (R Z7680 u44 44) u92 92),(R (R Z719 u80 80) u110 110)⟩,⟨Z1934,(R (R Z5278 u84 84) u106 106),Z1934,Z1934⟩,⟨(R u63 Z2814 63),Z6103,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,Z6900,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z3990,(R Z7095 u92 92),Z141⟩,⟨Z1045,(R (R Z4933 u84 84) u112 112),Z1045,Z1045⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5481 u106 106),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3049 127),Z6412,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4218 u84 84),Z7225,(R u79 Z344 79)⟩,⟨Z1363,(R Z5047 u112 112),Z1363,Z1363⟩,⟨(R u113 Z2526 113),Z5791,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z6663,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4452,Z7450,(R u79 Z545 79)⟩,⟨Z1765,(R Z5187 u112 112),Z1765,Z1765⟩,⟨(R Z2695 u84 84),Z5979,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3515,Z6790,Z3515,Z3515⟩⟩,⟨⟨(R u79 Z751 79),(R Z4761 u106 106),Z7767,(R u79 Z751 79)⟩,⟨Z1977,(R (R Z5299 u84 84) u112 112),Z1977,Z1977⟩,⟨Z2870,Z6148,Z2870,Z2870⟩,⟨Z3742,(R Z6934 u92 92),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R Z6996 u44 44),(R u65 Z25 65)⟩,⟨Z875,(R Z4814 u90 90),(R Z7848 u44 44),Z875⟩,⟨Z2083,(R (R Z5332 u86 86) u90 90),Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6211,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4068 u90 90),Z7134,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z4959 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2347,(R Z5531 u90 90),Z2347,Z2347⟩,⟨Z3105,(R (R Z6476 u44 44) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z411 1),(R Z4266 u86 86),Z7266,(R u1 Z411 1)⟩,⟨Z1410,(R Z5076 u86 86),Z1410,Z1410⟩,⟨(R u49 Z2547 49),(R Z5824 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z6715,Z3325,Z3325⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4628,Z7604,(R (R Z612 u80 80) u92 92)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5213 u84 84),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2745 113),Z6031,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,Z6845,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3849,(R Z7030 u44 44),(R u1 Z42 1)⟩,⟨Z937,(R Z4888 u106 106),Z937,Z937⟩,⟨(R u46 Z2141 46),(R (R Z5386 u86 86) u112 112),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2972,Z6263,Z2972,Z2972⟩⟩,⟨⟨Z267,(R Z4122 u84 84),(R Z7166 u44 44),Z267⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4988,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u46 Z2364 46),(R (R Z5577 u90 90) u112 112),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3154 127),Z6563,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,Z4320,Z7329,Z459⟩,⟨Z1493,(R (R Z5108 u90 90) u106 106),Z1493,Z1493⟩,⟨Z2594,(R Z5850 u106 106),Z2594,Z2594⟩,⟨Z3417,Z6739,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z658 79),(R Z4678 u112 112),(R (R Z7655 u44 44) u92 92),(R u79 Z658 79)⟩,⟨Z1913,(R (R Z5234 u84 84) u90 90),Z1913,Z1913⟩,⟨Z2790,Z6071,Z2790,Z2790⟩,⟨Z3642,Z6882,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7055,(R u1 Z91 1)⟩,⟨Z986,Z4918,Z986,Z986⟩,⟨Z2223,(R (R Z5412 u86 86) u112 112),Z2223,Z2223⟩,⟨(R Z3013 u90 90),Z6319,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z300,(R Z4174 u112 112),Z7193,Z300⟩,⟨Z1292,Z5033,Z1292,Z1292⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3221 94),Z6607,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4393 u90 90) u106 106),Z7397,(R (R Z508 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5165 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z5886,Z2652,Z2652⟩,⟨Z3488,Z6762,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z730 15),(R Z4734 u84 84),(R Z7687 u92 92),(R u15 Z730 15)⟩,⟨(R u46 Z1944 46),(R Z5283 u84 84),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u127 Z2834 127),Z6111,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3683,(R Z6905 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4018,(R Z7102 u44 44),(R u36 Z159 36)⟩,⟨Z1064,(R Z4937 u86 86),Z1064,Z1064⟩,⟨(R (R Z2293 u100 100) u112 112),(R (R Z5490 u106 106) u112 112),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u127 Z3057 127),Z6428,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,(R (R Z4226 u84 84) u106 106),(R Z7230 u92 92),Z354⟩,⟨Z1382,(R Z5053 u112 112),Z1382,Z1382⟩,⟨(R u113 Z2530 113),(R (R Z5798 u106 106) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z6671,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4468,Z7460,(R u79 Z556 79)⟩,⟨(R u36 Z1774 36),Z5192,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z5991,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3525,Z6808,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z759 15),(R Z4771 u84 84),Z7794,(R u15 Z759 15)⟩,⟨(R u104 Z2006 104),(R Z5305 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6160,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3749,Z6943,Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,Z6970,(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R Z4783 u84 84),Z7807,(R u15 Z767 15)⟩,⟨Z2029,(R Z5310 u84 84),Z2029,Z2029⟩,⟨(R u104 Z2891 104),Z6172,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4034 u112 112),(R Z7109 u92 92),(R Z188 u84 84)⟩,⟨Z1082,(R (R Z4945 u86 86) u106 106),Z1082,Z1082⟩,⟨(R u46 Z2302 46),Z5496,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3071,Z6448,Z3071,Z3071⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4241 u84 84),(R Z7237 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5060 u84 84),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2535 113),(R Z5803 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z6683 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z582,Z4510,Z7488,Z582⟩,⟨Z1809,(R (R Z5199 u84 84) u86 86),Z1809,Z1809⟩,⟨(R u49 Z2717 49),Z6000,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,(R Z6819 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7006,(R u65 Z30 65)⟩,⟨Z887,(R Z4823 u90 90),Z887,Z887⟩,⟨Z2105,(R (R Z5339 u86 86) u90 90),Z2105,Z2105⟩,⟨(R u113 Z2946 113),Z6224,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4090,Z7143,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z4965,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u46 Z2353 46),(R Z5558 u90 90),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R (R Z3122 u92 92) u128 128),(R Z6492 u92 92),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4292 u86 86),(R Z7284 u44 44),(R u1 Z426 1)⟩,⟨(R Z1469 u30 30),(R Z5083 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2568 113),Z5835,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,Z6723,Z3372,Z3372⟩⟩,⟨⟨Z618,Z4646,Z7630,Z618⟩,⟨Z1893,(R Z5220 u84 84),Z1893,Z1893⟩,⟨Z2767,Z6040,Z2767,Z2767⟩,⟨Z3594,Z6855,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,Z7038,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z4903,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2146,(R (R Z5393 u86 86) u112 112),Z2146,Z2146⟩,⟨Z2981,(R Z6276 u44 44),Z2981,Z2981⟩⟩,⟨⟨Z272,Z4132,Z7175,Z272⟩,⟨Z1259,Z4996,Z1259,Z1259⟩,⟨(R u46 Z2369 46),(R (R Z5583 u90 90) u112 112),(R u46 Z2369 46),(R u46 Z2369 46)⟩,⟨(R u127 Z3166 127),Z6572,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z478,Z4348,(R Z7340 u92 92),Z478⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5114 u90 90),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2621 113),(R Z5857 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,Z6746,Z3434,Z3434⟩⟩,⟨⟨Z676,Z4704,(R Z7665 u92 92),Z676⟩,⟨Z1923,(R (R Z5243 u84 84) u112 112),Z1923,Z1923⟩,⟨(R Z2802 u86 86),(R Z6084 u44 44),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3651,(R Z6889 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3959 u112 112),Z7067,(R u65 Z117 65)⟩,⟨(R Z995 u24 24),(R Z4924 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2235,(R Z5417 u86 86),Z2235,Z2235⟩,⟨Z3018,Z6339,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4190 u84 84) u86 86),(R Z7215 u92 92),(R u15 Z318 15)⟩,⟨Z1303,(R Z5039 u106 106),Z1303,Z1303⟩,⟨(R u49 Z2511 49),(R Z5688 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3235 63),Z6620,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4420 u90 90),(R Z7426 u92 92),(R u15 Z518 15)⟩,⟨Z1737,(R Z5175 u106 106),Z1737,Z1737⟩,⟨Z2665,Z5959,Z2665,Z2665⟩,⟨Z3496,Z6776,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z736 15),(R Z4747 u112 112),Z7746,(R u15 Z736 15)⟩,⟨Z1957,(R Z5290 u84 84),Z1957,Z1957⟩,⟨(R u127 Z2847 127),Z6131,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,Z6914,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z6976 u92 92),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4787 u86 86),(R Z7835 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2072 104),(R Z5318 u86 86),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u88 Z2898 88),(R Z6188 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4048,(R Z7115 u92 92),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4950 u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2339,(R Z5512 u90 90),Z2339,Z2339⟩,⟨(R Z3092 u44 44),(R Z6459 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4247 u84 84),Z7254,(R u104 Z386 104)⟩,⟨Z1397,(R (R Z5069 u84 84) u112 112),Z1397,Z1397⟩,⟨(R u113 Z2540 113),(R Z5812 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z6703,Z3317,Z3317⟩⟩,⟨⟨(R Z589 u44 44),Z4600,(R Z7575 u92 92),(R Z589 u44 44)⟩,⟨(R Z1815 u100 100),(R (R Z5203 u84 84) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),(R Z6012 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R (R Z6824 u44 44) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7014,Z35⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4869 u106 106),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2125,(R Z5350 u86 86),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6232,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4098,Z7151,(R u65 Z239 65)⟩,⟨Z1171,(R Z4973 u90 90),Z1171,Z1171⟩,⟨(R u46 Z2357 46),(R (R Z5566 u90 90) u106 106),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u63 Z3128 63),Z6540,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4302 u86 86),Z7291,(R u65 Z441 65)⟩,⟨(R u94 Z1479 94),(R Z5087 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2572 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,Z6729,Z3392,Z3392⟩⟩,⟨⟨Z643,(R (R Z4657 u106 106) u112 112),(R Z7644 u92 92),Z643⟩,⟨Z1899,(R (R Z5226 u84 84) u90 90),Z1899,Z1899⟩,⟨Z2774,Z6052,Z2774,Z2774⟩,⟨Z3620,Z6862,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,Z7044,(R u65 Z67 65)⟩,⟨Z973,Z4908,Z973,Z973⟩,⟨Z2156,(R (R Z5400 u86 86) u106 106),Z2156,Z2156⟩,⟨Z2988,Z6288,Z2988,Z2988⟩⟩,⟨⟨Z291,Z4140,(R Z7183 u44 44),Z291⟩,⟨(R Z1282 u90 90),(R Z5022 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2373 46),(R Z5618 u106 106),(R u46 Z2373 46),(R u46 Z2373 46)⟩,⟨Z3188,(R Z6584 u44 44),Z3188,Z3188⟩⟩,⟨⟨Z483,Z4358,Z7356,Z483⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5157,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z5863 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z6751,Z3452,Z3452⟩⟩,⟨⟨(R u94 Z703 94),(R Z4714 u112 112),(R Z7676 u92 92),(R u94 Z703 94)⟩,⟨Z1931,(R (R Z5251 u84 84) u106 106),Z1931,Z1931⟩,⟨Z2806,Z6096,Z2806,Z2806⟩,⟨Z3661,Z6895,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3984 u84 84),Z7076,(R u65 Z128 65)⟩,⟨Z1031,(R (R Z4930 u84 84) u106 106),Z1031,Z1031⟩,⟨Z2240,(R Z5436 u106 106),Z2240,Z2240⟩,⟨(R u63 Z3025 63),Z6347,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4200 u84 84) u90 90),Z7221,(R u79 Z340 79)⟩,⟨Z1341,(R Z5043 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2522 49),(R Z5694 u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3242 63),Z6628,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4440,(R Z7432 u92 92),(R u79 Z539 79)⟩,⟨(R Z1761 u100 100),(R Z5179 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2678,Z5967,Z2678,Z2678⟩,⟨Z3508,Z6783,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z747 79),(R Z4752 u86 86),(R Z7760 u44 44),(R u79 Z747 79)⟩,⟨(R u104 Z1966 104),(R (R Z5295 u84 84) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2855,Z6139,Z2855,Z2855⟩,⟨Z3716,(R Z6920 u92 92),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R Z6981 u92 92),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4797 u86 86),Z7842,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 Z2080 104) u112 112),(R (R Z5327 u86 86) u90 90),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u49 Z2920 49),Z6200,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4060 u86 86),Z7129,(R u1 Z200 1)⟩,⟨Z1129,Z4954,Z1129,Z1129⟩,⟨(R Z2343 u110 110),(R Z5520 u90 90),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3097 u44 44),(R Z6471 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4256 u86 86),Z7262,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1404,(R Z5073 u86 86),Z1404,Z1404⟩,⟨(R u49 Z2544 49),(R Z5818 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,Z6711,Z3322,Z3322⟩⟩,⟨⟨Z595,Z4617,Z7594,Z595⟩,⟨(R u36 Z1828 36),(R (R Z5207 u84 84) u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2739 113),Z6024,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,Z6840,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,Z7026,(R u1 Z39 1)⟩,⟨Z922,(R Z4884 u106 106),Z922,Z922⟩,⟨(R Z2133 u106 106),(R (R Z5383 u86 86) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,Z6255,Z2965,Z2965⟩⟩,⟨⟨Z261,(R Z4108 u112 112),Z7162,Z261⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4979,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u46 Z2361 46),(R (R Z5570 u90 90) u106 106),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3151 127),(R Z6552 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4314 u90 90),(R Z7320 u92 92),(R u65 Z450 65)⟩,⟨(R u94 Z1483 94),(R Z5103 u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2576 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3397,Z6735,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),(R Z4668 u106 106),(R Z7650 u92 92),(R u79 Z648 79)⟩,⟨Z1906,(R (R Z5230 u84 84) u90 90),Z1906,Z1906⟩,⟨Z2779,Z6064,Z2779,Z2779⟩,⟨Z3637,(R Z6876 u44 44),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,Z7050,(R u65 Z71 65)⟩,⟨Z980,Z4915,Z980,Z980⟩,⟨Z2217,(R (R Z5408 u86 86) u112 112),Z2217,Z2217⟩,⟨Z2992,Z6311,Z2992,Z2992⟩⟩,⟨⟨(R Z297 u86 86),Z4168,Z7189,(R Z297 u86 86)⟩,⟨Z1287,Z5028,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5634 u106 106) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,Z6596,Z3208,Z3208⟩⟩,⟨⟨Z496,(R Z4372 u90 90),Z7387,Z496⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5161 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z5869 u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,Z6756,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R (R Z7681 u44 44) u92 92),(R u15 Z726 15)⟩,⟨(R u46 Z1941 46),(R Z5280 u84 84),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u63 Z2815 63),Z6104,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,Z6901,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z146,(R Z3994 u90 90),Z7097,Z146⟩,⟨Z1046,(R Z4934 u84 84),Z1046,Z1046⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z5485,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3050 127),Z6415,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4220 u84 84),Z7226,(R u79 Z346 79)⟩,⟨Z1364,Z5050,Z1364,Z1364⟩,⟨(R u113 Z2527 113),(R Z5792 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z6664,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4454 u112 112),Z7451,(R u79 Z550 79)⟩,⟨(R u36 Z1770 36),(R Z5189 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5981 u92 92),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3517,Z6791,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),(R Z4764 u112 112),Z7768,(R u79 Z753 79)⟩,⟨(R Z2001 u40 40),(R Z5300 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6151 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3745,Z6936,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,Z6998,(R u65 Z26 65)⟩,⟨Z878,(R Z4817 u90 90),Z7852,Z878⟩,⟨Z2084,(R (R (R Z5333 u86 86) u90 90) u106 106),Z2084,Z2084⟩,⟨(R u49 Z2930 49),Z6212,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,Z7135,(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z4960,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u46 Z2349 46),(R (R Z5552 u90 90) u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3111,(R Z6483 u92 92),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z414 1),(R Z4282 u86 86),Z7269,(R u1 Z414 1)⟩,⟨Z1414,(R Z5079 u86 86),Z1414,Z1414⟩,⟨(R u49 Z2548 49),(R Z5828 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z6716,Z3326,Z3326⟩⟩,⟨⟨(R Z613 u80 80),Z4632,Z7611,(R Z613 u80 80)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5214 u84 84),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2750,Z6032,Z2750,Z2750⟩,⟨Z3585,Z6846,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7034,(R u1 Z43 1)⟩,⟨Z940,(R Z4890 u112 112),Z940,Z940⟩,⟨(R u46 Z2142 46),(R Z5387 u86 86),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z2976,Z6264,Z2976,Z2976⟩⟩,⟨⟨Z268,(R Z4125 u86 86),Z7170,Z268⟩,⟨Z1235,Z4989,Z1235,Z1235⟩,⟨(R u46 Z2365 46),(R Z5578 u90 90),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u127 Z3162 127),Z6564,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z471,Z4322,Z7331,Z471⟩,⟨(R Z1499 u95 95),(R Z5110 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2597 49),(R Z5851 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z6740,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z659 79),(R Z4680 u112 112),(R Z7657 u92 92),(R u79 Z659 79)⟩,⟨Z1918,(R Z5238 u84 84),Z1918,Z1918⟩,⟨Z2793,Z6072,Z2793,Z2793⟩,⟨Z3644,Z6883,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R Z7056 u92 92),(R u1 Z92 1)⟩,⟨Z990,Z4920,Z990,Z990⟩,⟨Z2224,(R (R Z5413 u86 86) u112 112),Z2224,Z2224⟩,⟨(R (R Z3014 u90 90) u106 106),Z6320,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4176 u112 112),Z7196,(R u15 Z302 15)⟩,⟨Z1296,Z5034,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5643 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3224 u110 110) u128 128),Z6608,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4404 u90 90),(R Z7411 u92 92),(R (R Z509 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5168 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2656,Z5902,Z2656,Z2656⟩,⟨Z3489,Z6763,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),(R Z4735 u86 86),(R Z7736 u44 44),(R u15 Z731 15)⟩,⟨(R u104 Z1951 104),(R Z5284 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z2837 127),Z6112,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,Z6907,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4022 u106 106),Z7104,(R u36 Z160 36)⟩,⟨(R Z1070 u86 86),(R (R Z4938 u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z5491 u106 106),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3061 127),(R Z6431 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4228 u84 84) u106 106),(R Z7232 u92 92),(R Z374 u24 24)⟩,⟨Z1383,Z5054,Z1383,Z1383⟩,⟨(R u113 Z2531 113),(R Z5799 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6672,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4486 u106 106),Z7477,(R u79 Z557 79)⟩,⟨Z1782,(R (R Z5193 u84 84) u86 86),Z1782,Z1782⟩,⟨Z2700,Z5992,Z2700,Z2700⟩,⟨Z3527,Z6809,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z760 15),(R Z4775 u84 84),Z7795,(R u15 Z760 15)⟩,⟨(R u104 Z2007 104),(R Z5306 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6163,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3756,Z6944,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39711 ok39711)
