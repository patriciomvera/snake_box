import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s29259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 16912449560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192777) (lf 1044940126843371540) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 846774590507466788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 100066832859176) (lf 7583703057) (lf 7583703057)) (node (lf 15034138836) (lf 891817741525762098) (lf 15034138836) (lf 15034138836)) (node (lf 16980599003) (lf 6936777505910978658346) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670547) (lf 16107462768) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772715033) (lf 117659958689846) (lf 31339772715033) (lf 31339772715033)) (node (lf 12987084341976450596896) (lf 1062977062656868447) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056893) (lf 882803388868755506) (lf 1056893) (lf 1056893))) (node (node (lf 6936696433977169445004) (lf 9297996761853464100880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 131956428636256) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 801722102901522452) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391803) (lf 9003074085033454960744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 8855193845887406506012) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 111063492804644) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 1098979471933243428) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 963877534318641198) (lf 10537246853) (lf 10537246853)) (node (lf 3825623077) (lf 11275272232) (lf 3825623077) (lf 3825623077)) (node (lf 138003542139035) (lf 1098983324787834936) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 101160438923312) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 117660831383638) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 12483231802) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 76971182948364) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 882806687403638840) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 9298113855443775946768) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 9298239994716249522262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960491) (lf 8117414150532183326740) (lf 7449960491) (lf 7449960491)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (node (lf 12684976269) (lf 9297996768450533867548) (lf 12684976269) (lf 12684976269)) (node (lf 64327135158341) (lf 105014769352746) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 134148203872292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 12483584058) (lf 1187857) (lf 1187857)) (node (lf 7852236837) (lf 9297996778346138517550) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057693) (lf 1044942872669577284) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 1044942872669356080) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698127515) (lf 9663873040) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1080981565829988424) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 828743699055018004) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 9003056044246666379320) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 1080949679992307736) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 105012755988492) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868458) (lf 945837291111841812) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293521))) (node (node (node (lf 11342585989) (lf 113262784528408) (lf 11342585989) (lf 11342585989)) (node (lf 11142328842871013425166) (lf 8855392004271011168284) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16443416773) (lf 108858027065392) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 7231952430489609371686) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 131952334995528) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 8265096203806836424750) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 990902975072010314) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 1062964968028782640) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 8264898028930557345808) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198940) (lf 138552290541646) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257863) (lf 801722100888240148) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 8707908145663846449220) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 981884780365135896) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 105013292859412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 93461709930532) (lf 16175194343) (lf 16175194343)) (lf 3277149)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 981902372551442456) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716473473078771784) (lf 1098959680724262932) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 111225898279995991730552880) (lf 945853783786012708) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 7717969971) (lf 837761894499958824) (lf 7717969971) (lf 7717969971)) (node (lf 1835222) (lf 1044940128856637490) (lf 1835222) (lf 1835222)) (node (lf 16846250203) (lf 828760191729549360) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747794) (lf 16912769148) (lf 116558702747794) (lf 116558702747794)) (node (lf 991289) (lf 12214796342) (lf 991289) (lf 991289)) (node (lf 843877) (lf 1099008059235991647) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 1098976173398556722) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414155484147122316) (lf 1134986279256653840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940559313576148996) (lf 138554572243056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789388457) (lf 6936804515414115024916) (lf 132506789388457) (lf 132506789388457)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 7600842270470639566876) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 120959097602084) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 1098981670956531748) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 107214598111286) (lf 5301739535) (lf 5301739535)) (node (lf 4094058517) (lf 8265105207707556298792) (lf 4094058517) (lf 4094058517)) (node (lf 8191345281055680184474) (lf 909830485197799484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 1098979471933243440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1261025489527685140) (lf 1080987066810892384) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11585104750433446215706) (lf 9298167921729048674362) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925283) (lf 882782497342357516) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 9002893914660080746552) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 9298239996915272777818) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 7453367392674450538516) (lf 16846266603) (lf 16846266603)) (lf 3424585))) (node (node (node (lf 2617434119) (lf 1080953530431176720) (lf 2617434119) (lf 2617434119)) (node (lf 12617859212) (lf 1080949679992668188) (lf 12617859212) (lf 12617859212)) (node (lf 51132995510293) (lf 882798991828877354) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908754132) (lf 1062977062656868388) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 44532435656717) (lf 1080966176089964602) (lf 44532435656717) (lf 44532435656717)) (node (lf 11363716799950966112292) (lf 95665565270062) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 123709890978005) (lf 1098986069003329604) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513899808129212) (lf 990900775847247920) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 1080943082922508304) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 1080987063388209224) (lf 8389107771) (lf 8389107771)) (node (lf 16443580645) (lf 81369229459476) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 9002893916859104002108) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 11274616856) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 860285394758287372) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177963) (lf 8117513229723985657876) (lf 16175177963) (lf 16175177963)) (lf 3227987))) (node (node (node (lf 11275387012) (lf 123156241842200) (lf 11275387012) (lf 11275387012)) (node (lf 1071961176664260774) (lf 1080949680529866780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 6375997488) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 846767994779959334) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 138549404860488) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8855446057362144362542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 1098989372571549770) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 1062977062656868400) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 95667175669776) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094107697) (lf 131955623329876) (lf 4094107697) (lf 4094107697)) (node (lf 16577781959) (lf 891794094777827348) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 8117513257211776352326) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120685952419553314) (lf 589848) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532684431) (lf 81370236190740) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 101158828245028) (lf 16040943791) (lf 16040943791)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 1080987063388209176) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553901350691461298454544) (lf 6375735332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011731837160) (lf 1098976173398310948) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1206980094170578948) (lf 1135014318951071772) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133602945163411) (lf 927833887450136616) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278171) (lf 860290895269298232) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 945853783786012720) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 1080963974181027894) (lf 8120639513) (lf 8120639513)) (node (lf 106994141370981130044981282) (lf 6789068428839538032652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 9003074055346641010738) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 119856431841296) (lf 221207) (lf 221207)) (node (lf 125358554259650) (lf 8855401038958056620110) (lf 125358554259650) (lf 125358554259650)) (node (lf 128108541542568) (lf 7748461254658811691028) (lf 128108541542568) (lf 128108541542568)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 9297942725255005323292) (lf 12550791339) (lf 12550791339)) (node (lf 133605361344659) (lf 129755190755364) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 1044942872669356068) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 963870386754863158) (lf 11745239183) (lf 11745239183)) (node (lf 7852154901) (lf 9298167911833444024360) (lf 7852154901) (lf 7852154901)) (node (lf 1810525) (lf 891820491177246788) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 1044938474622779440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1261038684137005076) (lf 1135030262339436640) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 138001394393259) (lf 14630469704) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 6936804511016068513804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 1044936275599687736) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 1080943083460100112) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 105013293342740) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 1368199) (lf 107212852920344) (lf 1368199) (lf 1368199)) (node (lf 15839232140) (lf 116558702215196) (lf 15839232140) (lf 15839232140)) (node (lf 14832804051) (lf 1098971775352168490) (lf 14832804051) (lf 14832804051)) (node (lf 8121147507) (lf 828753594659766310) (lf 8121147507) (lf 8121147507))) (node (node (lf 82209907429036952849072140) (lf 1335368) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733455517) (lf 945864779774967878) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056887) (lf 1044946171204288560) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 85771570872336) (lf 33537050976269) (lf 33537050976269)) (node (lf 499741) (lf 1135039055815114824) (lf 499741) (lf 499741)) (node (lf 16443547845) (lf 1098959680723779604) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 1098981670956695612) (lf 3195173) (lf 3195173))) (node (node (lf 15100813457) (lf 1134999473395925016) (lf 15100813457) (lf 15100813457)) (node (lf 1053955576127045770) (lf 891789698409218060) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980517101) (lf 9003056024455457079316) (lf 16980517101) (lf 16980517101)) (lf 3359063))) (node (node (node (lf 2885787659) (lf 13087211544) (lf 2885787659) (lf 2885787659)) (node (lf 3288719401) (lf 783718698971414568) (lf 3288719401) (lf 3288719401)) (node (lf 16577650899) (lf 127550328922160) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710259417144) (lf 1044926379995037734) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161436819) (lf 14228414548) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 9298239972726016966702) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 1044950569250971730) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 7453313365971596410930) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 8855220860888101011472) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441222253261226016) (lf 123159664394326) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1908841) (lf 990873288056373268) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 1044946171204337738) (lf 3391797) (lf 3391797))) (node (node (lf 96218610196615) (lf 131948912115736) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998018190) (lf 882810540257738772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 111055640854564) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 6862945485923151052828) (lf 57728185999397) (lf 57728185999397)) (node (lf 102157552558725185994768402) (lf 107764957872164) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663525096) (lf 909828284765110308) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537246859) (lf 819750800632234030) (lf 10537246859) (lf 10537246859)) (node (lf 1089971177395601554) (lf 1134999473396187176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139091) (lf 105015709139000) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 846777889042399280) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 1135020368882270286) (lf 5838675991) (lf 5838675991)) (node (lf 12416630952) (lf 116560715481146) (lf 12416630952) (lf 12416630952)) (node (lf 1876163) (lf 9002677717688710758412) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 8117414170323392626744) (lf 3195139) (lf 3195139))) (node (node (lf 778263) (lf 138548129792016) (lf 778263) (lf 778263)) (node (lf 1026937276495052932) (lf 1135020364117508174) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 9002839851673342902292) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 15772115115) (lf 837755297430192156) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 860285396503117862) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 1044943972181000228) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222791) (lf 1080963977066709046) (lf 11745222791) (lf 11745222791)) (node (lf 3825508373) (lf 8855256906177794457646) (lf 3825508373) (lf 3825508373)) (node (lf 51133398294557) (lf 107764957970500) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653501) (lf 909834881834975280) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107389979) (lf 138551552344184) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 16912449608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 9002893890470824935436) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 9002956965054864048184) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 819740897712504856) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874309) (lf 127556167467103) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8560181044298291658772) (lf 1941613) (lf 1941613)) (lf 3178833))) (node (node (node (lf 11208417415) (lf 107214866432024) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 131951865233436) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 103360468844592) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 1044926379994775590) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170764) (lf 117658683621448) (lf 87970662170764) (lf 87970662170764)) (node (lf 11437512781245968695334) (lf 11677925422) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 139103322218653) (lf 1062958370959122502) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 129749620490288) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 9297861653864642740240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 119860592590926) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 765693303735009300) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1098986069003206724) (lf 3326245) (lf 3326245))) (node (node (lf 352291) (lf 1080959575597105176) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 1044912086343999500) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 846767993437601828) (lf 7584211023) (lf 7584211023)) (lf 3440987))) (node (node (node (lf 10403029131) (lf 878301993364799516) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 8855220874082240544808) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 860288695843356722) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 882798990016774186) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190542357) (lf 14631067738) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 963870381587365942) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 1044956072647655516) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 9002839868166017318962) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 8855256889685120040976) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 123159932829786) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 6789203541226405904404) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 1099005860212703312) (lf 3424567) (lf 3424567))) (node (node (lf 100617059360903) (lf 14630469656) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523123217) (lf 105013293219860) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695729) (lf 127550328537124) (lf 62129722695729) (lf 62129722695729)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 1008919572671741976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750363153) (lf 1044916484390510612) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279995991999184976) (lf 882803388063301668) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476885643) (lf 13087506460) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 8264961092519480180776) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15034138836) (lf 105015306485810) (lf 15034138836) (lf 15034138836)) (node (lf 16980598971) (lf 9002812842170206535722) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670533) (lf 16107724912) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136281) (lf 119858981978166) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821469) (lf 1099005865245966440) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 9002893911361545863218) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 9664266256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 15033368672) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 8560090972305744085012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440955))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 9297915703657241051164) (lf 15637749927) (lf 15637749927)) (node (lf 133605092925651) (lf 111057050353700) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 103359462211620) (lf 16577896691) (lf 16577896691))) (node (node (lf 702640716170477700) (lf 1008913530592428078) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825623061) (lf 138549740404776) (lf 3825623061) (lf 3825623061)) (node (lf 138003407855819) (lf 1098979471933562936) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 990893079265738800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642887) (lf 1135024766928781398) (lf 14429642887) (lf 14429642887)) (node (lf 11584825526706189451290) (lf 138550948364346) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892515) (lf 1098955282677268492) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 7748515317645549535288) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 8265105194513416765456) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 8855446081551400173658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266859) (lf 8560136008302017871892) (lf 8255266859) (lf 8255266859)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 15906349227) (lf 10469572636) (lf 15906349227) (lf 15906349227)) (node (lf 46734814781461) (lf 93464864096298) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 990907372917112868) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854093) (lf 13087752250) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852236821) (lf 11677532206) (lf 7852236821) (lf 7852236821)) (node (lf 68725718556701) (lf 1062957277017636932) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 1062957271447273520) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 954842291477086224) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 117655797940296) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 846758097832935444) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 7305793462074738245692) (lf 3473693) (lf 3473693))) (node (node (lf 270361) (lf 783718697226534936) (lf 270361) (lf 270361)) (node (lf 12175328513094792527882) (lf 76972189581324) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441399517284) (lf 990873288056635412) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673))) (node (node (node (lf 92368641507460) (lf 117658683621400) (lf 92368641507460) (lf 92368641507460)) (node (lf 131403384971431) (lf 8043744272225569259548) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295802005) (lf 111063492804656) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 7305739406784581795878) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 131954482479176) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 8855392014166615818286) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135028616763703452) (lf 1044946177043005514) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 1098993765584617520) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186389) (lf 8855193839290336739344) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 117661971955796) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 828743699055116308) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 9003056050843736145988) (lf 3424553) (lf 3424553))) (node (node (lf 10773348921001831055364) (lf 1080963973643681816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 81370236092436) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 846770192460890148) (lf 16175194319) (lf 16175194319)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1080981565829988376) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396644407632502259728) (lf 105014500835364) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507192107241) (lf 990889780730806308) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887580933094851559428) (lf 1080953531236483100) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7718002739) (lf 8264979106917989695528) (lf 7718002739) (lf 7718002739)) (node (lf 1835220) (lf 1062954527366152242) (lf 1835220) (lf 1835220)) (node (lf 16846250171) (lf 846774590507466800) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558232961156) (lf 16913031292) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639513) (lf 138550679928886) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 666609713080860684) (lf 876645) (lf 876645)) (node (lf 1056881) (lf 9002956961756329164850) (lf 1056881) (lf 1056881))) (node (node (lf 8117414157133615890572) (lf 113259361976336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 16912449656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582820) (lf 7231952420594004721684) (lf 131957033582820) (lf 131957033582820)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 8264925057125391384604) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 120952655151140) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 891820483057057828) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 12215148598) (lf 5301985295) (lf 5301985295)) (node (lf 7852236851) (lf 8855401018067335692328) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029675162) (lf 945860937725395004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 882808885621522480) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345598996) (lf 1080987068958376032) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648939) (lf 13825065032) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 990868890009862156) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 891813886658396216) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 8855446040869469945872) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 1080987063925211232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726091) (lf 882786896194338836) (lf 15906726091) (lf 15906726091)) (lf 3457353))) (node (node (node (lf 4765048839) (lf 1080971122617221136) (lf 4765048839) (lf 4765048839)) (node (lf 15839232170) (lf 85769960620060) (lf 15839232170) (lf 15839232170)) (node (lf 64327672045589) (lf 1044940128319766570) (lf 64327672045589) (lf 64327672045589)) (node (lf 134706416615636) (lf 1099005860212703268) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 44533509398541) (lf 102265521111098) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716799950966112276) (lf 1135002771931070510) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 139103322218715) (lf 909835989198389318) (lf 139103322218715) (lf 139103322218715)) (node (lf 9335178535360133824700) (lf 1044943972181000240) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 79172890460176) (lf 14698373275) (lf 14698373275)) (node (lf 4094124061) (lf 123153356161096) (lf 4094124061) (lf 4094124061)) (node (lf 15638241477) (lf 945837291111481364) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 891816085681651772) (lf 3440927) (lf 3440927))) (node (node (lf 794657) (lf 1008898681950502936) (lf 794657) (lf 794657)) (node (lf 120410416439435) (lf 860288693293219852) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484331) (lf 9002956945263654748180) (lf 16980484331) (lf 16980484331)) (lf 3277139))) (node (node (node (lf 11275468934) (lf 123158389325848) (lf 11275468934) (lf 11275468934)) (node (lf 1071961176664260750) (lf 9298239962830412316700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 115461539381296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445950943288) (lf 9002857875967457067046) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 138551552344136) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1008901982096457774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 127556167467088) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 1099005860212703280) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730843) (lf 7822203192758487072784) (lf 121508719730843) (lf 121508719730843)) (node (lf 1441184869865881632) (lf 14228062292) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16577781927) (lf 909808493555744788) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 9002956972751445442630) (lf 3359023) (lf 3359023))) (node (node (lf 88859811084653856798556166) (lf 113254932742168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998051014) (lf 860285395295158292) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 103358119936036) (lf 16040911055) (lf 16040911055)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 131949449314328) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 105015306240036) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 846777889042399268) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1206980094371930116) (lf 783718705078321192) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133603213598867) (lf 1008898681950765096) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 846777891391242296) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889492573) (lf 1044932977064558640) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1677910035) (lf 1080977173353726030) (lf 1677910035) (lf 1677910035)) (node (lf 66524279021593) (lf 9298239977124063477814) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 6936642381429482881036) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 7231970454783723536440) (lf 17248952545) (lf 17248952545))) (node (node (lf 221199) (lf 123154966773776) (lf 221199) (lf 221199)) (node (lf 116561454579844) (lf 9298122896727891165262) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957033582760) (lf 8117396136133673811988) (lf 131957033582760) (lf 131957033582760)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 100066027552796) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056162730178) (lf 129749620613156) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 1062957271447273508) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 963877534855512118) (lf 13892722831) (lf 13892722831)) (node (lf 4094107685) (lf 1080956277599633448) (lf 4094107685) (lf 4094107685)) (node (lf 68725987057755) (lf 891820484734795844) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 1062952873400696880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 15033172040) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 7305739392490930634764) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 1062950674377605176) (lf 3522833) (lf 3522833))) (node (node (lf 1564815) (lf 9298239956233342550032) (lf 1564815) (lf 1564815)) (node (lf 44535120453701) (lf 107764958093380) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250187) (lf 891794095449096212) (lf 16846250187) (lf 16846250187)) (lf 3293515))) (node (node (node (lf 1630343) (lf 107214061027352) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 105015306240048) (lf 14295916741) (lf 14295916741)) (node (lf 8121147495) (lf 846767993437683750) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035389090458612408334) (lf 1597512) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 30239992635415) (lf 119858445107246) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 990900776048754758) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 115454224498736) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 8264843985735028801552) (lf 51129237020685) (lf 51129237020685)) (node (lf 1024061) (lf 138546787582024) (lf 1024061) (lf 1024061)) (node (lf 1099008067021611204) (lf 747678905225494548) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227941) (lf 9003002003250161090620) (lf 3227941) (lf 3227941))) (node (node (lf 123156108116112) (lf 95662343831576) (lf 123156108116112) (lf 123156108116112)) (node (lf 1053962173196812426) (lf 909804096918732812) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980484325) (lf 9003074038853966594068) (lf 16980484325) (lf 16980484325)) (lf 3424599))) (node (node (node (lf 5033271307) (lf 138551552344088) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688745) (lf 95668786282536) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134423) (lf 129749620613168) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710125199416) (lf 801734195516145706) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 1135002771931463726) (lf 466999) (lf 466999)) (node (lf 1827035) (lf 1062964968028889170) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 828760193340211250) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638221) (lf 783705508053106704) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 131955757547606) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 1044916484390125588) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 1098989367538090058) (lf 3424565) (lf 3424565))) (node (node (lf 127005338443943) (lf 13825064984) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 882786897200971796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 5369102372) (lf 1974385) (lf 1974385)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 57728186064937) (lf 756690504137375772) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438002440724053245970) (lf 107758515421220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 101160438923300) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 878301994572759086) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376418857106) (lf 113260972589096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439131) (lf 945860937456959544) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 882806686598234160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 116561319755860) (lf 5838921751) (lf 5838921751)) (node (lf 1515688) (lf 117660227125306) (lf 1515688) (lf 1515688)) (node (lf 1876131) (lf 76969035464716) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 8560136028093227171896) (lf 3219847) (lf 3219847))) (node (node (lf 778255) (lf 8265096187314162008080) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 8855419056655101018196) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 7231970434992514236436) (lf 8255283307) (lf 8255283307)) (lf 3260741))) (node (node (node (lf 1220741) (lf 89619861536784) (lf 1220741) (lf 1220741)) (node (lf 15771984011) (lf 102265050841116) (lf 15771984011) (lf 15771984011)) (node (lf 51132995625029) (lf 860288695038050342) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 1098987168514752548) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706439) (lf 100066497855542) (lf 13892706439) (lf 13892706439)) (node (lf 7852204069) (lf 819750797746552878) (lf 7852204069) (lf 7852204069)) (node (lf 68725718605853) (lf 945863680263340100) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 107757508788272) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361555) (lf 702640708586242064) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 113257751363656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 9002956940865608237068) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 8560280143281303289912) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 85766739034136) (lf 2214830097) (lf 2214830097)) (node (lf 1477237857751474246) (lf 134153237332063) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 13429788193594314408036) (lf 9002902902068126203924) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211601))) (node (node (node (lf 13355901063) (lf 13086818328) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 10469965852) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832804037) (lf 107764957872176) (lf 14832804037) (lf 14832804037)) (node (lf 16577880279) (lf 6936777503711955402790) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 117660831105096) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968695318) (lf 138550143057966) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103053717661) (lf 1098987173548294214) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 134148203872304) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 6420223621556246741008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 123159127523406) (lf 16980091067) (lf 16980091067)) (node (lf 6912794663) (lf 6936741465019331723284) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 8117513256112264724548) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 95665565057048) (lf 417827) (lf 417827)) (node (lf 61028331806795) (lf 1062926485121916940) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584210991) (lf 882796790993436708) (lf 7584210991) (lf 7584210991)) (lf 3490139))) (node (node (node (lf 11476770955) (lf 837759151358033948) (lf 11476770955) (lf 11476770955)) (node (lf 3288670225) (lf 783718702192640040) (lf 3288670225) (lf 3288670225)) (node (lf 118211661586583) (lf 860290894866645042) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 891806189405732906) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893637) (lf 14631329882) (lf 1677893637) (lf 1677893637)) (node (lf 3825655849) (lf 1008906378532159542) (lf 3825655849) (lf 3825655849)) (node (lf 70925010313297) (lf 1044956066809110620) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067577) (lf 846774591849726002) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 819734305072136208) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 131956025983066) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 6936777493816350752788) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506487) (lf 8560280157574954451026) (lf 3506487) (lf 3506487))) (node (node (lf 127005875364007) (lf 15033171992) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192783) (lf 945860935041040404) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 129749620228132) (lf 62129722499121) (lf 62129722499121)) (lf 3178857))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 1080977167783411736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843385361) (lf 1062930883168428052) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225898279995991999184944) (lf 891810587452260388) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13624369291) (lf 927831143905607708) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 8855256902879259574312) (lf 1466419) (lf 1466419)) (node (lf 15034138836) (lf 945860937054306354) (lf 15034138836) (lf 15034138836)) (node (lf 16846315739) (lf 6936804527508742930474) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 1335416) (lf 85771907383428) (lf 85771907383428)) (node (lf 466985) (lf 123157516910646) (lf 466985) (lf 466985)) (node (lf 15101304993) (lf 1099005860212703327) (lf 15101304993) (lf 15101304993)) (node (lf 8658034785) (lf 9002902918560800620594) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 1080943082922901520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940565910847266882) (lf 138553498501216) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807751456828358694338600) (lf 8707664924895688933396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 783712101901647900) (lf 15637881001) (lf 15637881001)) (node (lf 118211795902611) (lf 12818448420) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 990895278289027108) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 1080971124630487086) (lf 1171471) (lf 1171471)) (node (lf 7852204083) (lf 8265069178910537269288) (lf 7852204083) (lf 7852204083)) (node (lf 120410684874907) (lf 882810542942093372) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 1044936275599491120) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429905047) (lf 1008926176385433690) (lf 14429905047) (lf 14429905047)) (node (lf 11585104750433446281258) (lf 8043744288718243676218) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1990891) (lf 828739301008605196) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 8117450199120411656248) (lf 3195149) (lf 3195149))) (node (node (lf 1564833) (lf 8855401004873196158992) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 1008926171352268890) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 8707709960891962720276) (lf 7181262891) (lf 7181262891)) (lf 3227975))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 1105927) (lf 1105927)) (node (lf 15906201741) (lf 927827290380369948) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158293) (lf 860288695306485802) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 1098993765584617508) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44531361898509) (lf 1008908582051905594) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852040213) (lf 1008901980485648430) (lf 7852040213) (lf 7852040213)) (node (lf 12839492374438441861204) (lf 1062957271447494724) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 1098986069003108400) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 963849490866044944) (lf 14698111123) (lf 14698111123)) (node (lf 499771) (lf 1080983764853276744) (lf 499771) (lf 499771)) (node (lf 6778560549) (lf 882786895388770324) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 882808886426894396) (lf 3490077) (lf 3490077))) (node (node (lf 6509830169) (lf 819747494782369816) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 105012756086796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441600868452) (lf 1044916484390387732) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162451))) (node (node (node (lf 9664774276) (lf 117660831105048) (lf 9664774276) (lf 9664774276)) (node (lf 131403384971407) (lf 8855419025868775440412) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416725) (lf 111057050353712) (lf 16443416725) (lf 16443416725)) (node (lf 1112522164304265398) (lf 828753596270444582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12013707411) (lf 10939727944) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 8265105211006091182126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232471708) (lf 1044946171204460618) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105583) (lf 1044956066809086000) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 6715398548333900709904) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 119860995244116) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 846758097833033748) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 9002920943954426413126) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 100063611633688) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 860278798225293332) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 93463857414180) (lf 16175194287) (lf 16175194287)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 1008926169741606936) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716465226540187664) (lf 105014769303588) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419347177) (lf 1044932977064558628) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1206973497100812292) (lf 89620667629596) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102816619585683) (lf 837761897721184296) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 1098983324385181746) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 882803388063301680) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 963883580894396494) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825541145) (lf 8855419040162426601526) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 666609713886167052) (lf 876647) (lf 876647)) (node (lf 1056865) (lf 9003001997752602951730) (lf 1056865) (lf 1056865))) (node (node (lf 270359) (lf 116557896908816) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 8265096221399022469198) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 7453313349478921994260) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 8855220867485170778140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 127556167467044) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 107757508788260) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 13087719478) (lf 9731956875) (lf 9731956875)) (node (lf 3422855189) (lf 8855446054063609479208) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029609626) (lf 1044940129527726140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 103359462211632) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1261038683667218452) (lf 123156242038880) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 103916399648923) (lf 14227767368) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 1044912086343614476) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 8117459206319666413624) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 1008885489422041104) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 1135039055815180400) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 7748515297854340235284) (lf 15906726059) (lf 15906726059)) (lf 3162443))) (node (node (node (lf 1171591) (lf 1135014318145765392) (lf 1171591) (lf 1171591)) (node (lf 15839084684) (lf 1134992876326420508) (lf 15839084684) (lf 15839084684)) (node (lf 64327135043605) (lf 1062942977796333610) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908639444) (lf 1099008059235991588) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10035244966473436872716) (lf 1135014320964337722) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11363716799950965997588) (lf 113261375242286) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709890977949) (lf 909835982755938374) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872510601273245884) (lf 1098987168514752560) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8043618171440365453450) (lf 1134986279256260624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 1135030259721961544) (lf 8389107771) (lf 8389107771)) (node (lf 16443613413) (lf 1044916484390027284) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 8560181066288524214332) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 1080956277062172696) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212802) (lf 882810539720867852) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 8560280123490093989908) (lf 139104396091621) (lf 139104396091621)) (lf 3342675))) (node (node (node (lf 11275468932) (lf 131954482479128) (lf 11275468932) (lf 11275468932)) (node (lf 1071961176664227982) (lf 6715398561528040243240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 115455096930352) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 8560172046994641551398) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 13825761358) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 9298167915131978907694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 134153237332048) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 1099008059235991600) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 7895990169053459496976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253529727008) (lf 138552693194836) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15503777959) (lf 81369229557780) (lf 15503777959) (lf 15503777959)) (node (lf 3211569) (lf 9003002008747719229510) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120682653817520134) (lf 119852807815192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999912930287337614) (lf 860288693830090772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 107756703318052) (lf 16040911023) (lf 16040911023)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 1135039055815114776) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033618231379) (lf 105015708942372) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 882806686598234148) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720907) (lf 1080956280485314600) (lf 86321394720907) (lf 86321394720907)) (node (lf 837769598262853778) (lf 1080956277062434856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 882810542673657912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 1062947375842476080) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910023) (lf 113260637388878) (lf 1677910023) (lf 1677910023)) (node (lf 12416630952) (lf 12482838586) (lf 12416630952) (lf 12416630952)) (node (lf 1925349) (lf 7231790286609372577804) (lf 1925349) (lf 1925349)) (node (lf 141304157569248) (lf 7305757431078695960632) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 778267) (lf 131951059927056) (lf 778267) (lf 778267)) (node (lf 125357547602052) (lf 1008919574282502222) (lf 125357547602052) (lf 125357547602052)) (node (lf 131957033566376) (lf 8560117993903508357140) (lf 131957033566376) (lf 131957033566376)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 7822239228152575868956) (lf 15772016811) (lf 15772016811)) (node (lf 8929188018558074372242) (lf 134153237332004) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 1098986069003108388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 1008906383028650038) (lf 11745222795) (lf 11745222795)) (node (lf 4094107669) (lf 9298239969427482083368) (lf 4094107669) (lf 4094107669)) (node (lf 53332555816989) (lf 909834889686761540) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 1098981670956531760) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 131954482544752) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 16107044936) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 8117396131735627300876) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 1098979471933440056) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627507527822) (lf 1134986279257047056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 115461539487826) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 7748524305053594992660) (lf 16846250155) (lf 16846250155)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 100066497314840) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 119857237147676) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 105015708942384) (lf 16443416787) (lf 16443416787)) (node (lf 8121147479) (lf 882796790993518630) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 113260637044808) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258023) (lf 123156980039726) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218709) (lf 1044943978019749958) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 120952453726256) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 8855139796094808195088) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 116562057658446) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 6936723450620822208532) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 9002902928456405270596) (lf 3260709) (lf 3260709))) (node (node (lf 303139) (lf 11677319192) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 945832893937762316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 91262686642212) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490135))) (node (node (node (lf 5033517067) (lf 783712100156727324) (lf 5033517067) (lf 5033517067)) (node (lf 3288719377) (lf 7895990182247599030312) (lf 3288719377) (lf 3288719377)) (node (lf 16577650887) (lf 134153237332016) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 828755793683021866) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 102266795671606) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 8560118010396182773810) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 9297942718657935556624) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 14362280022) (lf 581699) (lf 581699)) (node (lf 66527500738633) (lf 1062930883168043028) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359031) (lf 1044950569250865232) (lf 3359031) (lf 3359031))) (node (node (lf 100616656707719) (lf 14227767320) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412361) (lf 891794096455729172) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 115454224236580) (lf 62129856913489) (lf 62129856913489)) (lf 3228003)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 10920940896786848227366) (lf 92369446043676) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 102158438020455122562727954) (lf 108864469516324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255348851) (lf 1044936275599491108) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940485) (lf 11678277678) (lf 9731940485) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 123156577386536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 1044940129259290680) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 891813885987192880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 1008923977362178134) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 801717702841630732) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 9002857885863061717048) (lf 3285391) (lf 3285391))) (node (node (lf 10551960966120767406094) (lf 8855391997673941401616) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 47834058006599) (lf 981902374564741206) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 7305757411287486660628) (lf 7315742795) (lf 7315742795)) (lf 3293509))) (node (node (node (lf 1613957) (lf 878297594512916496) (lf 1613957) (lf 1613957)) (node (lf 102816082649227) (lf 8264979100320919928860) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 1098983323579875366) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131093) (lf 120952453726244) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892968591) (lf 107214598504502) (lf 13892968591) (lf 13892968591)) (node (lf 7852204053) (lf 102266258800686) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057749) (lf 990899676537126980) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 945863679390810160) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361547) (lf 783705503086870544) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 116556286296136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 81367081975828) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 9003002001051137835064) (lf 3375389) (lf 3375389))) (node (node (lf 270365) (lf 10469212184) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 860268902083624972) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 7748542319452104507412) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244369))) (node (node (node (lf 13356032135) (lf 1335320) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842871013457958) (lf 138548935098396) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16443482325) (lf 107758515421232) (lf 16443482325) (lf 16443482325)) (node (lf 16577880247) (lf 9002812839971183280166) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 123156241842248) (lf 5570207763) (lf 5570207763)) (node (lf 11437512781245968597014) (lf 8265069182209072152622) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1135030266232520916) (lf 1098987168514957382) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974943) (lf 990907372917112880) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 756683907067609104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 131955220676686) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 7231889370199221420052) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 9002956971651933814852) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 100060390408216) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 1098983321835044876) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 91264834125860) (lf 7449731119) (lf 7449731119)) (lf 3195229))) (node (node (node (lf 13624254603) (lf 89620667236380) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 9297942731852075089960) (lf 7583703081) (lf 7583703081)) (node (lf 9076798001593970114710) (lf 882810542271004722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 945849385739485226) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704458261) (lf 15033720928) (lf 5704458261) (lf 5704458261)) (node (lf 3825655833) (lf 100063611781174) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 1062970465587028060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 8117414167024857743410) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730837) (lf 102264245534736) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 14630715482) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 7231925398996240449556) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522871) (lf 9003002015344788996178) (lf 3522871) (lf 3522871))) (node (node (lf 6715398561535624495238) (lf 16107044888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53331750412305) (lf 945837291984273428) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084153425) (lf 134148203610148) (lf 70926084153425) (lf 70926084153425)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3195245) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1135020364117164056) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 1098983322371915796) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991998988336) (lf 97861903990820) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13624500363) (lf 927848736091652124) (lf 13624500363) (lf 13624500363)) (node (lf 3959873587) (lf 819747499211669544) (lf 3959873587) (lf 3959873587)) (node (lf 1753300) (lf 990896933328093234) (lf 1753300) (lf 1753300)) (node (lf 16846315707) (lf 9002857878166480322602) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 1597560) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466969) (lf 131953610063926) (lf 466969) (lf 466969)) (node (lf 1153045214564941984) (lf 1099008064269221996) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056889) (lf 9002920932959310135346) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615939724) (lf 79172890853392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953868501719538221060) (lf 16107110512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404841) (lf 9002812830075578630164) (lf 132506789404841) (lf 132506789404841)) (lf 3375425))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 127555698237606) (lf 95667980976156) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361361107) (lf 115455096930340) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 1044938474622779428) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 1135014320159031342) (lf 3154255887) (lf 3154255887)) (node (lf 4094058533) (lf 8855364989270316662824) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956933029675210) (lf 882808887433527356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 1062950674377408560) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598996) (lf 119859854639194) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11585104750433446281242) (lf 8855446063959214129210) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925315) (lf 846753699786522636) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 8560172056890246201400) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 963849493148254224) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 1080983765390327898) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 9002857866071852417044) (lf 16040960235) (lf 16040960235)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 1008913528579162128) (lf 2617368583) (lf 2617368583)) (node (lf 15906349197) (lf 1008892084880998428) (lf 15906349197) (lf 15906349197)) (node (lf 64327672045637) (lf 882810541734133802) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754148) (lf 1098999263142838308) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 26940249612301) (lf 1008913531397734458) (lf 26940249612301) (lf 26940249612301)) (node (lf 11363464596172407341076) (lf 1080959575597318190) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 12839366271999406669852) (lf 1098986074036666436) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345000124) (lf 108857020432432) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 1008885487810838544) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 119854821228616) (lf 4094124061) (lf 4094124061)) (node (lf 15906709733) (lf 891794094777729044) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 8560172059089269456956) (lf 3522845) (lf 3522845))) (node (node (lf 270353) (lf 92363808899096) (lf 270353) (lf 270353)) (node (lf 99740291233317385788735498) (lf 76972189679628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 1098959680724140052) (lf 139104396091627) (lf 139104396091627)) (lf 3195219))) (node (node (node (lf 92368641507460) (lf 119859854393368) (lf 92368641507460) (lf 92368641507460)) (node (lf 855780147877691534) (lf 8855446047466539712540) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 12818448432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 8560118003799113007142) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 13087211592) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8265123225404600696878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1062960569982378058) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 1098999263142838320) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 783705504831881232) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 123159530176596) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 882786895388868628) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 1098987168514834502) (lf 3195179) (lf 3195179))) (node (node (lf 30239724216359) (lf 12482723864) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717199) (lf 105013292957716) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 97859890708516) (lf 16040943823) (lf 16040943823)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 1080983764853276696) (lf 31339370061863) (lf 31339370061863)) (node (lf 12396716473473078771728) (lf 12818186276) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731837160) (lf 1062947375842476068) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1206980094371930122) (lf 107212853674012) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133603213631667) (lf 11274879016) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 1098976173398679602) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 97861903990832) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 116558702747780) (lf 963883583041880142) (lf 116558702747780) (lf 116558702747780)) (node (lf 8120639529) (lf 8855446061760190873654) (lf 8120639529) (lf 8120639529)) (node (lf 942187) (lf 6567707499954620760076) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 9003056040948131495986) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 117657408552976) (lf 778273) (lf 778273)) (node (lf 125908377182341) (lf 8265105228598277226574) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080992019110461608) (lf 828743700665794580) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 783712105122873372) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 127550328922148) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 945863679390810148) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 927841589735833654) (lf 9731956871) (lf 9731956871)) (node (lf 7852154917) (lf 1008898683561574440) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956382669815962) (lf 1098981670956818492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 990895278289027120) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1261038684137005078) (lf 123158389522528) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 138001394393267) (lf 14362001480) (lf 138001394393267) (lf 138001394393267)) (node (lf 1597603) (lf 9002812825677532119052) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 8560181064089500958776) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 9298167898639304491024) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 105012756471820) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 8117450179329202356244) (lf 16040943819) (lf 16040943819)) (lf 3195211))) (node (node (node (lf 1237127) (lf 89620666875928) (lf 1237127) (lf 1237127)) (node (lf 129754989936780) (lf 113260167282716) (lf 129754989936780) (lf 129754989936780)) (node (lf 12544308438262509879364) (lf 1098983323848310826) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 801731996492890150) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 589859) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 139103053766869) (lf 945864786217418822) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 111056043720752) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 131949449314376) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 1062930883167944724) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 1044938474622943292) (lf 3178789) (lf 3178789))) (node (node (lf 15100813469) (lf 92367030124568) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 882782499154460684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177957) (lf 9003001981259928535060) (lf 16175177957) (lf 16175177957)) (lf 3490133))) (node (node (node (lf 1138699) (lf 10939727896) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 6862972514117985091624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 127556167467056) (lf 14430134471) (lf 14430134471)) (node (lf 13872496543863466164280) (lf 8560181054193896308774) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 13826023502) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1080959576134516782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 990907373118521426) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 6936804531906789441586) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638229) (lf 8264925050528321617936) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441222253529661472) (lf 119861129461846) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 9076870068535266164902) (lf 945837291111579668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244337) (lf 9003056051943247773766) (lf 3244337) (lf 3244337))) (node (node (lf 100617059377319) (lf 123151745351704) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998050958) (lf 860290892853379092) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 108856349163556) (lf 16040714415) (lf 16040714415)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 6420223628153316507676) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020456222141603906) (lf 105015977410596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 891813885987192868) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940491) (lf 1135014319756378152) (lf 9731940491) (lf 9731940491)) (node (lf 1089973376620322978) (lf 92367030386728) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733439179) (lf 891813887665029176) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 1098976173398310960) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 1135020366734786638) (lf 3691192343) (lf 3691192343)) (node (lf 1515702) (lf 1135009369000837178) (lf 1515702) (lf 1515702)) (node (lf 1990885) (lf 7748299120674179547148) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 846777890384609336) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 9664659472) (lf 188431) (lf 188431)) (node (lf 1026937276495052932) (lf 9298167932724164952142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 8707691946493453205524) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 8855256896282189807644) (lf 12550758539) (lf 12550758539)) (node (lf 8929206032956583854226) (lf 134148203995172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 108857020432420) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 7852236857) (lf 100067235512366) (lf 7852236857) (lf 7852236857)) (node (lf 68725718605909) (lf 909834883244310596) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 891820483057057840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107144219) (lf 1135039060579942512) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 983112) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 7748515293456293724172) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 8117513249515194957880) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 783712100156669976) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 120959097626716) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 8117459186528457113620) (lf 15772246187) (lf 15772246187)) (lf 3490127))) (node (node (node (lf 13355835527) (lf 107214597963800) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 123155772080156) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916693) (lf 105015977410608) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 91264834207782) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 113262784528456) (lf 10805715085) (lf 10805715085)) (node (lf 11437233557518980268054) (lf 131953073193006) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 123709890928797) (lf 1044943972181205062) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007727) (lf 127550328799280) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 702640714760290320) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107741) (lf 117661569302606) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 9002758786880050085908) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 9002920942854914785348) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 1008901980485435416) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1044940126306500620) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 828753594659684388) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 9597722763) (lf 783712101566103580) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 8264925063722461151272) (lf 7583703087) (lf 7583703087)) (node (lf 14430036119) (lf 134148203995184) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 846770192460939306) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946361877) (lf 14362894422) (lf 1946361877) (lf 1946361877)) (node (lf 3825655833) (lf 12214403126) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 1098993765584724050) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 8707691962986127622194) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719763613) (lf 100065222246416) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 138552827412566) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 1098959680723877908) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408183) (lf 1098999263142838352) (lf 3408183) (lf 3408183))) (node (node (lf 127005875314855) (lf 14362001432) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434569) (lf 909808494965243924) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 120952453464100) (lf 62129722695761) (lf 62129722695761)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 8264898035527627112476) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020456222074355730) (lf 108858027065380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 1062950674377408548) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 13087653934) (lf 10537279629) (lf 10537279629)) (node (lf 4094107699) (lf 131952670539816) (lf 4094107699) (lf 4094107699)) (node (lf 121510733373595) (lf 1062954527768805432) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 909828284765110320) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 1080981571400237142) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 131953878499386) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 882782497342259212) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 7305793459875714990136) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 954842293893496848) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 9298140915524447191126) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 846758099175309332) (lf 7315742763) (lf 7315742763)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 837759150552727568) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 8855274910680699322396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 1098969576328912934) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 127550328799268) (lf 8389566549) (lf 8389566549))) (node (node (lf 7600842263877932630150) (lf 1135014320695902262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4093943829) (lf 8855274920576303972398) (lf 4093943829) (lf 4093943829)) (node (lf 53332555767837) (lf 1044942878508122180) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 990899676335603760) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 819734300642705424) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 1135023662652096584) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 801722100888141844) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 8707908139066776682552) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 1008892084880637976) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 666609717040283660) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639371844329750628) (lf 9002920916466635718676) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3260753))) (node (node (node (lf 11342585991) (lf 1597464) (lf 11342585991) (lf 11342585991)) (node (lf 11142328842871013457934) (lf 8855364982673246896156) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14832803989) (lf 108864469516336) (lf 14832803989) (lf 14832803989)) (node (lf 16577781975) (lf 6936804525309719674918) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 123158389325896) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 8855364992568851546158) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 945866978798223434) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14093889000144529899614) (lf 1044950569250865200) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 85837127663781805736230924) (lf 92368640737296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 13825409102) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 9002776801278559600660) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 9003002007648207601732) (lf 3227943) (lf 3227943))) (node (node (lf 1400995) (lf 12214255640) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 1098955282677751820) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 1044926379994693668) (lf 16175194347) (lf 16175194347)) (lf 3244381))) (node (node (node (lf 11476787339) (lf 107212853280796) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 819747495990444072) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101255893) (lf 882803389875388466) (lf 15101255893) (lf 15101255893)) (node (lf 16980599019) (lf 1062942977795948586) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704491029) (lf 15033983072) (lf 5704491029) (lf 5704491029)) (node (lf 8120639543) (lf 116560447045686) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095471648) (lf 1098999263142862940) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 9002857882564526833714) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730829) (lf 8264979093723850162192) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 138553095848026) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 7305712375291212873748) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 9003056064037875679324) (lf 3359035) (lf 3359035))) (node (node (lf 8486322024707362447522) (lf 983064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843434513) (lf 990873288258060308) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084153393) (lf 828760191729549348) (lf 70926084153393) (lf 70926084153393)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p29259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412a80cc56d2031401e3869006a02b0dfc80a500d86fe40327ecc3731fb140461bf9010874b0dd41d2439586f60e52805c4f32015043e1b3810ea0f701047df476980861da2134c36704d109be1b3826e87e713dc1f944a789e6129a1c9c37b07250e461bd839087ab0dfc1ea43cf86fe0f3a1e6c37f07993ebe0f08fae87db13dc1f643eb89ee0faa1f8c4f707e10ba61b282e885db0d9417642ef86ca0bba219c38108650d061b1834086770d8c19d433986c60ce2101c1dd040508160ee8204852b078414a429983c20a620fec1dd03f90ec61be83b088fb13d423e42e786ca0b9a175c36505d50a760f0829c852f078414b429b83c20a6a11fc1df047d0ebe1be83ae87570df41d543ad86fa0eb21e8c37f07a10f4e1bf83d2886f0e0421b44af89e612ba255c4f3095512a627984a8895b13cc2564fa786fe3e9a283c4f10a0d3fee0f08ffa9fbf0d947ef507980821eca83bc5490c8d41d62f28616a0e71fa439cc81f0e7141c66fe86951bed41be073810c8937126c0da506d8a3e191a3b1c81f0ec51f563f787d48ef3207c3bc405580aa06d2835c231067141a609f8180a0cf117c03643998a9e0e62832c5c70b9a14c2831c14902113e7e05c80b500510e2e1b9838a9d5f13a438684fc9a5735c475781511a5529fe0a38f9e93bb27744e382fd14fd277618689dca0c30d9c058810ea0bf04d40ad505d888a3d6a82dc0ad036941662a385908e8f1e4c3a34a8783962a1a24ac1390cf6105424a50578d060cea280c4e90a0141562b18590a0a717842ef8530a0a31fa440ec81f10392716187831105fe27124e7cdcf1ebe110c7be42fb939e0bea827c13d01320602826c70f0ba21b12771cec51aee110c7714a8789d21c3427e900906dd27961bf85b70a610cf61b1833c939f0c3417e8a8685f7279417d89cea097039c21b504980a2080a2b5c56b0ace1bda21ac38101ce10d2823c68306793ff63878ffca08b0e0421a49dd85f62772821c03b00d14106176812100d140fe1be8561075d40f67aa8f5707b23d620ffc1dd0ac607fa81dc0a704c10cfe1b1833ea0730d8c341833ea06f04fc0c350358df618ec34f5033839a027c06c426d86ce09b22c2c5390b0908ae0ec8071045540c613485e98bda17a4298438786e60e1a817c1d900e208ba816cb7b171212cc5c0502b806240a629e838c8f3b1f8c3ce50278d7e409622e86489f6715b47d9502381fe056a0fdc6ed0dd61ba40fd82ef035e09ba12fc5db04f2029c12f50218162036280fc70106d91b3604f80990d9a0154014501d86e614f41c4501b80ea08b280cc2df1f65405e0148fb905220baa80ac141027a0f3a809c4f51f7600a409d81b48ed720cc3b5473f905a1cfa33ec67f0cfa14c2100c1dd0401404603e83d09f6707747d9500f8d02134c36443ef89ee02f41f7500d80fa0f4a805c685084e12aa804c78f0fdb1fbc3f6500783960dc2802c03f20073f2401450018cf604e41934fff86c61a2c7fec5df0ded0e5602183949ff718cc07882988317188c32541898312067c0c543a58ab6012c1d24ff98106148c290851d047e050c0144ff78bca18527fac70f0d853fce2e08ff190121d4a7f7c7d110661cd27f6c5190a2a0f4a7f5c7170f293fa610b8fa09fcf16742df4fe58b3e16fa7f1c3890b863f863cc8809903220227edc14f020d1d967ed87649fbf198c09282ea9fbb3e842bd85be8f5b1eb47edc8250f29078e01881d90a8a078a7ecc541006a11341c64fd78c1a182c37b4fd5823219547e9c12f1fa319c47e7c73b0fde20827e6c5e30c293f2e0d181a104da1bbc176410f8bca09b2084c681095501b60878011021101ae036800d00d517161bf8fca8b83171428585c08c333f2408246138c261b9430c4fcb8b6e021c1e84fc981c603840da43ef8bde0fba7e3c3670bde09b2135c36704d53e1e27b85ef07e51b360b0816d013206d40708f868d971b2c37086cc9f0f0774051802902c205b47c34fab83c23eaa7e2c4f707dd3f0e3b087a78fc61e9a3d0c8250f591c5e38b87a0800b0014000855903d51ff641287648f971e8c3d7471d8e3a1f2a38dc71b0ff91e8e38d87a28ed30dec23183928e431c843b448058f5a2094402475d904e1d723d9c37b0a960e52133c36704cd1c8639087b29f831d744138766872f0dec1cb475b904a1d6a7dfc37b07293ef6073845702191cbe3f588130e5d3eee08f812300513ee6090811d00513ede053827501a53ed630a85470c2d3ece02e82029f631dfc41988289f5f039414c464d80be018401446498c9a145c3244fad86120bcc18389e49e7f18042fd8f3e9f57039431482989f5306840d381869f4f04f40a083d29f4b068c0d481869f470b7c18b4fa183aa078a7c9c1dd0a3e0a3c102484b9f2e3e4c4258e2905423bfa7cfc6e70dc208dc19f4f979f2e0adc14f82b31c213e567ca82b7056637f27cec8fb082a23da452c6e70dc204fc19e484b854a0aec700483d907a229413a884a9f3737ac1578e8a9f273e5c7c94f9981ca00a4295829a9f2f3e5c15582c11bfd3e5e71082a71df13e566f482c11d513e4e7098eef055e3c727c6cf8d1f1e3e46599840713053e3e20083f716b53e365c0899508062cd27c5c307061221c241ec277050220f27c4c0551f0f01640da497384ee0a044b94f85807e04327c1c1cb06d9) (ReplayFast.packedGroup 6 0x77c8024a5f88020fd452f518f87f629228bbc30322ed0b7618181170cae0b728c6c6790bb21fd28c5c12508f946260e2812ea30f19543365177822e45da09dc13b030103be07780eb036946162bd83baa30710842445181807a01a28bfca01098226f28bec03b020d45ee08b8119160145e6007801700d145de38290d5838a43528bac1c306a61c04183836ca2e70d8c09f81b4a2e31334283516f827e0cfa345c6e10d0e1a2c7da8530a1ff3e4c87f516d8bde02f41f85141823645028b5d14b109545a619487810f11424e0e59092a2cf04fc82351658c52192a882c4d9039e40da2cac1370972408a2c9c5930a2616523a0c13f220907e605c81f904d9030e09a81bb0e8205640619163a2c61d223a0c74122c71ce409351618a9a191a8afc6eb0955450e2f79142a2bb099c0d782eea2b70914840515982b6455e0c88126a2ab2e0c2608a5aa2a700ec03251518dde09b28a7c11d05cd1ed63da87eaa29b0a1c800514b81ca0a528a4d07d20621a7a18cc26d03e207e418c51479f3e09b28a2c38106fe12a2052c5d70149450e05e826ca283196416d513f80320412845d08b02b144f64168530a277046c32c9016a27305140da5137895a44d60d48fc4a2571b8c372912aa077176c0f2903aa17704d433c90bb02b944ce3a3869ea26308cc135512f83ca08a4134512d835212b217ac1ef04d2099c37782f4a25707bc13682f5835e0bb20f3c1e705ea3942894c231210302f484051278e561e7a892c71b0f2d448e2f2826b1fef09147fb5121839e436a88fc041073143c61b190f0a23b00ec80d8028a1ef174487b511b807a0e4a88cc7390f160dc288bc05b08ee15a41d851158ba21852889c0e50215444628a85250c95442611b9108a21f0dbc0ae910d8e8a1e3a854c7112151442e38785d11fed44261468028a20f04ec09e864ca20b08c481c50138136404a86ec13521b9440e09d813d005143761a790dca203045c09750ff85ca0a6287ec13b02020612839c50120e604c287dc6e30dd21b2287cc71121ef1a0c36450f581ce115c08550f38cb61bda878c687067a18b631686f6a1df1c6c3a850e1827e4382876c05300c943ae345833ea1d31a0426586c89ffb029c2ed8ffca1cf08c485f81a92071439609a834702b9438e1aa870106dd0346053827501a113fe26086ff09fd438611890dfa17e1bac19f50dd8cf20ca286dc7130a0d43661b786a1213f203c3c447ab8f561faa0c9c1ef05da06bc08740a5814a064c84f50d7839243562809073025d434e0208392a1a31d643cf50cf86da4336844812ea1973ee417650c981560f82863c68d095d43162e78530a187027404b8028a17b176c13b90bca18302c485fc23104d542f684e88170c0d42ee35087478e8e20ba85cc1390cf60ca285bc111036942d614682e6a16708fc12650b1816240ca857c051040142b62b18200a157153c1c850a9839e1364283507f8bc602cc30b8fb520fe0fc2853c141095942962b683b0a1473fc42e150a181f2056a84fc329045209aa84ec1bd2131426e3c787ed0a014266385836ea12f1cc43c75095816209aa849c70d06dd42460a98d72a11f02c4841508d8a92164240bc791102d422e39f8736a1131cec3c75087a036019a40ac7ed10291cce39980d2a10b02c411890838bca09aa840c5ef04d541fe2b08590a0d7152c1c850418e3a1e6a818c80f0fcd40a63c787ed1d5d406e026804f0369002e005874a8b1b151c2c65017833a1fda7fec0d10c0e1cce39988169fd3178c1f84fe38bc6183a7e5c5e30c2d3ede260907c9f3311046b349c5816a099a41cc5e504d120de3bf8326906b03c4319829a9067003400c810c9063203c35246cd807e1b32416c365202d20ae1b98fe2904f0d94820482586ce40c227ec70509f9207e0f08f9890330d8c835449589d6125233fc67f1ff90bee4e282fa90270dcc81447ef8b4a406a3f1c1a51f951f6e29d8fe8845f0764117422d83b208b21e3c377078d1e4e0e38fb689ff13a427f439f86ea0e7a0f6c1d703d907a60eb81e883d7075c0f543c386ee0f0a1c4c37307110e161b98384871b0dcc1c6441b86f2106a1d0c37507410e8e1ba83a2882f0de420b441f86f2107a20cc37908310f7e27783de8f231e4c3c8477d8f261df2399c7930e6506763f7819c8f9f1fbc3e747458fde1d123dbc7ef0f6d1e163f787da8e631fbc398473b8fde1cea3acc7850eb11cae3c2872a80171f8c00547c18fc61f02394c7e30e51204640988108f6b204c3da47ab90261eaa3b9c81f0ee51f4e40f87d28f53207c3d4480f905a20aa3c0c82d0f011dc641687708feb20cc3fa471f90661c7a3ebc8330fad1f4641987d08eff20cc3bf477590661dd23f0c80f0fc11f7e40c87de8f7b20643de47b190321ec23b7c8190edd1c9e40c87268f77209c3dd476d904e1db23f9c8250fe51f1641287c48dbf20e436f47f9906a1b7a3fbc8370dbd1fd641886de8a231fd428847f38fe614423a6c7f90a211d2e3fb8510833b1d340ce47498e96067238fc7490339002e38f800a8e331c64005446b89da11aa236c4ed08d90f8627783e087830ddc1e043c586ee0f121dfc377077d10761bc841ca0fb13a427e439986f60e62831c4f320c53abe0e58eaea0af0d8c82b410989e60422824c1dd209127960ef89e4a08f0d8c823504b8702)) (q (ReplayFast.packedGroup 6 0x16f45e0c2a718f92aee15382bf17d5170e2cf85c2901b1e44411474d8e0e0dc214fc5bd0e9a304c5e081db05a20d941b3829f182e09046068c0f04aa0c2455d474b8ac2477a2decbdd189e2f0460c836306ca0d9c14a914b052e007c5f0851f0c36149428b8629047e30d46068cc70e960d840bf82470b7a30a434a8c308e9730d460c8be10d2216f61238c310b3e341c1b981db03ae20343a585bd0ab217cc2c58c2c9a0f1e747ec4cc7986a2f841618c16993f1d6c0f54c4f97ba313c2a08c18989f2f741b1836523a230d25eec28517ba15142a18cc697bb313c5ee8c9f23960b1468351fb807247a28f7c011003e028a683c36306ca0ae46834fe1871a3f842df4c9f86c60d946008297193e145c28f8bed044a164264fc36306ca47441788c9f180d47561b1809f06c1341e8e88ca099d30d8c1b291d0989f0d8c1b2914a97f70d8c1b38c2097bb0d8c1b2914b23de47541b1836517ba2fec627844123a2301a627c037189e0e2c3cf87590fb62f9a627c3b917f12f768f7803703b615648ea836306ca0d9c1628295052e036c00f861b0a4a18a411f8bdd189e33d42218ce90fb631d2674c37303b6075c3a787c50fe610742cf85a5091a341c8f58ce8a3df0a141b183652296331c1628bf0a3833fc42df4fdd8aae17dc7ee4ceb8aae33aa7eec3b70b0533ae1db8cdb8c02160a66ac5570b05333e02891528e471c8c3d083c28f971f2c1e14ccb8c4e411264fc2bb058a2fb2642c6150b152f961b183671915076e5f28c8503b532460388073188e481465a4c8b84a209242d6823e990b0d941b3822303fd32063d3874a83b747fc0ed8c45988a14ec29c8c18988b32fc2a28c2c83b747fc0ed8be4983b14742ea4bcb8e3616023ffcfcf02550a2e2a686bb0c89076e14581da8ccf1aec81245858a4a191a145cccf0b0a30641458c7c8b0b47bc2c28c1d199e304c61683b50cce1d368e58c148ccf0d8c15282a3053e30d45f08c170d7a0d840a7817904862f0460680310712449c61d4585806e161433382a705421d343ff8c851902090c1238fa10eae1ca41b18361029e472c6228c3b1795321635e8c81a39632423ffcca1043e07f2333cccf23de323464f8c890e9a00dc7d083b50a9a1d5c3ce838b0872192c32486270d76321421d8c868b0b00dc66791ef055e0aec63c8c8119120ed40fe82071f421d5c3a8879d0e360e2c31e858483fb0d9418a41db83b6333c3ff81fd23f630b20fed1ef03fa307461883b50ccd07f666791ef06ca0d9c15780371902322c1da81fc8fff30641578c7c8ccf1bd437391c1043e18446078c150bf2199c5a741db83b61ffc66591ef06ca0d9c64f8cc7199e304c645803703fb01440fe82071f42081c2ab87510e36160c2fc8c52999f0d8c1b28367052e0a5428f80190409327e1b18365193d331e1b18365198d332e1b183651996331e66391d118f9332e8f7836306ca0ed464fcc8123a2336a3ffc36306ca340c8e88c8883b7076c65f87ff1859308603d823e8fff00dc8e082071f421d5c3ce838923de33541d98cea8a2301c404641db8ffe076c145d1c1043e0a261508c9483b7076c8e0821f0542327a0edc289051648140ed859f2382087c1508c4483b7076c30d86210a210a2e01b828b23de332c8e083b5040e4802288c5110e9b081c8e04511806e0a2c8f7836506ce014410285131f421d5c3a987510f3a202438d85110bf2317c1da83888a23160c2de83b50d22336c66784550c89076e01b83730516076c3a687592382081c7d04289806e0dcc14581db0b3a0a243a5874d0a221e743ac88091fba0e22145c36506ce15548fe428986c60d94145828915e91ffe8f78c19183a30c41da91c10aae081c60785f90b061ffc404920b1fce3082905d2051fca3032904d0d10711481e2fb8b34a40b0d8c1b392038b6e021c11f52019f421d44631871b0bf2160a8ffcbe523860d9c1b2851323fb014410251fb855e32228fcc59f0fe547de4b48277132924fe17f893ea3eb18843f951f388b6141a8f8c6ed0356114c22d84aaa3df0d941b391ed8ada017410251eb8b5640328f4c06523cf005c05151e580e61d5c3948090a3c7155c1cf51e1892e40328efc46f23bb014c1d851db80ea16941e251d98aa20e428ebc6270c8947561b1836501e218cc14e51d38b561752605c54b23852f965f28c0aa3a318a414b4c3b80e2024261cc01f02151c9e393875297cb2f9461c82a1239630ea8e7c5490c95473601d91c4a3970d9418b4f8582f63e128e4c6c106c116161da85570b0910d62378434a38f188406f841aa38b039c0854c3d8aa211841c84be586c60d9414b914b0c522f941628c3ca38700f47df51c186ca0d9c8dfc05103f946f61a9901ea37719e43fa51b98692046c32c828705e60b6c80f91b78eea1e1a868d0d11f4146d628f83af085d46ce0ef81dd04d110be217847c8c5b18c431651b18cae0a1c17c82d8a35f19e435051ad9b1e3cd41628e1aa26300a47cf9130a357154483d51a98e26469e0e88506a34b190432185e8a34709ac136823503e614c28d0c5db080a09e4304519f8b5a17528cec6e30dde18428cdc655023211b28ccc14b0d1a12aa8a4c6ff2291465e05680af0051425e84b8370a0730d6c81c51958cc20bba8c9c1c9080614028c8c7810ff142ee1a790ba8e8720443a1500580f6) (ReplayFast.packedGroup 6 0x49417652f388be05f264fcc9f0e9d4bc600c8064a41300dc904472f8392140439780cea417156c90552ef85320cf2976c17f24b14bae07692cca5d306f41aa901ea5cf00bc3938510a5cb00bc04787278e4e3e82093c0f7024d4b8e0198fa0826319cc410873b025b04c40c6812c89ff06ec26084ff0fd21f9c39c873f22b14b861d780b904cd4b7e96b805d0bde49c296ec9e906222cda867c5150a26408486752db89161224228847ca563050c3264f3f822e38ea6ffcdff056235026efc21b041e377a4bdc7071c7524fe4bd830b127d25ee4bd82f71295278e79f830b05f2278a79fcb1105ee284a799cf3f1e6617e479850cfa562036271dc1c3219d381622d83929a8f38ec6a382b11c094b66027847ca5af0174100524fa49e2a527e8c6571fa24a3a8dbc707038646da96ac1c3243d4aae37586e525554b4e31d9186a5a31ed428052cf80b611dc1d852cd865a0a6a965c0fd0c7a0b32964c6fb0c7619b2963c1c307ea4ab2962c051009e0bba961c705038a14027e0cfc103d54b0622d90d2a57f074c0da529b801e4a6a8dbc2dd236e0db295ec45318611eae3d58500a0a31c14828521f86da487c3c552bb83864ab295cc0e903694ade1ce846ca56b06440ac52b383964ab2958c0b30be14abe75790091f054ab6386909b1f054aae26a86c2a0a3414428052a983de0bb2953c7291a0d4a9622e848a8127195c338408f8126000c04752a380a640fa3f5c0b104cd180e3f588110c054a86184830714254a7e31d8b86a53b18ec1848f1c84c7098c2f8529b802e019294cc1cd03014a5e14682eea52b014c1d75125a24a0e22415c59d10554a4e3fa881b0cd91b360ee86cca26346cc89851a38bd2468a839c1c520e51a2e375868a863302e418c4ffd84f23ff2416c52b105920ae29e882aa52300bc7ee50ff80b243fa947c1c1220142f638590bca1af100c86b52758aba49d2934c02f1f41492e018838c98f714d463d50e186b24382068c1c701a113f627484fca2e31514925505584464152871c12124d121963318864885f196c217443588ae10d23a0c35b0e8140ae0e791708fdf06f487144ff837e13fa1b9c373205507660ec87ee9f071c347c14fe981663fa2946c19f03520362715c3b7077238aa038c0710b3e08b2945c49707a504367e4810ca51300ec085528780a6410a82ac54920a94a162ae855f0ded4a062689280a507195c16d5281884249fe0a084aaa4fb00f403243018602462293dc6ef0dd618d482952798a4214642c543ad80b60eb293bc1a70342060a8dac019023e46d293ac5a70a8e14c2939c22500d549c62b283aea4df015c0da526da4da264c1fc8b5aa4db100c1fa898aa4d749ac2018401132949ae4c98405170149a60fa82ec9ef3073405781b49c6f0ed41dc8e369edf3dbc1da83b31ef13dbe7b783b91ecd499e2ac81eaa4cb381c72082b11a91498e93182ad058a3c22931cdc7055e36026bfcd7f055e0ab46dd4d7f9afe0b147825261a4c23c3c1628d82a4c30abc1568dd0a4bf18b414d44f789ee02cc0da518b838604aa432c4552315218e43188650a611f7e0de81c7038624ea3e4c7df0f913dde14382ca8b6f16dc04384d307a5370e6e18e3d058a3dda92ec5e70a61496e3758fc4a4b31b9437586c2a27313cc89c525783a20362872c1bd21c949563829186a4a70f645ae52518c52191a3d3c7a70ead493e55683f5154d49360bc810499b714ec10b8cdaa49700dc1c4417d82fa01b2924c717074947e60ec853523f1491e18392458256490e844836ca483007c086523f81ca041291ec02f0fb548ee1ec922ea47314ec7d0502983961c348148370a24f449c1c4523780a201a291ac043073148ce314923181ca0a6a7d5c2df1f5548be025855b07452fae5f5836ca0a341443384fd58fa61d22189c3131fa90f162ce87c90e3a1ec43cd83c50006204a916c17f0d8948ae27a84f7241948a62a7907aa44f153c912c45b0721488e314829aa4430fec4fe521f903a19c290ec80f0d39486e01b90d1071948661778316a42f010c231810aa42b0d7c3644815902a18228c8c67b23224532909c1cb0e1a19dc2598353237a427c34f521184aa07aa278c4f109ea1222907c5ab0799483602983aca19b04643838311219a0dc286cc7010cee43628c7c59d1fc314f47f050a583ba089a52fc05d2149291652f918f148944968928582a417012c0f552018d02129a8ffc65f0a6147f62d583d0a21f147410051058b6e0f4a7eec5351fba43be8778fa0a05f0d7c1284d0780e60232663c141095d321e1578d8498f716742fb85be98f30cac14d4c4f8d2a13121e1c0730b3a0f0a61ac59f205d1c663ae8718801701cc2ce800a9863198c8c54c2986ba44123afc1eb05061dbc3af4c1784123e82606c49720952fc63838bc986da2ef6406866c9577206c3384315853e16f418a8c7d055a2fc218acabb053e16f418a8bc9055a2ef25f7d0e317d71c7c3c34315862a30345f58449089a321c5f78c8c982711bc1f84c0d855a472c1508bec97c306f488743158a8a00dc6068beb071a1e7c3ac831481bf037c5f043158a8a00dc1b28fa10542081c18a8bec981b0ab42a2803706ca0e343cf87591f420ae4103831518f12fbe1b1817f0d7e0d825f0c62108392aee14f85bd157631ec1568bee95770a7c2de8aba97bb))) (q (q (ReplayFast.packedGroup 6 0x4c7450a42d7822e0b5a51cc34914714fae13b8ad8a7d309dc5764b139a9e0ac47074b0fa2124f249e84a37962628dc98e8b0ea7cf18a414c53e586fe4d8c9f1c0b307d9487e383921ea7c31bac120833d27a14f7e1ac9230a7bb3de408252d58e0e4b5202cc0591efd4f6e18587e6a7b32e242608a58a7af10049eac27715a94f4e18b90a4a7a316c411f53cf8a924d5a9e4c01f0535284e9e48a12a767144c9d953cd84ee2ada9e5c467090d4f2613b89da93a709dc4e953c786120c1c4ff49b7837a070c4e08277136d45063779140a27b27f413b89d4942344f4508514188fa45041c0925ca78b1dc43c4513d84ee275a57cc119022e2be2487d0e3105922ce7d68f8b21c644f23c1c9e713be27e44fb900102361e0a443c85f120e070c45993c50fa31c1c3e88887121e4dd448c48b18e0e0db43c5881d012619c432a88b0a78b21fc1aa88ea91671c1c1b6878b103a024c338865511654de69bc89390e024dda9e1c1e10a620a448614a41868a0d441a98a40a7831224594c6ef08fa45041c09052947b0d14594835714794efe08c8abaa77b041423353bb83be0932562cac516912926524827714494ee659a8277158544361a89313221a057a9dbc54726ad4ec6517827714d1299e9d88a66a76b1bd437586f30dca4a149ab93b38a2a17c29d8c27714554eae25793aaa75f0fd44694f83a55e3e0c258878b24b220749c953ad8c86496294ec35325394e7e0de8351262644340ac4a3f86a20d1451f53638a424d8a535ca6b04ee46461a88353146129ae1a8835314d53dfe37a86eb0de61b949cf4f6d8b5e0f427afcf5f1efe0ed47b64ba3975609dc5754ac584ee2b12593cb0f1746464459353ab89c2119a9d4c6eb0dca413422e86c8a74f1bd437993a580f201dc0da53a3801a003c05f53a180ae0eba9cfc56b04094e7632a935ca65b4cb43c3539b862e087c61881250cb20bba9adc1d10bc2178c3779257251a06bc056929508fa0e042f186f50de61bbc8298fbb236a4d6a9ccc45d08a249ea9cbc4d723514e5626a91a8a72718dc337536583424d929c8c31126e94e3e188936ea71b3ec48d7538b82220bba3a3c677097604dc3a35389823219549a7c30b269d1ffe3ff8670a70f1bec9c347d18fa223da51ac0f701fa28d29c3c1b901f218e49b649eb87f627aa8a0d14108f94e161fa8b5c884f134421353838962119a8aec1df03ba07848ae538183ba4dfe0f082ee8b2b0d442ca47b58dde438c7ef812524e2196423e439d87ea0e7428087b521914d2e00d83aea62706f49a54f559eaa4c4a9bec1c907fa140299cc4bd26714dee28f85250be14de6383937781ee0d448ac537582324cd28acc1b922b20db29b9c4af0b8a0d029b8c125090d4dbe07c81c306aa130c80f91598f161e3c39c874522b11d1e0ad874720694db608b8657265d4dae267900aa6d30d5433c813521ba1a740ac853f25cd4d9e323884aa6cb06bc06c4bbd862245d431d8bbc8fcf1bec0df87e6a6c7149c2f85023826a0d2c811536181f24cba9afc03f020941f60ee81e105d11f9e1ab84c10c761f9c83e535da37619e41a788290d3d4d6e8cb81b4a6b30ebc61853578aba162a92ec5eb24b94d560e0931ea69b04949a68c30a6a71bd4379810ca6a30c1c55d4427884e49fa986d1b50c991f463e8930c9577070c55d534f81fa18f4997534d8c660bba9a5c35106d949162bb931a957703dc1a892448cb307841c086330a6111ae01c80688237196408d86eb0dde1f4c3bc846a8fa319543e88abaa283108c245467383be07743f5446b88d6450420982850c6919be33986d10cdd4d2605f81b48fcf1fa43f3881d101e19b45a9c6d520692cfe5a9863d167d4d1e25781a708f90c0608b8300a68b046471d4fd596be2c245ba8a5b16fa13bc05581170cb24adc0dc81371fa94d0e4f483f513e54d060f28226a67f19e4192533d951e0fd454d533b8f161e2440e880f26514aee18892baa65318ec9944e71891239c4245533986a64aba99bc79122e9435637f90d4a66b0d544bd48318df645d41a9863b10613cae7988f2b076a3c827b7c45308f93d567b78f63076e3d5271fd3351c7d39c62108c309c7f38fc1048e70a66b085c1088ddca667014403252ab8c864aaa998c0f7265f1ffc336532d8cae46ea8c8c65709d64642995cad507fa2b32932c7050a01498609282ee94c303dc07e8a609c1b07bc1134d4da4c235347068e4aa4c7498c93253298d3a1b543364e0d85620b147065327876638c2985c40126154c967c18b80a62f4c5c36352b982864ae419e53239c6e38fa990c1cd09ed4c7e08c930d1fdf3fbc097531d89820d54957531b85fe024a98cc317044d4c5e26a8486a62b1b9428353139ede3d6271bce371c594c3608c930ca623069c177530f822e4a0a301c5770396180a845c11701ee422a986c39d0caa11b26bfc7090a0135369308d4c9a8f35fc6a3508b8372422c09544ad899612b2985c5770c054c261fa92b2a60f00dc1c65305866606d2981c657060619c2301c7090c061402921c1c301ee0d44921812ca5ff0354030805f0a36146428a85130dea1bcc37792ff0be14c06844812ca5ff081497c864d1f720bac97ec0ed03694be605992f8906320c43c452fb8cae045c7e952f980f201f427b92cf07d9460e8c1848aa5ef04bc7e7866ca5eb) (ReplayFast.packedGroup 6 0x184c2c4890713720d0c59b85e3091204f448a92c7125904f67dd8b288263017c2eb81310b72169c09e87ab039a027c51f891f24e24dec9b193b3164e441c5c88a1314221c1430189f113b2281495081cb26120e741a183531416061c0c08a1518621164269904a8c07284c50889d313d6180a48fd2a50f5704c42d3806100be27bc0e88a3f123e4dec9b18b270be2159c52487ab14d2074437282e1161e09245d191970a0e0a348e4491f923e087c81c49ef827a04c42dc85d71422284c0e589fd2616274a4f5ca0313d627ba501c40107ee280a09ec1310b4e04f40e88a67013e3e0c9b193b3164e441c5c8c5d509b20d7c0c34a67827a074409880610dca1bbc51f87ab043e247c9b18b2714922e44283936501b21b045334b9180be0184098813d147e1eac10f891f26f64d8c59381d11492169c5c885f08f57169c3d59039a76e42940e8806100be1bbc7c1891f27ca025c97f882d24b92eae360850697471bd437986ef05de06d490a92cc972309245878a69a6ca465248fc1d10b4e1b940598f83123e4f9428380970a36175426a9371219d299e8cb929706c12926030809701aa3ee4867491f83a2169c03086e50bd602cc7c193e50a0e025c9fa90ce8ebf012c3af413d82624edc2d3891f013e28fc52490a526ca0734030805f0dea1bcc37782eb0f5602cc27b9173242a04f4416829a949328fc48f809f02624d9410f809f0b4e018402f86f50dde4864177824903c20d7c52493b30ba929260e684f70baa14648834a3f82624edc51bc05f146b0c5c955491f94d228dc09893b70b4e018402f86f50dd61bcc37286ef0e0e4a8451a85d31492299c81c90a525fa2e8c51f897b0222046417582ed0f5615ac5d58b9106fa450448f4baba7ca4f0a5d1d3b7214a018402f86ef06b62e8c9b282eb1756092297ec05f255540e618b821f0ba6169c030805f0dde40e451f92fd12f64d9408c82ef17220df4290939b123d29269218a48972320d49b28a3f0dde25ec08c93ad24e211f49848b90a75b20d40f085d3238649743148291020a4eb4360846709154eb651f86eb0dca1b1c25892aea5fb025c06b80d527ca433c088897aa19f1bd437986ef05de2c440da503980c2017c377835b174609249b281df05de2eae9f29108946b28dc9508a690e0e28d45334ba38dd6025c12293e520722c4419d4a69946e29a49da8baa946f28dc5d181310b4e4a943d54ba3a78e2e8a51bc13100c2017c178821f1746073404f8317219e0d7c1249219034e047451b8fa8a433077c0e686f50dde0bbc82d813f221213dc9b150cf813e07342d390cf0ba92e8e09885d717461c0c2dc8a6703964bf25d1cba324324ec297ed30b27714ae62a685d4a42b1bd437980e925f928de0c084db0215057637586e509b24852098d2b902ba04c40e693ad146d4ae609892a5816640ca51bc061049a094451b905a82634a94098815d1f064dec9d992b906b607449d6824d20b71bd437993d11596416a9d6c15d26c94ac60a392b0a5731bac37286c50d92135432552a582ba04c47c1806104a20d8451bd36327761bbc12685b1046e0cac51b87aa9f070744522c0b301b128de10f83171f720bba4dbc70b06d904c60ae93bb0dde4ae409892a1146e3e0c4fe87070dd61b944db908b0f161ce40968a6114ce4aec95784b127ca4eb4361864124ba490c5224f838dde057495c8131146e4a8437586e506861b143648f8306a227027c1c4b10e0e4fbc2588eaf0fd21ce4096845d14c128de9508a6b146e4fb45084a3792f6044408b8a37049a09441b0832b279904c69e38130958b04441764131a5721c0c0988a1113a6072c2bb84010a021fc43c892a5158a0d0c7c152a5839629ac8454131a5721c0c0988ac506864a94533d24314cd4f36175821f05dd4a9695d86011f052b2e04193d0958b1bac37286c5254a1b22098d2b902ba04c41288343159504c63818ac527d215dc31d813101ee299a565d2bb04ee4abc2008acb0982289295ccba314264ec495c93b5a5421c3492152b994262e8c9e392198e12490a51acb89263a29623d5d3b50be2159c11343bb8f560eea0aed3e5012e017c0ae8a35034e2c4490c86ef05d64aae7bf8226a433025c9f28a351622069c377821f24312c460f080ed0c9928d604b80d701aa4f944dc824102ba027c03086f50dd61bcc37281b5162228d42838317024a0b84243834109aa0d8251ac061012e4f940ae86f501aa1bcc06b81b5146a2c42593c5230a5217c2588d0a5044e3ee402c4a358dea035437980d7036a122409283169373092c95c81df0c9905769f280d501ae025c04f808900c21bd437586f30dca1bbc2b8928526ae089411193b5164e145428d85070c9a12c495c834327ea06d4176813302860d847d692ab162226dc9e6815d243e422c32b878b13721ce451a812ca79b1cfc3c4908b8e0e0db2588cfad14264ec484593cd16214fd67dd92cf090e0fb4264900ca7cb0df49f24b2781aa035c04b809f0dea1bcc2eb86ef26ae08941119279279e146c3268fc925720d0c9fa81b505da44e40a183611f5a496425891ad27ee2e8c56293d70e0e2c9a9fbcfad255d4fd608f8488a5731bd437586f304964ae49e853f3a7e629741a48a3aa7e74c741a38b22a2ab45545c553f19e120a9c7204efb9c463bec1578f50a7df4ddc53353ed9382)) (q (ReplayFast.packedGroup 6 0x4f4397897892ab072c84d81cb12a926064be83491331255695691bd068a2602397c72f0bc617842ef84f90dde134c94a939b091121e648b92950036013c9e0483d8aee1f42397c05901261e0c41e830b01121cba41ec13d134a4294049883d0f06016437586ef12aa028404c817f10f20d7c4d990e3121e3ee417682eb03ee2c3c12585a71373174c29849b3827a26c24aac0930f06071402c8705011205fc4aa49b1844e26ae0288f7e934b024c3c1805901120bc439789a1812647da43cc705116618ec5de9339242619544c8887925022632457c28104ea22bc51648e5850223924aac8b10f5709dc3d589550f1e03dc55d83510e8a4ad24cfd215005101664b7897280ab1bd4379805900aa08124bcc22700724cca4bac275145d25ce049899692df09d456c496d84ea2bca4b3c0e526bd253e8f7935e827b0894377813d21c6024c48b494989961b0a0bfc3070612252a09ec55d129204f42f185df0c16024c37986ef129e47ec0508099039e448426b817f02d2121c12581df18424f847dd8ffb08fa4e848b9413d9292024c09e4959a4da260a4a4cfad0ae2024c3c187b51292236c4abc1c30e0e4bea4a7c01d122d2526188828104ea1c1c7e88ab8923f09d499592ba922f00e4032472f8e5e04c209ec4890aba16242f1929b00724a54032801d003604f246dc8db12f1245631d863d1341243624388f589ae4482475c35306a22562474c94b12ae26d49b7899e91cf067c283484984ee2122472c2751571236e13b89648e5f1c1420190d7032e1cba46cc407117b09d456b48b392ea09dc4d94131850204c2301c1bd0c0522c64b8894f0e1622be07b8abb03224e7a3e8c7d1130921e6457896c8a5f14bc14088788a5f14bc4d548af84ee2692443c27513ad221613a8aea90fb09d44ed487984ea2ba23e8c27712cd1ed63da897304ea2bba3dac97313611e0e3c1828104ee24f23d5d31312a91e0e4a4827513b11d263a4827523211d261a889528c070d4490f452f84ee25ba1cec0130042028a0afc00d23cd04c613a8ac68127024c098815f073a017c2f192710bbe1784269852e82bf027c030815f073a180c269935a8c07027c0af805f0bc649c426993651651126e0c3845f03010e762449397090d057e37a86eb0de61bbc9dd8fd727a5046e47f93af11dd024e02f81310bc649c42ef85e10126134c08d839d0a5e121c42f885d09a607448d4805f0936057c3da439d823604c404986031f5a0e72301c85d00c2134c9ad809710be21f21cec11b10ba04c4049811b10be46a4243845d09924e5403084d303a2017c9cc905302be0a1492b9197052629043c1415f8f564e6208dc1310126134c2ef85e100c21bbc08d815f05e241f41ce9257015a22ca1cec6ef023604c4049815f05e241f42ef85e109a6018404b88b282bf178c2f085df00be49c4269852f090e4e548d4839d02be180c3a4939909364f0c3dac0ad24ad1d2646c811910f1180e46d81190f69057e1ce85e30bbe46a42f0805f24e2134c2978487272a12c4377815f24ae4d9405687490c05057e2f185e10bbe017c93884d30a5e121c25880970e92057c24d47498fa215c430985b926f220c4448439d8bc6177c8d485e100be49c4269852f090e1bbc1ce925726ca02b44838603a702126e9cc9053052219321cec5e30bbe46a42f0805f24e2134c297848708ba114448393c3120a49ea08dc11b062204c4049860308fe046c8d4806109a6074402f85e324e2177c1ce85d109c6126c9ad81df04920d0c4bd811711550e7623f84d303a246a402f85e324e2177c03086f50de6184c2b88749012e035424d84e3110a0e7443e834306b600944bd814d216d221637586ef070211f40e1811112f604bc1a1873b209a20849c9449b8dea1bcc06a901110fe11cc24d487f8dd61bbc9a3487d8bc61bbc986905290f321f499a88e88f6b23ac99a887e8c07046c18881310126046c37586f50de61bbc8d481d1090e4e543018fd7146d057e0af81c3263e23d2301c48709a6178c02f86130ae2221c1ce83430c064e643d59365049a0cac82d47ab81aa48548614603838622c20afc90d110a4dd448b411b823604c404984d30bc6018402f86ef02be180c3d5935b20a646d4861415f8262024c08d847f14b6241c5b581b901f204b439b873f02be17449b78b8a82bf46a425884d300c20e741a1815f01121d269dd935a823704c404984d32352178c24384c908ba3eb43da88e711ca2bf45648a4b16762be45a18b4720a606e427780ab023604dc3a447b58262024c8d484870992178c7ea8ad8812704c4049805f0bc649c42ef85e109a61224297c6ef27361ed2269c5890b9e184a049cfad01250e76128809701ae03544dc4093873a27ec098839d13fe017c7bf87050bc64d0c0e585010fd2207498c85710126277a1cec131073a017c37586f50de61bbc7eb8a34873b3eb4098839d0a5e4eec26986128a5f017c2f192710c2615c42c488af091214bc594848b02221c1c0e1897b025e0d0c39d93a910424c6c43c8355117d22be30985890bc6035406b809700be49c403089b9068622bc24488d1027922be2f18489027a25ec08b88b5258e22ba1cec1311f5a0e723d5c2fd1179180e17e88ba873b0e7402f8f7f26324eec269c05f0bc649c42c4936527810e7602f85e324e2018404b80d701aa) (ReplayFast.packedGroup 6 0x2b9e1d983b91e992b962a791c295c742241b54ae18aca0f8c94a420180a208024bac97514852b762228d3693a7408410049bb9376274c6a849bb888211346a548e9937623a47714ac995923ac2525ca4b249d2b365668d77088e359a566c44b08923b12565cdf31dae083472b4ac99bd608347294ac18f76201c2e04a9784e209f457449c7952e0c444e34abb939a09dc4e14a7194da09dc5424817902e250a131c56704c529a607c915894972a741fd8a9a946f205c84c4a3183864332475c8eb1669205e40b8606945f346c69e81531bed28ae0ef824a945315047254a1193920c2c5504a0b9b1636642208d90940b14ec7c0453d8a7a14e472449eb8a7614fc2a28f608403159c10049d793ae11342218f3893af3ca42228f2293a7110c72249bf807e116483749bb9dc611142268ebc936b38bc6a284451c6916362ae858c93673b2c1ec8ed0935f2ab413b8a76935b30c424449a994e209dc54a4973868e25ca4d3c8d1134723f4200890093430c344f4499f89aa141a4cec401153d266e2be857b170d26060f0899e92ff150c97348d992fe236476083b31d9525fe75d8ec7076a3b5a4baca5907ee293a4b9c13517c125be2458f6f091125b679583b9076e3c7a4aac30326d9254e5b484bf14b120566bf8577102925362bb86089297070c0de89ba928f37242208dae928b0bf455c49438e160dc249dc5452411247e23e848891d70fec59546078e16181a474cf991add23661db83b91d6d22be84d900690ab0c4417f88548c0b1c2c30248878e16181440b9098910b072c0e181bd137d21f62458425091121de118813f06b20cfa43ac70b1c7520f6118835b04951d7e3758143242a0d02379d2150539194e2ad875e8ca3153492843bd92de265a0c8c35f201d033e06791bc82bb1bd437985b1047e2b2c03f81b4827b4a0c089c191064d024e14089ea80b318e425e91488017002c517809280170164188813d107a002c049827502ba178c56d8ac3159a45d49aa878b15a21ce423f812d01fa2b3a049c0931282002c41e813d02ba024c4b981130b72448425888311331044e1de81128aeb10ac243413d8ca628bc32987f10ca620f42ba85e304ea4cac2e8896f0ca2247c09e8353114d194e0498941012620f42ba85d102fe265c38381c30b722664421813d130246f431d8bbd0f121b5490e413d907a173c305800b0bc2177c09e86eb027e0d6419e83e10a620a3c4574575801604f481780930e5e15d432987f184ea2b52329c575107a178c32982752655194e1de857512de19460e092650fe21e4418889b28aeb0ef441e85e30126265c4ac817f13261c1c4aa43bd80160d6443e42cd86b6094208ac0fd025903ee2e88250801720f400585d101f6044e09e8093049a4a6c9e840fb907a002c2e8835b10f9033e40692c88017033c13a800b13a9033e049800b127625341aa87df12961bec166817f237a18ec3c58789103a203c96491870daa251481a847f0986250a005c3bd012620f44a889750bc6175c0e0831104ea1c1c518887510ee28a451280a90c760d4c8ba83f90f161e3c3c48bbd12f61ce440e87310f6e203c328865302260454096866f019e0f7c99480fb0aea002a43ec13d04a11d2623f8ad0877b0ef43a3c3110e0e490a37fcad108fe2b3a1f0c1df04910ef64b7809302fe024c1de8701059a4efc4d3847f11d10ef64b689b486af20d461842cd907a178c04986eb059a0d5c4438093107a178c37582cd06ae221438388d90616070452582750e9228148ba8a2b15ba1e2c3c7938f01ee1ce43db8ae10e8e2b9c21083bd0196455c9cf43bd8bae0f841ef839b077a21fa27fc04b03d90d5e049883d0bc61bac166835713ae274a1abc1cb10fa25d44b684c10dfe0d5c07b8307146e032c27f42cd840e05fc4ce89ad128e1c1c4d789530fbe23ac845863b277e03dc9c7878b0f1e1e1c3c489a30e8e266c3b987450efe203c4d482cb059a1084142936912fe052c9b9499d82fe072c475870d06da1e3c3f68997133223944a848d984ea2bb241ec13d0126282c3da8783134220f41af88d90a5e073c61484d91422061a46cc35f11b229a4140899d06161c1407e907294d31bac37284db0d8e11940c44a6788be122a508cacb0491282e50580930f061ed44d0830b0e0e09d49218a2c94170a044d048f589864282472c6fb1f6d236e26a86c690f3239446d472f945e250209eca0b0e5e178c43c81cf012604f489088f502d2299c9b88a1094cf1bd4379901a82bb17440ae413d827a22ba502c27515da2814572487981261cbc53385cf0bc6178443c4a678e5e04f43094a4b8152029c56e4a498072028a51fc3570e8d28de07b910c946b03dc0964a2f84ea2752509c5d10c25284637a86f3274e4d22505c09323f5281631d86fb038e0c248de88b3901a461a3d5cb5325911cbe39780930f5614bc854883d907a22f4140883d81261e0c0bf89950f6a22cc41e88b093630afc6e348b18c7619bc99b8822915f0c5c4d847ab81261ed43d5878301120c2c38388ae8f57024c3da817f01121c1c3c187ab1161280e140899c93df206c96449eb84ea2bc24cec27515c51eae3ef87aa92d7267413b896a93b7169c2ea49d38612274a4ebc3fd04ea2b324e9c1c904ea464495649b3839209d495691bd068a2b024d2cd891dde0ab4709472f8126)))) (q (q (q (ReplayFast.packedGroup 6 0xe403284ef09d2030420785fb18d9163e029851b0a3214cc27584e709da110430f84170e3a0f143cd838d1fb20dcc015803717c62f0c14f8c2300fa0f9403285558052035c7e444198a8e14cc28984eb09da336461991dd006e11bc67984410c3e0e341c3d041082d09fe1c38ca304fe302415c8c3680ef01dc03e8fc4873f13bc275859d077d0e1e1c38cc9007a0e7c3d98d04873f1d541cf87b90e2e22643e08801070e332401e827f18120e9466e90d71a1217dc29a84190b06126610380688833156461f821f2032323c1568c36874b13bc27691e2873f1d5427784e9081603041cf92731a090e7e3aa84e909de31da1c3c27f181200d43aa84ef09d20e1c29983890f2e1eec204839f1a0a151c8ac8d08873f1d5427484ef04fe302401a83870a660e243cb87bb18ed0e1e13f8c090eaa00d427784eb09d20e9467f8449070e1e543cd87970e2e1f843dd84c70812054c0aa85f317be32bc1cf8d050bee091c684439f873e3e3c66e43a584fe30243aa841919ee2eec27784e91e721e5c3dd84090be646d468485f7093234121cfc4ef09da0e7c1d28555187e088c2c7449989d6139c2748b31166612642818b16a36b2eec27584e709da13a45988b33165e1264265850308e2276c37b515780e60f0279cc27f18121d5420c8cf7006a2eec80e83891a1214e468284eb09ce13b42748b3116662cbc24c850308e23f5c58b4419806a110c1c3904108311d5613f8c090eaa332401a83b90766341466e856123ba11bc67b844308321c743cd838d0a8a30da3aac27f181200f486b8d091f7e144c299854b1a0a30dc1db85f70066337402991dd08de33dc3aa871d00cd1d5620c84390725019e27784e90eaa1efc7d0840f040e0304033441989d613b406e841898ef10243008c7684ff09fc66491571e7146460738028a2cf0c4499751598bf631da8abc27f08c633227f1cb3516562ccc3898fe2a21b118c91a500589de13a4802489989de13b402280530742337213fcc3709de13a463b827f17be032c44c9005a2e231463cc840a913331dc13f8bdf019630dc01d80370a8a13bc27483b90766341466e928700a64a8c103822300ca3e0c0598fa11f8e1d5c3e093d7081d09fe63b803b1776139c8868d0504fe0ecc66e928706fa014c9518561259e4774111822500ca02cc6a58c3f1f8e328c06b92f9200a3f240da8c510c9a2c4412a889905a2323a13fcc370a8a13bc2749171182e1e5c3dd840b04fe4822886cc370772180460b50cd88221ef43a94c1789de13a486649598a8a305a1fec95916660ff459550c58b924312189c1c10625441604391049f13179430b86150ac2432484083ef0b5a021c1e984f50bca0d9c7da89e50c5a3fdc317865b0d0a18d202ec05d2219380e38985e30a0e068c1f842059f1208126bece03058a0abc6be5141a4521da40c1510d8ada0eba701cd450562380a59fc51d0a2a164259ecb3f0c7e18ec59e462f8c5e18ac37b50ff8cb61bdc317847c9c87111c2208e42a1c72db431d8b6aa1af153c7df50cfa3fa171405a826aa19b45c43cc8408a19340fc2b093a100ba043a101c56304053ec637d867921ba3ec434f47998f7a1e627fbc6250c461bda459c1c70e0e22cc1b84a03a11e1c4c7fb8a02a16f151c2c550a186e2065c3c587392071426e0e382fd22324a3a4dcc5cb1371034e0e380d2a12f06bc1f840d3a12e034a848c281128541ce2f1905b8e26185a81cc1c1025d1826844894283931c240e445018db618220e4c1c9080e140268ecd0b05623472807c02107a51f763dd87dc9723060c5a1c089062911ee23d805b076110c621884ae94f30c1c9214a038162495a4b5cfb714f209d44b14219940625aa109cb43172208641098dd49fab15a437b4b17a50a162a3e8c353162d04c609887d09f6f0a0413b895a9efb46cc0148f9f00a209b2733c209042a399a58bc345162d2536381894c9b8b12dc20a8f7c952f2a5c6e24f998dde0bb276acebb1daa11246b64f8f8ac2162a7c0c5770ce13b9e291934a9ae3147c9d04acd959a3afc773844d1ae13dbe2248ebc9ec3019c026805307e12d0e7528b431bd13d3625b8639139d015e1d880571f893b7e76f8ec1088635ca76ecebf1dba110c6b84f3980860e4a089c78b0f0e1de43bf811305b53cbe26d86ca9e571bac3708610902b1c0c20088149e4f1c1c457c1cb115d3c7e37586e10c293b8e2c385890cf928862b0858e942f285c13b8a2094330d2450c4db382a6055c6b24d2da12234b26d5c54f0ba92a5e6d583b51b6528461be8a10935f2a5c4d74ec99dca3b241da8ebe9da33cac4b68f2707663cba765c27714f516c607490fe84c716c4131453d8a8a14f24dfc17b137d267e388899e895b1a042564e598c164eda725c303261d3926331934c9c7f17748644e2f8cb646d26c8c53f24d1109e34284269a97198c97a4d378ada4b5a217c11f085d30a61ae91669747014c96c4b47968e0bea5c8ce59041637e25a9c56725bd2d1e41382ed00724d922c6c60b0b192d0e1068e50967709f413b8a7294231594298430f94220c3c18689fe9653004400c8068961f00f47024afd843a1d8c3c54acb9c7e2b2a576caed1f1e4e1257cc013003601a2579c3fb11c12bbe0299270958f15742f849a9935209f41388ac695db3e3c5c04aeb84e22b5a574c03b26a5) (ReplayFast.packedGroup 6 0x3362a7854b019a30cc2fb84ef09d23f8a066c0cd0f4e0e4c02182c5177d1e9e2a78bdb09d613b421c87a70f8a328c5ea8b2f08422cc23d3c5f709de13a434bc7b9081103362a78533019a31cc2bfc4ef09d217dc20487bb0f82201c40085bf0b82143431d857e8817018c2a5854f1a02184c63885fb16690e1e2058bce819b13bc2748601247a032c866406380c609fc0668c1b070e0b0465343879836151c66083870816091c5e7440b89de13a42058435a47a3172066c0cd00c609fc1c384ef09d2331421a86970f72106420446978a2a1e843e2839f196e478434b8cba886b018c21a8bce88171d5c3e087c9081510d6031827f070e145c27784e9086a102c3e1872b183600bc162851105820abc5f98c49194e31fc0728c7888b32ccc59a8ae10a06183a21ac0630f910336031827f070e03346608547198a32f434a8c5d09de13a42fd8ac10811105e01f8bf2819b018c066827e877f0b0416282af194e2fcc63f817912cd03361c38cbd09de13ac27684e9019a32ec30f843d082e1f1c3dd84090c023172066c517070e32f40668cc5183610d41df8459179e066c2378c5d196648f43d383a488b347ac0cd842116590efe1c38c1b196e317427784eb09d2180420487b90f821e8440083bf0a1a336a21ac517070e32f460d844b17e610d46598557074a1c5c3fd8cdb18b9033627784e90bee13142048cbb0f721efc38b87e1074a131c659844b086a2fca031c27f00c6033422c458f8f2a1e5c38b87bb074a1cb4679858f19b11cb627784e90bee102222cc3870a661a843ca8717074a1162350d171070a111c6154459870e116460f8c170c02318222cc533070e163c3508e4308b2309a350c037182e2f643008c6c8b1f11bc0cdc4ed165d0336031827f070e145c29980cd033600c45ec83890f2a1c5c3d083a50742309c60f8c23092e11bc2288432833709fc1c3853303361556220845999461c743cd8384833709fc1c38063019a2f0c28b85150a6613bc2758c2723c2308c228819b183e0e943d287170f621e541e080030711066e276843508de2f8c2268b62819b018c2b8827f070e154c22c84b1200a305c30085b90db2063c0cd86d30ba60334160872d101e1a8459c44598a660e1c01b8bd90a2e0e24802879501961e841d08c65058a31b422c8be8874313bc275915683c72f545df843517a1018e13f838700c6145c29984ef09da155402280530b1e0e143ca879b0e2e1e843e287e107420e7c65184c719a23334669845903c5163e2aa8053008a018c27784ed088e1134220858f0f2a1c5c1d08c1f177633422c7d171203a30ac5f18c27006226fc5e145558aaa454c0f1445988b230320f1c06309de13a40f18be31fb21e5c3dd84090bf63042263c4eb09d2313a0f1c063182e17ec1628be880c71554299858f006e2f648b887950f3e1e843ac8717098e151c6798c2f00c601be1628c0480c7146c28c84ef09d600ec073802900de0f04673807d010e2f6c62681e3040e018a617c4ef09da011402983a119b1131e2c791710f2a1c5c27784ed058a300c263804500a60e8466b44c78a6600dc5ec8cf1007645c43cd87e10f2a1e8427584e9185e33ec22384c7029e3ef2617c51b0a32145c27784eb00761164073904b0052125c03783c119c92f662208cae8b1f2f6461745558182145c27784ed09d2163c22684410aaa401420587b90f761c5c3cb901d00020e8460f8be3086a309a2aac0c10a6613bc274855518a20e222c7c0c10a66163a657c38b2082328e27584ed0c3e105a2aac0370aaa2f662a38c328b1f13bc274840b0f320e122aac037185d0e1e28d85190a66144c27584e709da0e1c65183b907662ee466b9295259e014c8ee846f19e2110430f84170e3a1e6c65780b3071a3f64015803118062f642c78554995f0194015838c99470e1c66083b71966014c6578ca300c932be1c38cc1076e32cc28991dd08de32ec30f929500a64b3c27784e9018202cc6578c5d0c0233243e38cdd8f76103a664c4eb09da107c20b80db01ba10e48be8bf2995f2ecc28d851909ce07340da9103194700ec5f98c8f858a306a63bc0d709ed30fe01c900d07ca01f424f81b501ae028a34bc61f09d613b420f841701b6037421c84999f0a2fca1c3c547070e331429984990eae1d4c3e0880918ee2f3c61f84051fca170462486970482329a61fc4ef09d230fa63bc4ef09d21f2461fc419081d1f260658c5c8933151c6628c1b1766145c27387c9179e0b146c88bf305820abc103803b0932329c63f8b2900d6013c97593dc8f93151c6628c1b1766146c28c851709ce00e41628bf3186e32f42628cbb08ae039c837904502da058423993a52239131627584ed0c3e10f426287c9082d30de0bd9066898b13ac2748695087a1312604c0e5055e31fa5fac07d00512f7e01d861f09d613b401784990e9e1d5c3e28729082e107c21c800901b63f6c0484499807612646c8458fa74a035c48b44198bf631721c3c3b3083213ac276858f183e00dc5dd8cd10882187c1c3881297770b145fa845723992266223844d19a626fc5fa458f8a36146428984e725464774967805308de163c5da8c27113210e4223844d19de2ff401d8065091602cc2828f83274a400a44cc0370a264774237805310261e7c3cb87590f761d545ea8d91058a081c8218bfc8eab)) (q (ReplayFast.packedGroup 6 0x328c3e3871d0f761e6c1df85f3098e15545d888fd081e0f1c1e04555870a09fc1c78439073e328c38e879b1fb1131e13f838f08720e7c651871d0f36117c001840b07090efe001806304fe13a421983bf08173f6460143bf8b164d5c1e383be873f0e3c268845f087210d413f83850a82127c24b80cd06fe000c0318cf117fa00d4205839f0b164d5c1dfc561077d0e7e1bf840b176a139c1cf83c181820f02205c4e908ea0f1c66883b311b90f062f183c1077d0e7e2f984ef09d20e343cc840e871f10d41e5827f00c6000c0668385093a125c1bf84e9071e11342208bfd19e22ed447e84c702f600fc27280a30182102c387839e898f0dfc27488fd078e2ed42738bd5098e178c63686f701961c3c4c992a509c9131e27488fd0076102a24cd26b166510d60f1827e881318d42984385893a125c066837f0006018c13f84e7070a10e49128cc1176632ec2228bf30812140c2668b17086a0f442f186f7078e11660098025020d10d600792408867268c46e440b86fe0f1c7dd8f8f08f910261c283fd8872122a1e0c47707ca4afa1c2c385071e133c1e043c78abe196c29843c189d22e0c13f863b17090efe84b92da873f178c27384e9250a1bdc32d84750a623fa4422438f89d22d9a1c2c49d019a0dfc001806304fe139c23f8503072233045d98b17250a078c47885e321e614c2066c27f019a0f240f1c4ef09d22d6c23f84cb16aa2d8431c8b5e819b16bc2d9851d00c603340f183910be6000c031827f09d6139c0f1806f0a06162c5dc8cc10dee11c45b2844119e1078e27584e908fe2de2066c4eb09d22de406685af0b5614740318503190903362d785ab0b66000c031827f09d6139c5dc806f08fe140c30786f7173611c4678839108823302037c4eb09d22de2004d26d07f9000e037838f070a09fc001800909d613b40668bcf073e32dc1df87b90f8a078c65d861f1946107c21c844501b612620f1c46f03c50efe2fb84ef09d20efa1cfc5f709de13a41cf87af0f760efe20780530072019a066c06f071e0e1413f80030012306c0048053058a2fcc22f8bdf019a32ea037c06f071f0e3c001827f077e0f042298cef0f6230aa1e0c38f00c60e421dfc063077e10e41c843bf84fe000c2fb8695098e1f8440585c0874b00f4876438f870a09fc00180090bee16e429b857109da13a465e84c50d2a32ec1c7846f196e2b845bb8b7116e61c44307438584fe000c00485f709de13a41d283bf070a32ca1dfc06307220e9400185f704fe13bc274843908a60f0434b43a5874a09fc001800900c60edc6598cd3098a1efc1c843a584fe000c0048063074a0edc9128cb2874b09fc00185370afd0e161d287a50f7a1022075c04100fa028a004c5f70b7214dc2b883b90e5a102c3dc87bb0e2e1e5c0048fd9070a4074223844100620f1c1df83850882111c27480eb08661164677443388de1a840f1c4eb09da125c5b740eb888222646684009876e0e92001c0090006078c0754411a4ba0fac1f8807d017600a21e0c7170f8a0e946518cd0874316ac29841e383c610e485543878f7a1e920f1c4e9165a066c23f8b3281d7000c031827f072a30141628c3280df018c9124003801209fc29b84eb09da01bc00181e300620e845ec838919ce33cc3ca80eb0e2e33f41d2849719b211bc5b741e3801201bc001827f0a6e15545ed8cf301d633f42288b2d089a26fc60240eb8a6e111c2c7838480cf0304032400384fe000c1c385ab00ce00dc018853709de13a46088bc30c0210243dd8797070a1a8422091e1184d019e13f853709de13a45ec83890f2a1e5c38b87bb074a102430084ed18c2019c63640038a6e13bc27481e3048a000c1c487950f2e1e843dd80eb08121804621400389de13ac2748003006e0f0460887af0c021eec20441e38a6e0e8427784eb08220e247ec8385000611041e08bd50f5e078c3d183a4882313bc27487970f7610243008bc6874300c41d087ad07110e1e29b841117a600c41c3879907110e1e1c38c648823091c61182c119510f1e5ea81e383c62f4428f91de877f2f4c6708cdf137e2fda1c3c4ef09d21804065841081d713bc27580750b4a0f1a037c00904fe306c15782c1058a31fc6538bf301ca0e1c01f924c80cf11bc597400980c609fc27584ed07720edc8e18cb300a601bc60d80cd1976187c033843d088a32f45f9803b00ca03046048107029e05ec5e7802f086a1d3c3ab87c50e52107c004808a819b014c5d991df08de147c9068433208a051400880eb00ca120c0e884f680df0ee403191c304fe01bc65d845717e6323c13f406f8872306c033cca30f9a1d6421a83bf179d018e13f80630a9e03340338c332236118c037406780ce152c2dd8cf1007a13147028cfa8b77114c88d453388de335a1c7c59d073e20142dd40678bee0edc29985130eaa1e9c3e1911b071e019c3dfc45319a1019e21c805323ba114c5ea802f1c0a019c3df87e1098d1f0e60f91df184d1efe2378cee8f4f00f41c987bf0f4d1d561db804121a61e9c3aa87bf9c0a1ec23aad0d308a610e40208e0519de334402984c70fba1d523d8c4c5058a118c5ff47a79c0a114c61584c5184d102e27784e9073e10243dd87ae819b018c13f840b0a96153c06687b10c2617dc3d347b1819a153c2a58c730c2618043d3c4ed09d22d045a4847f21a5) (ReplayFast.packedGroup 6 0x32ca1cfc3fd0872163c00184e707e20f041b2839f239e18fc660439f87e211d427383650dee16cc1d483fd077232ec2dd8085073d0f061f883a907fa0f041dc8cbb0afe16ee28281d1197a019421f803b17e515fe1f8847509ce0ee45d986f70b6615c423b858f0872000c2758507073e0a2c354860f198a1a3c2fb9173066e283c5d38a65161a2ea42bf938687830fc423a858f0006139c2dd8bb319820f0437b45bb87e211d41fe84390b1e000c27385bb0dee0f0431fccf1088610ec6018cfb007614141cf8fc902ca041a1e0c5b306fe15241e045bb834a2ee428385490b160a2c7e6458f8b1e16be2758b7c8b1f1b4c0cc818f09d61b7400186290c6e163c2bf932f13f115fe185857e8b1f13ac07e89f88aff0bc47ef82f913c10e861bf854d074114ce0a28028886b069c0d7925b095d10ce0d483e5095d105e1818fd08783403c298427f966226442028b7a808713ac0218b3109de13ac2028b5901662642021c4eb16f5000e2748003008606562758b78819b0fac1f686ef00c706bc23e400384fe03340218003032a178c1c0806309d20e3c2198532832b13b427483eb08de2dc2001c3c104fe010c066806309d20e3c20b837d00063f1421a81a912621a042574003819a1bac663827f00860e3c20b847506fa10441e285e30dd612c4001804300c61b640ca818f09d210cc52b8b1d24ba18d41429023069620dc39e43c18782000a2aac3eb07da1bac8964411894e12a43759134878b052c863427f89de13a40218b5a8007010c06684ef09da13a413f8003078a2e3c5c68b970842133c90043c58aaa018c0668043000609fc274848b23060f147e283eb03520df42548435099e24c21e2c0030086460c245827f019a13a437584a7099e2e12001c043000613ac2748a0d08162e9213fc04304fe13ac27483c50c762e921e2c04304fe13bc27483c50c762e521e2c063019a010c2aa84e9078a0fac1be88fd08690f1603180cd0aaa1a44001827f09d6139c37286eb0dea178c2088421162e129c6728cf108b6328c66089db078a3402299c42b24b90f0631f827e83c71c4429940438aaa0334031827f0afe1c4402181e3078214ce26588e709590f0627784eb09ce23ec5ac88f907d63f1423a83a7036619f437b40438782018c23f83910afe000c13f84eb008633042658441166233c41d9853283c713bc27593571cb2178c92c81e316b115fe1e0827f098b18f431f8b8a886b0fac7e2846f074e06a41e684ae882f21fc1f543cd8d0a1a2429843c188fe2dac001847f078109ce2f18fc4819b03342aa827308fe105c031839104fe104421a84c50c7a0f3459b44c58c7a27fa1e6c06304fe13bc0c781990da618f45af83cd060e04ac39c878b06e215fc4cb8223098915fe2028275170e2b6470187131f11131605991a91f8e10669f58b868823000c208441780c6000c13f804308232dac1e0c40b13e909ce2aa80cd000609fc27584e904e633ec2088cc1088e2de45b384210781104603191c284e7302c27480cd000609fc139841109de13a45ad84eb16f20f2c47e8555019a0dfc031827f09ce11bc21684a5084210ac5b3925d086a111c1f88bff176e068c88e441188222d9c220844719dd104627483c188ce27ec5c180f506160f02139c555019a0dfc031827f197a09cc5e78411197615fc2628cc4882313bc2748b5b09d62de447e846f085a10842158b67082210d420b427384fe018c1bf80cd0aaa13bc2748b5b09d62de41e4858f197a09cc6628695170a1a04361870f08322e02139c4ef09d22d6c13f8243183631748408c490a8600bc0658ad50a224b9c392827319b9163e5d98cbd09d223f41e384ef16b613ac5bc84e7194e1a645c286810d961b1c7eb86e51702163c5e7815714ae49fc7d28c128b1f13bc2748b5b048a317484093d48aff306c1608247194d155600184c789da2dd420589f688b310e42434435889a112c65e43cd8b2616442b08e0287831b740c781990da61ffa1dfccd7076633021c2c0b307e1010e67d8447089633046018043072d033606684eb09da0e3c1c28b6e871f13b42748b70870b033413f84c9099613b45b1863f16ed0336001806309d6139c27480cd070a0e3c1e083cd07a6003c0408fbf19822ecc21a83f1077e0e7a21ac4e70dca1bac2f18b1687830e140668084871f0e1406683c1071e021604283d288170c2c36e818f03321b4c7e944098dde0f8c23e43c1870a13ac27483bf8a0a2de21c7c385019a0f341c7846f077e06cc37a83f0877f0e3c23980cd09ce06d4040928a871f0e14066827f09d60e3c22f83cd077e11045b243bf89d6139c5da839f19a20ecc598439f88ee0f940da438f84fe0e1406684eb09d240341e98081071e2ff42268b7908fe2d921c7c5410882328c38e879b249615042738bbf175e00d40da8bd908ee0ecc5e84385819a000c13f8497093a127c1c2843507960e3c23f85050a0613341cf8cf10882328c38e879b0816000c5dc837f00c6139c22c803b1f7606d41f283e708fa43fc8ff439f86fe018c1cf803b08b20f1c7dd810708fa03942b08408873f0dfc031827f09ce0e7c2268fd9165a23c43ca83b3078e1f146518bb519a20f8c37b439f89ce2ff45d88441162e23c42f183c70ded0e3e21a827f00c603341c2849f06fe13bc27384e9071e10e422f84d1073e))) (q (q (ReplayFast.packedGroup 6 0x76c1048c18818f316c138836706c6480c65a8047198601245e6859d18b6031c13c8c1905f314fc8e08d90818f01245e6836706c6480c65a8047198630646c8802f254e1d5a024cc1904820124652408b803e003c08240479832011c1b183670116311c2d6823f003e2f041b183650529022e60c834304520924024c08917b9011e62d8ca5008e090c0ed86f50366091c5e68c190932324401782f9009632c47e292a2808f316c6528243092a311c0ed81e5176632fc10880c7048e2f3460c8227192200bc91e82f105f21d3c3ab87530092011c3fe87290ede08ac2738283011617fc0de813517d5139e0658cb8818f32942738c5b03b632fc1088ca50486125462380c7196a07643b387fd0eba1d3c60c80050fb5031e648808918b6076c65f82110ab22ecc1b181b3034a0d941b39205188e12545378a6d1832311401787db0e9e1d443fe871b045a168406c896b12b63edc2e880c70b0229f417f8707265a422a24cd205011230640178c9103b606cc0d2836718b6125410482f9009632c424c8c951972036411280cb12b50be662381db092a082417c4499a40a12541b28367197212641b48ca509ce032c4b282fd1279139e1238bcc89334a8c0d981a509ce089462d80d9192a0da424c8ca5048e330a273c0530366069423580d889331264263c6f503663f1224cc5b918b61b9c1b28367240a32e47e684950bf625144ec449583b6095462344799b6634340aa8d2688e329445b684c116cd113e86b8610886f1c04184933b203d104e2a791d285f30be428585091f8208b217ccfa105f21d3c28687fd04590be664f8fa0827b0be414386570cf227bc3ba877f0279102e69b80bd00b906fe26081bf229107260e490092121102625b849483370d9c2f686f68333073404f818680df414c30b40438ac20eaa001c06f000611fc23c400380de000c021818fa1521922021c043000618dc36e84ef031e06643698a4f13e62d542bf8b5e82930524299419580722fd2037c4ef09d22d6c021c4e9032a1b4c0cc818f0dba000c02186e100de13b45b8848b0c6e4a04204419580861c4c276819508fe131c0cd8b750aee2dca0cac0030822010a037c5af06120654037438f8a92162a0cac4eb09da2dbc0ca80430e2616bc00186370dba13ac0c781990da64bdc507419580861c442d78195000618dc36e86d308fe19b432288230a9a15243c8818f0da60e3c1b886011a010e3e00186370dba063c36985f70bf610da0cac043032a1c4400186370c520e3c205847f0c91102e36e84eb031e1b4c2768b9f173a102c2098bc8881713ac276834306aa0d2453188a516490efe34f909f211506562748195071f0efc02186e10006189c1c7927f08150efe02186e10006189c1c7927f077e10463888648877f13b4205847f077e294a205c0030c6e1b740c781990da613a4204ca5713f62e0c1859330871f000c22e838e87cf0fac2198fc4871f010c281848a80c7018c1f8404389d2113c0218003071e11745b3438f89d20e3c2278194871f0e3c1f3841108de15521f3c38f089e10240d483e709321ba423884aa88130f241c7844f000613a41f184090dd6189447e837f000613a4298812916662e045c18577081627ea204c44f008613a45b3838f09ce108425581a70356102437b847507e10e3e1c7844f88f211fc02180030c6e1b740c781990da627d42278b6a88f3000c31b86dd031e066436984ed13ee2dd4227c31125ed104e27584ed062228221dfc1990da613b49a889f68743052c145c68d0679010e021845884ff15848ee404389d60efc5be83bf008601ba094c54d0a92183a021c27f0252068c28384b1077e02ec05981b3035e000c31b86dd0da6010c2b8866910421f3c14583a10766415448b92731a962f4464b8c61019624fa1d0c5490c6e139c227841300ca11f406680130dd2188c32f83a11f9a2c5a145c6dd09d6063c0cc86d3269e27b2021c129077e3f2c021427f8252068c28383bf016606cc21c800309d6139c1f484751fee1bdc14586a90c8a1524307827e877f04a40d1843900060efc28384cb0c9110de1b8880d0cd50efe21b8129093211e41f583c906fe197c0d984e700063fdc21c800309d2476447e85310a920efa23cc6e908f210ca24cc0b3036606bc27386f70b1e0df41d3800309d223f41e6854d0a92183c24c458f88fa128c1f543bf877e2cca21bc6ef025206bc1f4847d0006189c1c083e70bc6179c2f580b3035210e42c7902b095a4f3c21b83bf13d22cdc521938f1671163e2f184e909310f062fb8b80825310e42458439000604a4324439f898644cc47a4129873e000c21c812923b240ac31b86dd031e066436984cb03c6141c0cf810908de0fc41e092dd14864d844f4457f81f2459a1cfc003087204a48ec857f073e132c283819f021211bc1f883c1166d15fe0f1839f88721924001412987c610e400184eb0b1e0e7c7e283ed0bce178c1be846f086e04a45be44378aa20e5c00985308253000c9e7857f09d604a42bb8b7a8253000c31b86dd09d6063c0cc86d3198219a4678882108861cec09489f8873f0dfc2c78439000647641cf843708de00941f8925d0a920efc2bf439f800610e48ec839f0afd16ee2a486448aff13ac59843e38bd60e9c1f8439f87820fc41d3839e8783000c2f183e3279e0efe1df83b9076e) (ReplayFast.packedGroup 6 0xe0490044cd899a12624afc5ef06fa0dfc05e83f292b7069c0d08184888b0dec1c0895b1eb611146d7495b86fa0e044ad83b51ed2110c6db495b9ef6110c6e6479b8bc60faa24cc1412289102e05e8f86866b488c41a80ed0211086e4b38a9c825f04bc4ad8335112a257c205856d1f66420c85f8499138241642e8824300d640cc594879b0d320c6c520821b042e08544b2421b9c26086c1b48e2693a3130c52b49c1825e0cd44af840b112a42fc029806b2066442c23587a786c2094224cc335112a2514097833512be102c84182291f66256c44a91b322f242fc2b6805d00a60df437c86e10e1e01ac23587b1251a40cc4e082510b7243143d38699063610ac25582850ca212c424c89d114f2288a24cd29d09322a324e0c40b20661c3c1b04059869201624dfcf351c820acc7a8495b94be450c90643358b2604bc029895b066a01aa44cc899153d0cd652f8fb3025e0cd480c86988aa7154c16087968aa7154c6a882ab1a7d154e15482c31c210cd65a9840b00ba297c7d98125025e0d9c4df84f71f8a07347ef805324564204099846b1f0601a401e803b165245e42b6846f0aa60cd414d83610a2e474c128433586ce0cd438a86f68aa73f7c24589c1051e0cd44f285530ded270614d936b0f4d26fe029846b251926768a1927104d925c635b86ad0ded154e32184670d6e154a4b2cd951c3a0b149118f4092bf04bc029895ba28649c413680b100d504be097806a917b22f44af49458c2a185c2b09058927b0d648344301860206023aac13305d90c0609f8c8a825f04bc4a28301267a072c386839b12790c064ad812f128a0c0469b8755112a174495286170dc625944b3ca1d263a2a8a4b2c2f1168d1d5609789450eaa2aec4d492a5142e26741a892ba92b704bc4a2805308d60c0412883430c2626a455d8755133a4aea099c5690cc64772097c05315f22ca48bc846b060234dc1cd837d12b625144b2920d075e0c6c289851f1a960bec097896715761d540998a7092cf1c4c0374133822e195c0e187071c764bdc31b82991f2d04be17d8aaf13962a945418707038613bc05585dd0cae045c0978e3b0e6a0d0c38f87f5191604cc33a92ee92cb3e0c4d78aaf13960c440e192a514261eec50f8ab115520d5418d897b1a96045c541495b80a611ac69b894514ee29ec4e18f830e0e0c440e1920d0636352c5368657022e4bdc0978e3b0e6a1dd41558e4a928b0c0469b831b0f910eee3848577077524fe1fd8a90927b2a6c53992d11c7d1f361a491ae8eab3b2c55943019a6e014c2c9856125462cfc82c88950b223ed437c86e30e261c3c2358069016603640e681b726ca0944126875506860cac17782fb06da1e2c3c787cd0e721fb41808aa31542239450e430184e22adc18089d48f9b2b541388a9c8b6b45e48fe43318b6a0cc411f47c98f92377c3e6493180a64602251c4a308cd22562f18aee8a1335f42844893912a09dc44948f98b4e16a437b48e7822e0c0c8c448bd84ea29ca452c5131839126633c8498900f151440348998502257a43fc36104910b96172930490bf298407f89c0908b440c0e681b501b202547dc480da2863db4406483784fa09ec4ca45858a2a1612406c5c504d1202e40485c08a7b27ac29e8e330a6a38c2403c03721a20e2a402d1430b89200645e8994845b09542cf9267000e08b23ffc031019614423f0c7e11bb6084471847e1842e082473642358a4a08d23edc27d04e21f6a3eec27b04e225a23edc27b12e11f3e29c855922491f363e48dd7042238723e4c2171ccd1f1e2f2800a8f87094403d824a8f7f1b8c37786168f7b174412547bb82323fbc8cd47b9816209b23d8c0b304e51ea62008d7f0fd21ea420091848f5f198c93047ad9d2e0ab46bb45098a1238d211ac23510491e9e1e987a3221d1e962d9849d07a51e8e8829081079d1e8628f85170b151e6e01d92368f330abc16082c51af51e5e3cb82ad057e3bfa3cbcda7054e361a3b7c1ef04d91d9e32a8f808ebb178c1d483f086af0d5c7ef4755801e00e4859473d85fa4402396c44724951c961438eee8e3b13c47fb44f589ea43ca38cc51f0a2e164236ec43900da2b32350c5170ba90c9611483248d3304943318fdf05de07bc18d4697865a0a72347c2231cb209b2344c03b23211406381878b0f1a207440885010ce11a164fd922113e519ae380813709762f8231fc65d0bd918961a3909d026a45a2311c6d5064d0d361588dfc827b0d3409e45ff93ae282a262c4c521c517b618d82ec8b5f217c42e80288b5704b40e191188b4316ac1e941e784e2079a2c7cf471e8a0edc7a1458184ee2c1a2bfc6e90679155659d8aeb153d14ce291851b0b1514266be8f03055a36c2047c3b9011d139e29c8a28811f449c047449986924e3419244958a52146c2ea43c396d215dc59642898a3a14542c541eb86120d4c31d82ca818f440c0c040498e3207aa023c289018e16f463e8c5b009212540238cc306c61bd4373836506ce32fc30885f9157e0a1c55c42898932316c024849506c60d9c1448225078629ba144cc19018e16f41448c7c8787012406385bd18fa316c24a836506ce0a1c53640c78092011c044824c8093306462d8049179a1264063836706c6480c65a8047198616740ed8d9105f21d3c2fc875b0f4232fc90583c319620f5c951449998b6)) (q (ReplayFast.packedGroup 6 0x1b1a09cc7cd20623aba02cc907073e1bec33c852b0a32046c336864506fa0e0402c8139099a23cc47d863909d612dc1df8c3111ee19546e284090fb21f5c3c28503103a20a426787f70cd21a6c48185d70ae216e430741398272220a02cc11b120e0e7c479805911fd0efe483839f027a22b202cc6790396016209cc14f0a56146408d866d0c8a241c013837b002a0e0409c84e3073e23ec47981071e990e7e336890a827319b409c8679121504e61df866d120e0df41bf8381088a04e432786e90dde12bc25381a909620e7c1f9928d093219b4483811b121623cc47789030df618e4277892326b911161bf83810dc2140c25341398cda241c08d837d06fe0e0409c9145095e12c4375839f10320d1c48588f311de1bec31c84ef1f621a7c114880f212a227c2ee86df0ff230c422244998112206450186150b721c1c0de90e521761d1424c8919114e13bc2ee87f6873f04d408d866d120e009c00e8023002a242c47988430df60d3c31c81bb073e16ba09cc52b0a32046c3368645120e00741bd83810272128448588f3098618e48a989ce89430df41c081a708fa06ac27984a082730df41c081a708fa06ac2798139094312c425086f70bae1b7e33689070236242c47988f70df618e4276939c82730efc2958519023619b432291a924f2053c48588f311a6130c09c466d8cda1e641df44178e06105a336c8fb077e42a448387070236009c00e8023002a23cc44185af09720d1c1888a688a43046c47944cf8e060df41c089230fee124e32a8657126a23da222c65711590efe08d848a85bb0df41bf83811b7a37041ec8db48273009c1bd801506fa3d7c08384448237241c1be852106fe0e040668c3105ba04e4382811b077e15c450592c30fd2207498188ac877f0efc509837d0702148461882dd02720efc1bf9279019a149c40d8027003a008c00a8493258616ba249c70509d2133c1bf83810fd21f9439c866d0dbe219c42b886d10c215dc2ec8f751ee2124c3fa46df91ce22b2336c85b22ee22a2293c01d002a0192290c48905bb148423f88f6827314841df837d0702259c48e8c31116e21ac18187e702721c244958a0f05ba2224293873b104219c42bb88de8a4f21ac0dc837d070230c445b8117024d0b7645b84cf124a13ac4b3852b004e0a6461488c70cf60a1c36f877d1c9504e60e1837f0f6224441818117099e249427585270eea0b740f29061114602ac38f81370272222446384db13ad149e4b38735025619b446380f7068a149a336c66d01ee2222336c4db06ba19b23f3c86b06fa0e0461888b70606045c2678925108e07043f38735251d1f9e4238a0d09d61dd438f87e7250604e41428c29118d206e40d88d711c5206e1fa8401122520661be837f14511f9e4448847026e283438f44cf899e2592290c521141519b638790f68a4f070c383830b06f60e041b692470f161e3c07a881d0fda19b431b84670962136c26a8eaf11111486383830b0386046432a85210c6e4bda290c469077e1224013837b002a0e0485484d5277913f61da8d6689330df41c0865511410efe1df893910e60c2c45f852b0a32191c013837b07021c1c49081c31122126423380f5248e462c1a183450e7223343c5813f06e20664426828104ea09ec49b88a7112e1f1c43b823110321ba413482991f46064a24cc1c3061622fc25884d712664abc27e87e90e72207409582c314d90efe429852b0a32149c2908f8b077e21c442b86fb2592206c24c886b08fe218c27687e70fea46ec42c47e78bb6177443689c110c1126642b92c910361bec1be837f09d21f9c428849910ce19dc3fa85d70bba29921dfc91b1f1614ac28c864706a645d43c58739077e226c44743bfa2ea1e2c40e87010c76461c1df491b9f1614ac28c86470e02248242cc67710b1214e7c5852b0a32191c42988710e022a3244dc4991236249c49784b3255d214e29585190c8e1bec31d885312be226c32a9187177a208441188610faa1e448de818d256e27a244dc52b0a32149c29083bf10c611fc548886a877f0d4c31d86fb06f60df41c08bbd0386193c36a83bf0962119c07a9247022211f447b48538df6214c5de86550cae226a548c35302364aca546d1750f161e3c39c87ed1242223c48d8499125e249c2598eae9243009c1bd80150702053c9bb81052705246e21c837b0702246c233847f01ea248408c918a90af14ac28c85270a420df41c086550cae218c618885694ef08a4142933e8933134424c496786fa0e0432a865712cd105e2bb841694e70c449744a0d8152029c506485986fe0e0442c4a718e261852537c34f20bd22fe1be83810232045c45f4a6d8e0a0df41c0866d24aa228632b88be91370df41c0889b18622282532c3eb10c1235e1be837f07f64f8c46b4a639bd2298649d8e9a945302cc1f94a1f8e02034a507c5d90bb62836488895f1145246e48d84d7111d282e013801d004600542d7422f80e616941174a09835a1bda4f7c75b09fd27b609f833893d7151490d49e1840e24ea4ecc5451f41248e2ed85d9113e257c47744ff8ab613fa45fc8bf1862248a109c7c90425275e1ae813f033127061be837f0f351e6626589648f2f1e643cb485990ce0f1442c4967916e30c448e4935986222b2384c967125e1c2449a49678e061c1449543138e0615e4189496586fe) (ReplayFast.packedGroup 6 0x542f4468b802a1a2a384c01522391bee00a90c28dbf005483246cd802a414a352c01510491a8e00a86cc8cfb005433e469f802a3ee234dc0151f75193600a864c805300540144531802a14c21aec78b0f0e1de43bf835c8d2f3474691434d869a379a339c359020919b646a8af311b919ae37586168cd306ac50446458a36148c2c841398e0204e2274c4e91125188e1ad90e68aa70d0c2a9460f86aa19aa303c1db0e39180e38187668393072c0e4452d806e256228cc7070a31120629684808643108c19042598a5a09621eec14307b9177601b89d88b2b02ec3ae45418bca1dba295c0ed0d2d139e2a0872c886315142734145828a10c2001c00318d1149e00a8253082e3e7a290c57112d9146618893be89e706e447a44df86224b52249c3090c05120632e890e880f1c1c92243e1860e4dda190c51f26b10c7e7158e3685a70c2c965425b862225ea12cc65d1059095e0dc88e480ab159c02a424f837a1652068c2fd236d033624082570926033420b82751092105a066c1df049616e41248841038e07740688e5303be39dc2798c59011203343858900819b105c12c824f0642096c18f80d104ae0f8416980cd1172137c8548928819b095c1f08417019a42a447e40d181a2124c12b42ff81663f12068c48104ae0f84854834503c2077c1f09057082e20fc46488c504ea071c2ed840701a2250c18488ca85bb215417f88ba84af0b7428c825709e5146616e84990bb9095e12b82dd082e12044458277055a37aa16ec1e103be0f8482b8257068a21ea12bc25705b9126601280130209095e0ef824b06a2095c1f08711234e1aec24c44e984e2105a1a3c71121d1095e44081e103be0f8482b8257068e230212bc2571156093c14384f284af23f412b8519049e0c7c27942578a32105c0ee84e904ae096472944e9849e0f8451585d10a32072c20b81e11202176c13b84df06423a2a240c48107c1137e27481e103ba1c34849878f0f0e067426f87f48a33093c1f081df0496174428c83471101146620b81df1cee09dc480424f83c2077c1f09057118103463c688110f1e1cc420b81df0c0e093c06842ff85fa0bfc43744998a4e12621f0c3e10a5a078428d936687c30f844844499882e07740ef851887c30d4c1f08521029e1c0417881df049616e429384990cf21a7441787910a56407a24cc4991181149e279841703c207740ef860e8a430bc41a9852109e6077c125841703c20774293860f9f360abc6f182551bb1149e9748789101e1c042dc85270d39177620b81dd03be35946ad82551aa914861a984170a5a146c0ee81df0c8e1484446452b838e070c41d809f109d149e0f081df0cea19e419d88c08a4318ec28cceb51cd6095474344f3882e07840ee81df1d023a2c12a8e5a89bf193c9c544cf806230ea127c5b90112093a16acd4f0546383a169c32105a60b5480b44cd9c0e386c1518d48895f1ebc24344a783464c5220bc89d004319cc8d981dd03be20e4377915d004a006c01080131082240445589050b5e105c468436b8e7e1e241b544a19ea638941578efc893707840ef835b20ad12660f081df06b227b2249c09f07c112060ef87bc86bb188c16d414b82960d7203cc01501660d940928663279a13dc588807901b111e60e784d70305105635286cf0d45102640287ea87bb0a341a043db8bde3db21e2c563044641221dfc46f14bd0e7622484431e6d0e062a285391bf10dfe1a98a5c86fb3e6c75a437b88f234aa1aec1e103be1a341a042dd873a0f820e2c7db12d5056e092866325b504ae41b88988237151c2ea40cd880e3ff202cc1cd0935009e38688ae80471bac363401d826e2fba00ac0150046220a00ac0591186009c08d8a0b002a053c08380cd038a241c382801d06f60df41bf8381078a23cc26f80f9097e37246d78485088230c44aa88ac819b007447f40ab8c7a0c244594023819a01644618c29003a046c295802706fa0e041df401d804e007401180150b5e149c1be838105ba30c40668059120e046c28c88c311e61264456868306ba13ac32b81170606220c0dc80f9097204dc09591630e6a1cdc3ba873f05b6056c142834320ae0cf40d3847d0dde206447780ab0462227a1aec6830e220d7426c840918510b7606690a907b60f744778883023623cc013801d004600542d7810701f20b721eec3db06fa0dfc4e093e31206210c4698907070215dc20292791ee90f6e08d83db11e5033648580cd0a4212dc24c40cd86a612842958519023619140668521120e18e42408415094e0f7437d84ef06fa0e0434f882909261fd2253c37d1ecd128633b849980b20dfc1c088c3078a23ea20ac5210a56146408d8645120e0dec1be88d3121623bc31c89c124f23d521edc4a11f39033608d88f30942126425780030a56146408d8645120e0df41bf8381121623ec37d86390cee129c20a88f71862033445688ef1416195c18183db2525129e1be8381099a3daa24cc05906fe0e0424c8907094e14ac28c811b0c8a0dec1be837f070240f47ae88fb082a23bc06688f6895f14ac28c811b0c8a241c1bd837f095e129c7ab44af8a56146408d864506fe12bc1be8f65099b0ecc46944af920e129e31c890a894301641bf838109330f14461448186fe3dca1dfc3bf05311116341835b209910268b286c6877f30c4240439f8dd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4685465f8cbe15ba12dc11904b5079e5618a8f03ce2bda105cdf31cae082c75047cb9bda3b141578e8c8b4b00fc08643d9806e1564106891c82b7056c2444387a4760f641c340758b4a01d41ec87cb24752afe450846a95771a7c2f64ab995022a744e4870515412aa62a88fbe954f37e46f783b51bd92a966f58eb5058a359227ecd7309fa35a254ac70f0b9a01ba549ca0113ce04f44ef45358a7214d47614a91806a34f2536c2eb14da1b8c3778fb4951b088c30948c991922cca47dc0d714c9103620688fb0576371a536c65d05d5258e316896294d3197417749718e3a25c2338c7030ce1299606a86f70c99191e2a4871d0c8d293683c831493031a2418a80ee913b0d8c1b5889d13011a1e3438340947f12246a58fac947322348a947e5812a1f9218fc31f26464c9c71c4a2b9da2198464c8c9d0772011a514c70f0c21283e0a181b501d20d02506c71d22c1282e07b8a3e94131a6c244466b8dc219aa4ecc1cd0305275e374832f05dd271e32e836a9253005c49449c19bfe38824aece1f12ba365a4dcc6f70e1126be224843c934310f422689ce8b5316a44c0c6870a6124a6006892892f713d432f853092e318bc233496d8886113469d496b81de41124b3cd151a32110468b496582ee14140e949638c5e03ca4b0c9610892112c79449619e4a113479e495f888e364a330c81b075d1976330865d0a6125761568ef692b321f407949558b5a14c24a3c0ef08cd1ae635786b906d524fe7ef848892731f6436449379a96122249ac3b91e2524ce37386f50c21163e2c78ae71e9e0ed47a5492f8d360eb248fc87d123d24ae2b7867c925300643f349278352068c0c2492582ea05a40da440d91f635221c3c3870819245648a899692473c741628d888aaf155c48e4293852614c2479c8f31ea12486358871c923b14e4892473fa6f61cfa48dc2bd1c5124662b090b68f5b02b40728028869b1eb41a6491385720af46fe4911857237ca487c8ff05d9242e0a484aa920f06940d980d89207006c34f82ed11fa23fe37186ef0c2923f61fa804f00c923ee15c82bd1c810fd6176855f0b1508f61fa823c8f5b0b143d648f99c2e398c1048e9c8e4711f437186e90dde1bc430a88b08a171c9c285872287ab143c2cb841d091a0f52393c0cb005e1c9c47c4723819601cc39188f9805e341a47bce1b1d42082473248f5858a35b210ac20f042a37721fac9af04e209f44d483f515bd23ce1628d9e91df18b414c48e785820a9c78548e594823c5a471c2bf058235da46fc36b0d860d8c1b048dd91ba0ae41508d8091bb363c1568ef291af0bf41888b0891ab2bbc46c48d395ca302c309482f8806009a3cbc797105e350a392c2f70e4923361c28f60847b08f4466895d15260e1449f48cd88020fdc4b08385154908f654a8aad12c60fd41c28aa6828f08f40a390de8c730cac41a44158c72130c20a48cb8a8a4c1a2f3c1a9202a3e9c2f383f08c3300ec30c443d919610f46e584471b5910f621d843d1b61232e4a38dce9193219c81447058e0a4c0c7e788e6918f020c0da45b38cf20d3c0df4127837a0c1c09343cf87a20f3c2d984aa918b035c06a889b036913c6377856905fe0eba02dc4f100b5214e2788852903713c440d483b89e220ea412c4f11049230e27888f8917f13c44b842e589e20b9200ac4f10029066e278819a917713c461f48b989e243fa45bc4f124bd22c62788b16915f13c49d2462f89e218ba102c4f104090436278810c915b13c47bc48a989e24a12316c4f10c59229e278917281df13c4077470989e21c22451c4f121e12286278901a8cff13c433f46a389e21a8a44fc4f11fad22762788ffe8c3313c430c46f789e23f221b5c4f10ded06d627881b4849f06f41a8836b049d226e27881610c312266278805b075d18ae28f862b05de4f34857489780a2088c85648939fe23f9a448c7510e36335230fc61f23f1192e28f864a871700c41c5488f8f0603f410c488d801a44fa445c45f251122264f7874e910726844e3487b80760412439ca3914990e3629c8035071921c60e58655019d21be0e189fa8947128c0c1486d933212cc4c8486b90ce2e145bc84bb14ad219e4338a5d09662952433c4b509822dfa251d22908cd127624e84a290c70c2c4584861822e096a42dc4d30d9a01bc30a85870f992166387911490af132c8d3485596260b1464348538072421a428c22700d5213e2a49250909b176c443401b8036004c0324849858a35e2423c2cf062d21163d7831690873a3c76d82af1be521066bb8d61055e34f241fc1ab034a2e4202dc05b24dd20ee3848182906f1f6c0c1456b89e215aa417ce290562380205dc0bb005120b605080990d3520a664083a2835b00fc0b0819f035a06ac0d4861886af0d5c02e8d4a904b14c433f858a8e670704399894c90430d7c0c4481b8aca3f52067c309019d005600a8844903300544dc47e9802a451a11ac01504691a2600a8688832b00540ca43cd802a0f321e3c015078d052600a8148818f0054063406f802a01ba3f3c0151ef91f9600a90128fb7005488147d9802a3b8a3ebc01521951f3600a90c48f7b00544c04799802a44223c2c01525611df600a91068edf005492e4767802a4e623aec01524f51cfe00a92748e7700548d24737802a44c239ac015232d1cb600a91a28bd3) (ReplayFast.packedGroup 6 0x1b342b7846f08ce4f7c91f438793f62e145928b8286af1c1c1f041f589121ebc0ee81f703ea0d343e642038406184a1a6c4890642122a101c225035b01a40d685c90b9e080c04e8097048e120406687cd0cba07dc3eb420380d206b403085cd0406429411d81f70f9a120405685c900be17449b28a6d20663e4c21287b105bb0d5c244423b8b9a089c101c5cf0b92225c9b282e705da078432e41ffa0fa1f5a076c0ed0df506b603485cd0912352c44b861282970a1c09a835c80d301a40a585d10e1e3f3418b85f3018206b404b8613151a234c95188590f8e3db47d68ea11ca23a6c74e8e9f07660e1a0d6c14b0ba21c3c7e68a1326ca23fc78f92a303fd052e03482030476122c24483c50d16033416e834310d206b47e686e7029506b606683430699052e29480d501ae41e404f87b11fd2403423b846f029606d445d81ad08ce18dc46089090b662202345c069040608ec06a80d700be122c24483c5013e41e404e80970b121a6c326887d0e46225495186150f621b9c0da8a65010a16144a343c5a0f2027404b80890b12161c2e48247019a1f3434d83c7084611f402f80d701aa193495187b123d60214805913908be0c5211dc069040616242c383c527760934244868b252a08ec9b2872284771224245887d0846193411d85308d171224245824d04a24eec11190610b12161c3d88fe913ca480c043847708ea11bc78f928d0656193431a846512b10f1603482030446418402f85870b92182c3069365120e0f143d88fe9254a0ec423a836b084a1a2c346900e884b480c43f43c58c1a182c2c39295091222e442d80cd05ba0d0c434834d91da4c2446842038406184a067c657019d0a763be878506c1086e54989fe8407086c847824500d202c418b90a50466173c396824300c23eb48e185e50fce4214335928d2162122c244887d1c5e1ec43d184ab0406239210dc069062e429410d8097044e07948f680d701aa076c3df8b5b0911086e245806900c2017c18b90a50f7e19ac9b2928d09120a748f6847d084a3fec10d8029046e0d0214ec317044e01a210dc489062e3eb42e791c308de2912101c4b108be4a647d68b63116a28f449a8f1a81f726ac113406985f6080c32280fb00d2027404b85d10e1e3f3495188ff1e3e28240ff421586b608fa07dc20300d21744605821501f5080e509806883ff122424592db08fa11547fa4069878a07fc8308069040600642b1908f0482421418b87190b220a742a4884a83ff0bec0ff821a85270334149833e84173a6447c8b5283ff01a40ff83c5013a0c5c1a680d701aa302c3228b3f03ce082c951856123ba11dc02987b1010a06d250dc0ed0369086e1e2809f043523e67898f1707663c52413c20b03cd0f16413825105f601a4605860d0c160f148308571062e25140f3820b1571209e17d882691ef4d940ae8614904f01a46058a1b042a01a21a6c8f703b5085618b824d078a41840f38343042a4a943d88fe9240604bc2b08b290656164443d8549069a358a10ad2a3104e082e1058215076623e250dc2fb00d218343058343078a418418b894520fe194c0f38827944a2a72329c3c5041623e441381e6842b085474d4069944601a419dc09f210a0c5c2f980c10c2646fc12382450cd6033419d8213067e03b437d805324520bec3298ed114360d5454c4a2380d22a0c84291bf251a288c0e6903714cf299c94c4a8380d20d6484291bf144501a6034809f062e17cc0608613048e091484791bf0426290417d86539d0a397c74c8653025e3c52034c2fb0c260c5c572806920c23ecc522ced10fc101a6522836100d2003c6454a45948a42c48df4a45839a291418b906104262a0c8bc8c8b06862a3c512d309153501a657291bf062e01a40298ed1144a2a3a545c4c11671289651293f31479289672f8e9904223c6a511c3170426086a50ccea507723a6a10dc2fb043521ce22f8486828b1c4c0e891a9013a025c04f905b0c2619ac2f18247019a017c06a87bd02891f8659b8b15167204f457b420990e6163c18f88d514322b2c10b82090fc20ecc7374a199432288a439ca1b144a21cc1388ac895072a0c5588aaf027a2a2a523c1430df524b638081bd217505162e7885b0ece051427148b5969a2bec5a58a470cae06f4067486990d222d4430892c852f0a547178296949b1e14041493381122934499429384720a4c19e4b6394824aba4a3c149005213844a34b61844a184a5adc0610c9a1a6c077847c8107020c11f49cf939e268482e843c96b313e45ac4963920e4a344b14b5988e212f425f8a5c96a72a3c1388ac2935741d44d586168dbf1f641b545cd83de418227ac5cd0e1e1b7c33e84f496930ecc49d465384aa194a1dac3b51e7525ee4bd836a968f03d41a64b25838610de1a9843691ef31541048c14904f302c59283b3042b38541048e60841723dc10a820a81370c6c4134095812a026c01448f391e6388a197c36b065e22da5a0c2070636084a59dcf951d32244c6b24b2598164a8c58bce9b07663a72589c1bd06e12c4637586c8811f00c404747559a6e1d52586c4890cc625ba579c03b1652041a2b5c1db0ad52bae28e900c8d3b1c0434e909f22e92b9e0a484a8866f0cdc076829c95bf0d9434f8029036a03b41774145805247f40a2408582920212560d11f062925ce3838972923b)) (q (ReplayFast.packedGroup 6 0x18fe3b783f08c5717a4136461b8062346a2f0c683191517365478b370af22cd22d9cb290d3e48dc7cc87e684e316bc1aa8af104e22ad22d7ca1704e228b22b7cb7308fe2da22b5cdd513de1e52249c70709262aaa03acea11d36394474e8e7500ea3a7a29cc5250d4114ae37782ee89d701a403544d99ae637e41568e9283b3076439091da893706840c0449386224d1200ec1bd0039031e06680c68903089418d4075876601d208ac30b02291036773892e87c3182c39f43c58c6618aa1ddd1b30fd108d628a823486d30084396434f80421a920a3c0b5028d0cee08e90b4866f1c4442b42e583ca15aa0ebc4ed227501260eb8048803b13ac00e42cd8386491a14cc40107750a4e1b282e4852310e442f408f8a72023a12cc34f1f6108ee0f087988417358c6f482c51d5108262e7806900361f34366856e83cf1f7445e414d857e0b046cc41459d3237a415f8d628287050c14940fb9bde37c46ea8df300ea3782076cd671bda0ab4746409d9d8a37b41628d6681372c5c750406980d2026c42c86f523521c4c2e88fcd11fe135426c84b114060744577809d0112025c06a80ed0016121c5ad849b120a22044b988c081db01a404d88590dea284c04e81d12352136404b855d09964234222846b16520534450409d80d2026c2e88a0303a21c4c1668258813701a407680fb028a01a4076861301f6091c04f808920b6178c5778ae50b7217848d484b1140642bc04d83170676084c1048a410b1e2a644968a88813701a450180ed20b6178485780fb013a1efc04d40fb80d203b438981e704160c5c07d420b80d2495c05686130b9e1c4c1e281e100de0a4432641e780d20744076905b24ae01344e9861326ca173c3898af900de079c31f831683cf01a40e8905b13a6184c9b28ae50bc619ac3df8a030e260bb417d8a2b03cd03b6076806915ca182c50191a903a2225c10582070b0e089402f823b0112027c04b824701aa03343e6864d0c36036c4c08299008e0a7c18a8545006e3e8422f874f090e138c3e28469091a107c6358c9b06d232aa14cc20b01da182c0348a03112e161c112805f0476091c06687cd15ca0a64389871d109508ee034806124ae08ec0568337004a03341a185af11562184482433780d23e0c92b93a126ca241c8d487130f9a1cd445c887312c50a66034871303c21f3431685bd0112241a105c0691406225c076860b0b9e074432285910abe0a6419b8089013e027404b824701aa0f8418b80690e2625145728a032352103417d8315041628347cb43378b9e16440348a03112e4d948ca8069062e1c4c83f860b128a15c450182fb0ca62724540895715410a6607685cf0b22157c38c80691406225c57281d10532022404e80970b7a227c2408337157d12062c8855f0c8a2aea14cc0ed0b9e16442af80691406225c9b285ed0e322ca414c430596722cdc52189e9166208860dc8a0a81db01a453887131f9a4a8c47f85711406302c44b80ed060a027404b8221040e089400581ad1f5a109674e8e9b1bd22d2475042218ae201a40e887131f9a4a8c6058a03112e03b418280d5012e027447f864507c201a418b8a030441103622f8af287c34b1456f430580d223fc53891a90e26495c9dd9365015a0bbc18284d310b619343b3842f090d0c160348a7124ae02b41288a03049a4f441ac831705f6209c5508a1d1502195c249422185f6209c55189c910c62a82076c06914e21bd40e88305013a025c06a87bd00be228438c80ed0de614ac11040ed80d229c40e88305012e035404e87bd00be0c6c076430580d229c42ef8a0324ae02b419942eb85820aac70541f5860e0c144e541ad85d641f434f406983ea06b4034831b127d0cce1268387047d0b7620691ac84430ccc1254203887e26bc7ae41f5844206b403482031fd2184c47f81f505ba34dc84281ad00d2088447f81f501da080c95282210bc621643d342dd8ac20bb46a581210761080e034820304420b74076c09703c2027434f836501da243a16ec22100d2080c16e8387849a0cac128425991ee0932110c06906ca088404b81e1013a1a7c2e785c90cba06b418d82ed01db078406b80d500a203b40da4221835a08847f4812f00a64d942e7806903c2172432e85d1063619441768d370ada420411987cd0486096401d8b3a844301a410182210b9e07842e4865d06ca182c306862d26ca1f342b182ec844308840d685cf00d207842e4865d04064d9417683e10ba22b941c3908505b90e1e02e838687c307840348365251a4d948199299115a00ec3d64221835a080c0348ae50486423c2e8822126ca1d541c3ce71061e3b445a988c884430d6416e4203835a0c6a0fac2df05c217b20d6c069035a0e1c04e80970406033434f81f507c2109430988ff04420bba212c4d3013a025c34f85c90cba4f321f0c4d30f6203342e683e10c26161c12589e5051e480a0fac1ad03ea2d821f0c5cf0b92197404b809d07c107d62e78069040603342e4865d070e025c04e81ad03ea0f867d180d701aa017c56f43c5a6ca1efc9e6438780c2017c0d6821f00d2173424487af03c2080c12487991916480c00f87b1069a0a6a14ec28f0f99080e03481ad0912080c2e8821f0f5e078414e83430ca2198c2458ae500c2017c11285b905e20e1c95784b1078a402c1a692a510cd0f160f085cf0f9a) (ReplayFast.packedGroup 6 0x159e2a687af1862189c8eb88190b96159c0d3417191023bea0b2c17102ca06d2487c00f187117c617285f09213157c45f466592f61992117cda91a2a08bc6ae49058cfa1b1a47cd14b1f5e18c48b748ed819a174c47648f38d3e0bba476c6c70dd624aa472c4310a8614ec7b148cd9c5224ec7a444a18dd21bbc4bd42eb85d612821c5c431071513fe7e184fe918f1904353881b1031220644093f085d70bac72382a71e1922f637486ef0de225ea24dc8f3093639041618d489147259c4b68add1a711e5e5ac89d117090eb645183ad0f2d22d623291ce9133016c0da8899016e00a203fc07f118d1e5e4518796913f01a400d893891071f647fa4869930609d4561456988ba15a2433c06903cd209e4b08d8b12be36623e4c59f1fc1020604083d2885310a493f47a98c82190c2984099814202640ff473793d22bdc0688b368ad31c742dd43ad847214c202bc1010e6d010e02b804285db017417643ab915214c2176cd4b07560eb42b482ec84df17bc05e826e8f2f43ac298466586d6206c33247658386250a39fc2c11e2d1cb64918e128e5703a414d47238ede0faa390c34506a62c8a350cb5716be28c44f945b396720d54521458d88be469a2a9d0291665126e16089b088d726ec4da443d8a0610f4271444b9186046a115c7650455007608c801c88273d641578f0081ff03fc07e89bc86ff1ce409342fb8aa61e5a138c35106fd069e35886a70ecd05de88283ee82e7069c24d416b82ee05ac0da408d80d601a40b983670aaa05cc1b2808d08d6014c6338c5f03fa31544ee83b7076631bc605804683fb07f40b9c08d08d6013c0358039118a05ca11ecc31090d05ce03580690b26023406b8039246e2ca48bc809f02e6104c869831b0f9208f44cf92c108fe141c37287e704e108f60468039246e01ac0348593245211ac027805301822ca48bc8b0d12de0bec3778f33119a1f9c11e844a882705cc035808d00d2164c23580530636104c17d872c88270234235806b00d2164c029803922f22be42d989a9061e3b420b9c08d02e646ac209417380d60234034859308d6014c46c8883063616320b3c17302ce06d2345c36501d2453a342c46924911946289906c8c371a1469e40e981d2286a225cacb0d4110f61e6836a8407273c21e844b040517360a085cc865b0cb40b583608b9b13444ec45b59b2a38741568ef48b5f093441382508b1b0e0475245119ace10ec6b744e99ad222d47664413863606da1c0c5cd13362a7c2bb8aa0842734b477241f5857e0ab474541459bd6201c755408d811a07d40a28087049905160a2806b251a00f4498808d22362be459491c31c0a114c39a85150b5e0f3a0facae5028b0c3c0a281f5025e0234275855522da23e20a2c14509d60234035858d0b6905160fa812f028a227a105c2c5152d07d60a281f500d64d949468c6710ce21a20fac14506363a820a2c1f5028a24c427588e500d64a340fa8145007a023427588f909d2104c2a7920f0aaa0e5c9b585e9219d07d61878145007a24c4605831b15ca1c8491b8212828b21cc0a241b7917a082a0a2c4eb028a04bc472814500d613ac3288145025e0c6c275872c828b01ac4839365251a241427b81b71f0613ac0a2888311b20e6c0fa420185720a8c6f341f5910623b439f87a903e90516035890501820c6c2758e9b1d4a1c8c1c0861b07720e243cf872b0a2208049438243028908061eb916d070a08043454905861e01ac060831b011a3a6c75283810c360ee41c4879f0e561714288c5111a4916362a3858d14420e1247cc5c5049914462888e748d173a6c6f48e9d1ca21a2c8b848f79bd2358c1568e888b5f16bc1e948ed951e2a7c2008a9c91d7100459648e5a2da1552469c33104a123062c292b8917b244c69e82bb1aed194e5768652916b0b146f748959be20b146b54685858637f2046c4eb0b260c3c0464651912a1a12046c8bd011a22d401e8c3d16523efc90b85170f62498a046c08d025e13ac328812a917b2b9445ac08d025e13ac0358651113f0c6c768889e915b073449e48679652219c0354651a7c6225432848ab876636e2328caed0ca1227e7908f311c36225e10b893a912b495c058855491030aac1608e0690ff14ec877408d811a21ce2758592811b0c3c0464869922235b2046c06b1652241c946936510ce023461e831b0415023604684eb06361c8a046cae50119219e82188ad10f5217e04e879507721e8a3cac7951bf1215e90691dd0bd60bfa046c31b061e3a6c7508ea51bd2349474f861b077201cc8b8879f0e5601ac060808c9083467c124482784620d823f4c23b2792322a3eec0e710f51f5e1f683eb22da068c0d7815c8f630e1c14d47ad870e488a3d1cdf31ada1e661628eda8f2b35cc1628eea8de72d1c42045afa51a457c1f84493806e1bca138c5af04e21e544e68493156509c62d782710f2b09dc53d89c314ea4e4453e476786ca271a2d7c5af04fa285a3aac7a506d5186e01b861a8e7f2a7c18689fc8d431a84559472d9da21942391cea71d363a8475283b9240d1c867538d251d423a9474e92911bd11a16342830d14951c66018891c8de700bc0198d148d4b04fc04143a1a20a0e8490146a1950a2ab48bb89cc8d1b3ad46b2844d1d551a2e7f5922e8ca723ac5994651951e09f459a44e9804213a2322c1a50301))) (q (q (ReplayFast.packedGroup 6 0x13842454413882638b2270c1fd00c2014c45283af254a0bfc18b8715090a0d941b58467093a1382285cdf713d63afa1e1cebb065f27ac6f9421980a603e445283b108ea07f410f83af22860f5c96791df0a72019401d8011122e4a6c8b0832f08fe0864474879507862daa10cc207062e08643da8365111e228c101846b0eaa371c2858dbe865f255c098926b0e2a0c5c1b282ef065e126a2f0c3630529159e119852687b7257c1ed44a1914a477224cc2490fd20bea1c0c1310b66051207dcc8b12c604fc0e7818081f3128407d81fd043e0e0437280f9062e20d40e8849911b1128607d838101f2172c2e981fd15de4a942b292cf23be082c030821f0dde0bc44e88317094212143d7807914220744314848b08ce12c48148b83170215dc3ca44998dde19b4005442fa3d609221c0c0fb03fa087c02f849903a2159c4e1899f0d821aec24380cd0702197c4838819085e1bea2b3c0fb0cc2126607d81fd00be087c24584890932197c48784a183c2211224cc0fb2396122423b846f08ea122c0fe805f00c2172c2e989390d72033446384671256121618b923f2799082e2b291dc81f7082c07d81fd003603e42e585d30932121446c800b0e76159a242c5d30b9603e407d820b09321b940fe821f0036236400585e9090a07f437586e5043e236c48844998bae07f410f801b0b720bc402985651422274403283b123be00ec23f849911d218a4422449993ea26345b481c3080a205a105c0fb03fa087c07c926b0dde4a6c00d85d30916122424c88d9063e002c2f4873b084610bc7aa8ba3005200ec10544998dea006c02989d1118e01946f98edb007623d207dc6650e2207f410f801b0d5e03ec4dd43818e22172c2e989730dd2128498b40fb8e224a6c00d85cb0ba6014c48b838117ca03ec2f086a7093103ee07d899c8bc3178436343818b96174c1c0466583fa087c94d801b0b96122c24486650cbe206432d8423085e11f45d18029036200ec45f87a908cd199694d801b00a6273448b86e70d5e2f9224cc9210cc9121612186c101f6099a07cc0f909321bbc0fe821f10ca00e412380cd090a025c06b80d500be274a242c24523f61eec09890a90909159e2b38316890b248c242486583fa087c24c86e50dde03e44a58061062e20d40e88f830cda2c9c9b280d90a0e4f3405687350d820a346454835891612240928c310f5e2194476835b1069252e24c80f9129642a45218b35166e27a43818a7892232444243494b803607f410f85d312461224242800b0bd2244672483168f7700e40fe8917043e0064293466d8162008410f806100be1fac18b823315bd1266336871101f21eec35e835f0d5e078424c86858d0a1bca3ddc1fd043e1c4406689ba8d5f172c2e986af136919b607c848b091207f410f865f0f761ee402f8385121e03343368910921f206432d842f08461bec9b2847c8f77122424585cb0036248c40c87a9090a196c21189c9117e2e8c8a984668d0b105c13b88e0890b07f410f82071d76395c7638df3121e177421c874f0d0a1212084c01b23de065207cc9cf01f2042232cc079062d0e063608be5127103e61cd82f121522cd459b89e914861c0c4a585ab01f21eec596847f165d04260468381139e172c2e982f100c2042437786f515de2b842b292a510ae0c5c09293cd03c248fc32c848b118e119c258855282130e04030821f139e014c2e585d305e2272c0448247012e035c06a80cd0c9a260408486bb138a31d462b82c1181d272e2e585d3120e24e44688b3313d21c342d5848b091211bc07a89ca92731b0406689c48703273c4918ed70702081c49c490f840e243a4e7c5cb0ba604bc10f89cf13a22774330d1cb0e22014c4f282470d5e3e0c33049e58b96174c06689c513852776388801b139204c44e280fb04d9273e097821f13a2273c3dc93b88213035406b8053021213c44e9cadf062d04268f580850211273e097821f139e27460978aef2286002a4e7c9c9139b006c029848b0912019423a846f007622fc4e5c467118f1ac446349c986ce04c24e3c4770911271635686b712f6206c8ee49c38e22469a473c34f23d91ed647387b493770c5c2e585d306ca19740d38972869f42041a748e78c76024a155c8e71c120aac722434f869e017428992e0936b1d9c18b40fb8346141a04ec0fb127602723ebd2030fad26c6144811a93571a9c35888b0900b201490145278a4e099a4d4c3e7125e1382476c5cb019a174c24488bd25b623b24cdc5c5049104f658e813d170925ce45f88ec92230d0c2dc835f1221024e049899892db229c11f496793da1f441be4963826216cc6f58eb5028a0b1421c806d1ac925860e78083830e40dc04147558a061d524afc5c5138920ce76e843f1edd159e24391650acd015e081805682cb05944194959814200a2332c1a70cc9255e49187a285530aa40fa8de6928f2b5413b8b809287131449fcdfd12763b121a7d08100ba0d3c6b88266927b346c4038d28927337cc49d8eba926b136c41045858b0a29a418b492f8352068c0c0492d83ca076a487c8071be51fde487810b0d3e039417745f18bb61fda05dc5f106d502de05b80ba925703340cc81030fb51dbe3b78880924749ac7c88b34923b0fc405b85a080471b94011491386a2290a488cb35148642f4561439f8dc60e7a440c3a70cbd) (ReplayFast.packedGroup 6 0x164c299807b044a088c00f828903a2408411f833b04a2026c1a1835b06b2201c23f8816813701a42c9853303a2302c14493c7013501ee03087350c9a01ec92b409b844a081c1118e9b1bd2315449d809b254615849679143149a13da435cec513d637f2432c6e5162110ee21d88ca8a6f14dc03243ff966a260c1ff8b2a90c3174407140bf809a02fa42ac977128221844cb484580a6454a41ac1d1133d20a64358684903f15844b7480780d22064403806913fa2e2452c938f170d1b6e36d9050900f09dc403481996d209dc567481780d2201c13b89fd17122dcc5c3939114b1201e56c8ab710c22752400ca590802295a2c0c581156d1fc603480f88a9f153c07147e984ee2b6a3e8c00d21ad1f2e38582cc8f7701a432947b580d24ee2239c47312d51e560448ac08d8b1b9437586c48e7f1a0c38886c48e671e848e7472d94b209dc513471590aa3c4472682ad1ba51abe792839d1b25192e289864a8d470acc23e469fa6fe2b7a266c8dd09991a76071824c847308e4125468d82f2253a342c27107e6295c5c1835713f519b68bf89fa8ccb40a44c942a7854e3582330c1ef228507d66b281f51bd517862f088ee8cbf0f3c254462b8c5647da32cc7f1132510fe21f8f228c570a0440040bb918602ea2f5c4c11331163e6f98ead057e35b20a1c01f028608fa2bfc9fd0ad70a044a04565a022266a15ac86d1325040608082b48a4f131478e40fb851a03ea1eec14d2462212a116c1ab07b90846108822c89c345ac0a6410982be0422257c71111b50c06010862a82af0c042588156894f17ac440442989a210a224cc09f115908d60108234890b077c4aa4441803601a44804431803601a447043f3a78e4aba1f6c02513010dd61ba8828802b0d9400a43eb807e23121eec19f11350e2e202873287032a54309437d86a61a72180c3831341055e1c189ae82ab09bc0ab81551a21040e0818101005109be6c48f1902a634c20bbc17704dd0b0e0f78d4a856f07bc13342b583ca076c351423da09e0c020a6c14d047a0ad448d8d42856b0adc15a8d50829b1cb40a68e2105863502159c6e311790aae15589bf056e0aec71142ab937e1cfc70d423d85720acc15d8da683fb265c1408b8683070fac25383ec82b7153c1ca8934828b26641408b888263248c24d40fb94fe00a207ccae501c503c685580e38902027604680f9118203ec10f81fd01f2038c123928d026202741ac89d9062e056c330847902e203c411e409d81f6038c123824300c2027410f81fd01f20d840a288d926ca4a3448383170016275c1ee834103c20b8c39a836b24ae1c520a2c0f901c604c4121824701f6018404e821f03fa0e041b09365251a241c178831713ae0f741a0873505c6495c38a836b001639c4464413181f6038c02f8061043e03e4098903306b202b440f814502e312bc18b414582021254326413181f6038c123928d0486018410f820703fa03e41b0806d247e0c741a084390dc21bac2c6838525e6194c0b840e383fa149c06680fb00c2027410380e3013e40cc39a892f01ca040407393b906fa1f2c1558b2d088224fa071c0cd01f6017c030809d01f20c5c07182fb0aca14e424c40e386ca0334030810500da48fc250801f01c612142bf8c8a81f70274218821f040e07f407c8317059e0fcc09880fb048e250c21c84e1127a05146f68e55005e22247d04145900e15ac1c540fb81f207f404e8183062e4a6c2f4801b040e04c40a280fb0072091448b869f009a14e44ab8967039e229c14d4145a53617a400d82070076454c085869f009a10e40a287d1114e073c22b89ac8307081c51c81828a4f19b42c740fb81f6255a1f9c8d90f6a3d520c1c1830b1e29ac46c4183826216cc0c1438183c21a1218fd153045f05bc0b188a082bb05741f941838d1a0e0204ec21f0a4e090c3f58267009a454c0d181a9048e07f407c809d06b2060c10f85e90cc20c5a04ec0f90a4e0d8418e821f04861fac133804d22a602d41238431040e07f404e831f1eaa124c7d0874f0ffa20341628a970cbe08ba04ec21f0a4e090c13387eb009a454c05a820703fa20342d3809c8a4f087c32c8039048a149c3f585e88cb307f407c8249046608c432c90b10cc919b618f82c11ea9199610f85e9062e19847d48fa504da1bbc9e68539053519860ad84d70a72121c14d87ae8cb3087c01086590f724d9405892570c9a1bbc48f4659840e29042c788cd167a10e40a286590c76261c1408b4e8cbf0ee4455465993120a045a845e980224bc229bcba3090d10c647284311c6a14dc71845a793060a0459a409d91b202722b2c08901ae035437d831501d101260398048890b0384080848489c337bc4038eb687b7450c1ed422b96d627d44308afe843309a41368245125d02de05b83f083fb03e410c85a72572086411580f915de4a940fe8565259e477c1058ae10dd61bbc27085e901ae19622f4cf83251a4eac24544e1a54a07f403084848943025c47d422b8432169c07c92b90455104e1e18d6d1da6110c75d422b80a6019401d821915de17bc2b291df041607f4103800b11d20f0c4ab847f131a2da42028b2c843303e4460821882e30f0c0b88243082627ac7208de51a42377471e84e704aa08aa10cc21901f2128427085e9114a4a522f4c1d10cb207f2270c0f90432128423b846f08ea)) (q (ReplayFast.packedGroup 6 0x33d21ddc2070119041e04683bb00ea0eec23291cb0a921bc401f81070a6e122c85491d68777472c1f54107807e041c2f4807507750fae9a081da8777035c06a85a5076324b42d443a3922e01442d443398a9a14cc4d5430d8e2641d2171d0d916f10a0e09f88f906710866911814c84230394339914a82671b8c17185e081d71084264919881c3070c385857b15fa0c3205fc351068a28ea033c91d241d00ae1218218800b0ee466d400181c20a0c7878f0900020ee41db83ba80030a0c03380011e2214842d440019c2204cc0178d2f0066361c01b8f03000200ac070801b00ce39741418f0f0ab2083429d8f09191a17dc2c187fb0e2e1d6c002825321da3c1491d83a31e0e0f5c03e80eb017e179c0b689b88267019c72e82831e1e1564708820d07623c22070c0671cba0a0c78785591c22083478480e11e0a0edc1d882831e1e3c240708f05076e38446468033005e361c69780d701aa3a5c04686f70c02017c21886fa81c304cc781803d01c104ce0338e5d05063c3c2ac8e11041a3c2401b83b90761038670880671cba0a0c787820d0a76323449882270a423c4409992e31b22361c697921701c20faa099cf0905063c3c4988067044e14847888e971cba1d3c3a987fd0eb620241088c7b1d063c1c0ef8087062e04cc47943b19d2e21fc66d42838b760a0c03a80671cba38441d891710f3e1d642968e96876300ec78483b321da3c12141ce111b0e01d493982b91df1077629f88930a59019e141803d00a2019c0ee42839c223a5c3258f0f042e3c0c49d864b0d523c3a0eec08d0c963c3c74b86b31e2217e4708821703ba3234784861305063c141db92910c36261469784a11b0d0a0e10f864b1e1e3a5c3598f110bf2014470882170ada0ec47ef91ed11ce094c141876d0ea248f4697824110951ace3598ae51e051ace3258f0f1d2e384410b893b0d530ee4784464b8446023230dc53b11224b8a2e5ca5f1fbe239a24bc497220916ee6058f028a431fc403592731c22087c78785211d2e397440187590a5a48f478192291a5d14862908e5d0aa3087c04645219d2e085c29d85591e12336c67583b907773c141d28f02845b2234026800d045a05b445043979b220be43a8850d17950b4655288e30c3507262a4845d075616ea02ac2d1072e0eec04f93c7013a42a459989830392015459a43bb8142027c9e3815b21da14821cbc2d1013e4f1c0ba809d215201544918f3085a3027481741a7819a20b40b9409d833202342e8815b02ea02744bc8199215217440d34199a15202341af80cd013e1df453381988557194c9528922834f056c0ba809d06be069c41089230916119415541a7a152136c245415b82b6069c817855108c20e5a144cd8d1de20ab470c41a786be09441af8f2f21a5066e3628a2882eb0d7c0c281751e5e42a4245417580ea05d43d0819b034e22d441041a789b61cca0cdc64b044a0d7c0ba81850a92162c2af8563013202849e78289049617a41dd8c2127ce30a20c2c17506be033485485d30b961aa435d86b10d4e01d4491815b10c242dc72c88b10abe066c0d38669034a0d8c0ed8c99030a48cc6338c8305a221e2354c07502ea0d7c854892302b62184155415b82b642aa34dcebb1db235b476780351055192e0ba85928c8b06ac32243ab8d661aa438e83aa82b748a40ad439781420e5a2efc98d08062d9a149c5490c9616420bac5d1090201561af88590dea219402a825100d205d40b4885280ab0d7c36285df10ca136c2f185e500d2092c12887c3047e05d40b48c290c52473c11380bf0526015230fc345163117fe2f492888b8f1a8c24345a9844e0232176c2ed1861163601791e524d114ce38785490d4e171c3058921075510961bc861e881b17bc1f7910504d50fb6140840507c10c3613e830d06e10e2e05385db04f20e2a1f0c1c10e0e0c44085d0a101a5009602f808c8027004c012810a86771e2c803430189261c620e5c1cb10dd0a6602389eb053d05f674d89eb1bd101d66058075011a0894103806902fa0a643298f2107c2386a14cc17d181601d40468223044a081c2b8914301664a94180833b07360fb44428069128e10649dc829913fa1c1458343ed9d3637a41f0c3fd13d50cee10383f100161092180c08d0446089449b417d80ea02341118225147d050e9e38e9b1bd23a8c754844713d5026e4f58c1480eb01d404d8069051201a412682490a8e175436089c280eb025c046806900ea14cc32640758286074406a809b013e092c0be80750a0e1b843738a0f06c101d60be81430136092c8ea80d503a205f40a1809b011a092c1a18c0b013e0894111868b004a1fac03083610ebe283c3c287a5036a0bfc206869b1f5a205c03a417d811a035402f81d10112302c1f681430136092c1a1822504461a2c41a89c302fa1afc7d685ff0455050e0348547013e050c388883513861ab403687951161050e03489b08137074404682250446077c03d809b01aa007c02f80610286144c28e851f17f60c0437b80e91ff208fc120904720ee05320a1c09b013e302c0a180890dce0c542c6806c8287023404d80d503a2077c03d8241044a01a437b858b0a92053204dc08d03be01ec04d890703a240847c1801f03be01a42a3824307c2322c0a1855f067622920a1c5ad0486077c2d48142867722fc4e1409b80d2) (ReplayFast.packedGroup 6 0x2a3c0c293b91c1a089c0f28736805f015452181bd0ba22cd438585b906de1e3440881ed041a18142ec802f165508362e88b350ba6083435e92dd166e06dc2bc839514c5083696e8e98805f174459a85db0bea2b0c0179081216e090c75841ed837a28dc85e86d70bae1764561862316562c5484082290c4907762e881dd01c6015448941dd82b6244a0c2c1dd03da06120eec5d1166a174c9dc8281130602c43d08368830b061452181bd0ae2174459a85b903ba213456141ed830a244a0eec185148606f42b885d1166a16e448988870bb242dc59585632285075e59c84b31661049e0e1835115c6049a0cad22901c506066cd83b91b45055e38580db8e022e22064d1530301031612882150499021e38888bf0a0d00be8a1856d22d9001e10b81571b8e001c68c92291ba600bc6df8dd10bee00f412c911b166a11041db8dbb00a64b042298ae71b9e372c2478b7a805f37440038d192452374c2fb803d04b2301c83d85130a2a146c8088b35076e36ec02992cf032a021463b85e8800f354401e8dd1000e081c10692371aad001e6e380071b7e37446a8853b0e4e35da003c03d15ca374c12a8dd11aa207746e88dc70bee3544017803d1b224a4417c874f0eae1d4c6dd850f0b3e166c2cc875b0f8a1ca43e0880900a6357c2e081df010e1a4c01480db000e0e4428991dd23be11a46e5841f096e106a003c50f0a1a10e42298dcb07aa106c20e83d708d212ec2598491081e297c04880c50192355c00381d703d9085e10b8db0827304e44cc4259842e36c40ab8ae50c25085e10b8dc684ab38146e742179aa235dc10b8157112e374210bc3b902ae37420eec2171aed055e6a8808d181636c46e38207044635dc6ab852d0e9e1c5c3ad8157254636ec1d9804b0ab648ec9088dbf0b8a357a0abcc0b1b6235dc1118d570a5a1d3c3ad820702ae374c00681dd1a3209146af8255241624646dd41dd82ae374c1118c0b1b6235dc6ab852d0eae1ca41128dc70ffe357c0dfc2430299055e11183d7181636c46bb8d570a5a1d4c40487570f821e741038545006e371c60385b9127617ec40983b303ba17042df8dbb1b7e165c2cd874b04fe055c23b82591a320944065834325ca06fc207425987ca249445d41698a8e39642c58909114903ce034800d02d21f1c30b8713043e03cc0d384b104b220e4124834307e6196212cc243048a1c4c372821f001a1efc33585d100d2117c228845d09120c5c09293cd04b2126c00489a904e5096612185c900d2006c2b28805094e0a720b4cae5043e003407987bf0cd60bc42e884390b72081c034804311b21c4c422805308a2117418b8065122e271c9e6816904860b420b4c4b100d2092441c834312ca0cb40da93a3086605a41e141a7922e47ec026804f124903ce37380f282d3072c332840305c62e12083c997128228c44c740f38dea185a021c6170bc62352006c0f300860034034860d0036216c034845d020e091c3058089244e0c54306825881e7161c0218089001a489c0348107062a006c305848709ea122c28282eb048e151c30685c910b60f1c316843d02d2069c05080f3113222e2175c043011200349138069020e0c54305860d003618bc42d4043801a01a402182758bd2222a09cc27515b5010e09c8043001a489c305860d08621c743168508827304e4021800d244e182c3068207086218bc38e862d114627ac34b413980860034305860d00d2006c09c82eb04921b042b4885b0c5a498a175c5470086161c305860d090a090c38e82598c5a0bea09cc043001a489c2c385470c1618342dc820700d210c4317871d0c5a0bac4c18859076604e413f8d46827301a4258801b0cb622744be813908fe263448a846b04b223a209cc999096204e44c942eb81961bca021c00d0cce010a12cc5dd0eae1ca42a280cb0ffe265c4cc897d04b24b92021c06924e6010a14fcbf9058a33b2021c3651f5a2fb460a82c51941003600680692535003617585870a8e182c30680690036172442d829f075a109c1e98043075e00347df83eb08ae12241e38ba2875f0ebc08183eb2452114c93b86a30911010e305860d00d2006c3cd84c71f8a010c23783a90e3a06a40d1810309450a7e175848b0b920bac2c3829e885f0acc244429f8c162164034801b0a8e14c43068489078e0a7c41443eb907e25c21d6c48b05d744843068507033e06840d181a505d6121c1f585870a8e182c30680690036172442d83ad12f622e41e6842f1f8a40fc864801702be322a217d105085d10c630680690036216a175c60d0a0e0694305806900360bac37483eb0862191c034801b0c1a141c0d282eb07d6151c30585c910b619743168317109510c619c84ae87d7183428381a5033e448430580690036216442d82430c5a1a1c1b042eb8c1a141c0d291210b0e151c30580690036230c44e836b0a621f6417583610c1a141c0d2860b0e3a18c417d42eb8a8e01a400d85870c1a141c0d2860b06d61f6444e81a322420d840458069129e1a3c645429f879a19a4805418f88ca122c0c7806c853305ec365410782f6117c8f78f84807f30dc04487690b7a041c14f803f18ea0abc629403f807e05e408386ed0dea1b9c378824711bd00fe083803f0ed202242de82ea807f1da402383bb01120a7c08381db0a5a1d5c3ce803f053210ec21c8447238a)))) (q (q (q (ReplayFast.packedGroup 6 0x77c43181390e1e04ea0efc0690e5e0ef42b881df10c604e20efc12f0ae201a42f984410016076c0ba864f017e077a0f8c5d1233a076a0f3d175211204520efc4df0779076e01f85d10e1e1b7c30841bb8e26048a0aec1190e1a4d42097c8670aa904ae901815c800b04ac6d180051816366a095c0051b3600f42b8812f025636946cf85f7187a38140038da10d2a09bc1db83a51b3900160028da31b3e350c6b283b9112d00163258004830317dc1ec40059aaa35940c08da30ab2350c29687510e3600146cf4181890235946aa8d89041e350c296874f0eb606040dd8d9d1aca05441d98d9e837709fc6a58fad1b1106066aa82532286482c9518d9c825f350c0978d9b00ea02346cf8da3040e0ee449d412f807e03340aa809701aa023406b91ab0c9a03a417d412b9b3e0604095806901c636240ed92dc825706046cd81bb025e04aa0c0d22715ca06020ddcd65130609ec49d8d42830306040dd871300d235946cf90db025e068c4c181510196448c6894181837601a46b28d9f025e00244c180cb02a2456c689412f9b3635940c083b3001a04bc6ce41bb9aca367c0dd89230ca60164840815103b701d40c041bb9b3e359409580591386469c45286e5212a42dc0c081508257366c6b2862b0256169c0c083b3044636748a192a280e703dc03941b3816208c415b41b1846209ac13381f10dd601dc523833e835712ec33b8789101e40d20d2c4110a0d026e18592d281270704304903881230d6c39f407784620922039c3071b11011e29f853b1dd100fe02381b3034a0244049807301b200fc37a91f101361eec7e280771fda41ea04dc091008e118414f8c248127011c37381a523e501ce03983670dea026c37381230f060d9443c81170122011c0ed81e50dda06cc297845b08c206ac11382f101f20e9436183f101263e3486a41ab8dea026c3738123008e06c4378854b103e162a04dc36700e6026c0e281bb0122011c1b181a50356077c2e890d7001e322c22d914106c1077e04d807306ce0b8c0e241bb808e48a40ef409b86ce01cc03485548123446c023407385661da4023d1cb008e15c41d8404781360a740238091189601cc5eb836706c6480c6718cad077630b4622858d029e02fa048c07300ea0d9c0f3825080e702240dd4047853a026c620836706c6480c631804705ca00fc5e2803100e6098c0a780910e521d5c02383bb05510b9662b8363017e2d0c322429d853a08a404d83150112092214ec229013600fc124409b853a026c1b3807505ca079e31581db03ca06cc00681e685cb01d41b3862b05c71bd437386148137026c159cbe7056633a463a82c5181d0ace62982ad181d0aa62ee8c0e8137026c14e40718a8a00c47d087570f3a0dcc49d875310121ca43a787fd25ce01c4267409b877601d402391cb06ca17fc7d6843901350a76154818f185a011c68182a9053a31bc0ed852d0eae1e7427392f319f10aa66168c010552340c67482ad19110aa661682c518010a765eb81bb807e0c52038c1bb1fca01c461a84cf0b86130c37e8a6f0e864682145c46f199509f63858b1284e701d4032426f9672066c59a426386c602fc62b41e783ce043c095426187f64b0a12cc5db04c10956298867d11861b2211ec22d22a508ee01f88fa845b00fc116417d8e2205f211cc7131f9904ce3778132846f0e0c18042178b9e153a02cc06900b1085603a8902841b49442c2420580ea23f2009c0130fed07b60e687e483bf00fc49941dd824625120dfc343055106b627f922e82fb1a044a4415580d2094402c824882a31ed4434413b8b1217441b1835b088a227c11c83aa8247185c006861481cb10ac24140c78c26134c2c3853080f701a4004405980b201ec0e88245204101ee02c81ed0b5a01d4046807b1b56038c70682430462138203dc0590162077c2e9824504664a34046864d06d2122c244936b081a38ba02cc5ad03da016403d8243018e36ac07190670299031e046824500ea03942d4806126ca4a3412180590b5a048c43d808b247e08fc19e86e90dc206b48d380c6824707b40df80e580f616b42a785d480f7090c03d805903da16b40ef8075011a2b94526806100be038c0ee80e5047e022c0a640e5873e077c3418237067a16c4363802904761c44063d1ed123d02ee0aa826f1a6a05446c9407b80f6077c2d685d30d6e1ab43b3824500ea489c04680e303ba081c131800b1f06122c21c8083a78e05f203dc245120e174c2d681df00f6135422d842f117e4d5c0ee808d00be3dfa03dc5d30b5a077c03d82b3090d01ee35b86ad048a16b445f90ab09163e0c56380bb03b9016604e824300b202c41b381cd03be0914119808d0c9a1bdc09d405980f616b435282450486016203dc20d00ea09140e685ad03be0e6404182430baa22942a781dd011a08f47c1928d120e081403d80e705da121a041c245039a16b424181230106031c05680d8818f077c10687db011a09140e685ad0486193411f80c701ca0a2a106c5ad001e00ec24c823e8247073400b80af024625b2041c243048a07342d684dd010507b62d6854d0baa15342d681df0d6207b429887a9041a07943038263048a3e0c245420d8a9a077c2d681ed0f520e4403a81dc83db1ac4353807505ca2b940eec0e30b5100be0c281dd005d06162e880f8805f174459a802f04fa) (ReplayFast.packedGroup 6 0x2d6328838e80e70344039808d015a03e40f7814704ce093405a8a48828f08cc1188a490f4d034604680ad0bca048c38988590fbe034430985b90d0a455421b80ca81a3023405685e502461c4c42c85710d0a455406588630cd9032e03b8a5c818718ec94f8281132d01de05680cb01a2030c1ad8623028e01dc2f280a300e60104071883c8187034406580c3015a25f4140910b163d034606580c3011a02b40a58b210e8e279a065c0c3011a02b41388b23171608c406881450fd6032c0f78b0a81a302b4118808d107207940f78b0b01a22802065c2f3037a01a45c48a01019626da0a5c35b025d030e0a580c302270d2c9e38159037203dc0898b0902e74c048454113811a02b40898747170e1c2c53c4159837a4f1c1a58135011a02b401089df13fe07bc84587870efe044c2bf87eb0f7208a411986ef06460a1403088f2822707bc11a80210bca07c40ed85890cb9030e0de82f3018605cc143834b026a02b412981590362265c32b9283211646c408981970f1e1e1c0f286d70cf61edc3bf914313220c8c4c5822903b20f7c41c82691f1a0f6c0f1417380d205ca0d8c1350696056414380ad04a603040d8878f0f0e0d743db877f032e0c8c8a683270452076436a86d721020b640f2883904d2099c1ed81a905022dec5ae84ad1f1a0f7a0d8c34b0186422c4ff4159850e1ddc3ba87810f0e0c9c367836c81870a1c1a58135011a081c0dc80f7022e0bdc1ae81b10eee05643c080c30db20c9a0d8c2db0da24c4a0acc287069604d43bd87770e8a1dc43c081591eee0b1c4bf832282e70a1c1a58135015a27f40de82f3136e1e2c3c387790efe0c8c19382290daa1fac0f282d882972e2c0de831d06c20d2c04680ad0e0e0c241b6878b0ef2052c585866103de280405780f70a3200145bb888d0f5e0c84918414b863a0b3c1438e4b043504be058802103610476058802105ea07bc34582330c99046603990b1015902e648b824881330a045834073817201cc04c835b02ae0d64131811903ce15fc58393130197045c1bf878a8133046403983430afe02640f280b9160e03445c340b9850209ba04cc0ad0196026408c85ef0dca1bbc039803f015a099c05c81a3011a089c48b9153049a04bc2258bab1f19032e04c80ad07b617bc039808d0482089c951803f0232079c05680990bde01cc2d385e9052a032c18f887a819704bc144813924a626540658d32823300fc05680990dde02340f782f50fc60ba411882651c1a1e843954099807e0234056809903de0bd4895826d046206bc17385e9116d026603983430afe02b40f38099023201540a2814b132a25dc4be81c3023a26da0a5c11900aa051404c81e700e60d0c2bf81c1050202b45838b1f237a0476143878b0f0e1de43bf82d7225e4cfa08cc09903ce01cc1a1857f04c603dc08c8281160e2c7c08b8135050e030c1ae86d32625046613187df03ce01cc1a1857f132a04644bb897d029626da04cc1e700e602b41188359217e09a405a80ad011a088c524824d0b4e0d3c5728ed080e715fc056809904c603dc0398929023a09c431180be823b454c0024073811a02b4377807303de0bd417492a903fe08c408e803b043101ce0f3857f0132098c07b826f015a0a041a88b0700e6324c08b894f018601dc58f409984de15fc0e0808d015a01540a282770502077c37786eb0bde21dc58f8099160e46e4392829716e502660f792a9013207fc01d817283bf15fc183805504de0a0413b8157011a02b4010892903be001407e814f041e3cfc58386611f1a3c5a0efc0ad1252015402b81de83ff07bc17a823303fd09de02a808d015a1c8411890e105ea0a0c05c8917125d09be137835306a2266402a895084df15fc08c830710ea265208cc08d015a045c08c89770586263a131ca5905022542107c1cf09ae413c87e89590311077e9e381de83cf278c183856a83bf1924293401f803e159a0a7c14f16d1061e1a8834514b21d0458f414f8502263209cc40507ee262a097c2dd23a21332057c14f00da03fc26280ae81ff053c07b80ff13e902be3248006815b04e420c870704c6070c0ef80af015a4e2440c40ad8272077c05780ad04c618ac20c812f030e146439641df815a04e420c82630e0e18ac09781df103229e43968187813e07341af84db013a4eec3be818683bf098c0e1813908321c1c0ef81e70cae045c9a741df815a04e431581df03321cb20f3c1390b01077e01f80ad027204bc005866303be12fc25c89470e220dac340826e815b02b409c87e91711077e09c841906ae098a056c139015a251c20c826306224c74396835305564aca057cb7304ee2b42056c1df027218ac20c812f04c6083c396809f20664eec3be80af015a079c40c810308f109be5bd827715a5098e09c913c83bf16e409c841903be072c21b41df8b7204e420c93c704c60d549748789101e105440c81df04ee275428c874883bf27f428c81de84c704e431581d10d2212542dc8419025e098c13b89fd14b218ec418809f06fa12c43be8679030e0d6458f426393aa289c31d8831013e0df4258877d0cf2061c1ac8abc841f04e420c820f04ee27549c793910dfd083e4fe938f272215ba0efc47f16e504ee2dc8612827301a4397813b038601a41de86130b72174421b8138827701a439783bd0be61104097800b0ae2)) (q (ReplayFast.packedGroup 6 0x6c12887c302f605b40508161019e43ec87e8012820301540bc815b062e0c6c04e835f1f5609440f78c290202092c8888c2082b701542a8809d02ea184c34890a902f2056c0ba809d16820aac34d841311b221f40ed4187999e089a0bcc05506be061c1288179033242a4098818702f2062435b81ed03820b420c3c35f03361b2c0cc8186833703e42e8870f03da066400d819b11061f64916419b8e1e066c976861082f307e40bc902e83fb013c8a941f9a21a21820f8c6f305be06da0f6c31b00a907ae41985111db905e60bc829883d3008446c41e78bbe2cb20f1cb3303bf2a2c52141db88aa0a2a0cec19d1361076600d87dd253605cc34440038042000a0e4cf2b1fe904ae205812a81c7038c12841c18f8e048a097c053016d007e00f808c805300a4216890a803f2b3c00f8343025e187a058c0ff14a1007e20b8acf091608ac0e880b103de1ee400f86ef00be018456f419d8d7a03340ce41b98a7e428c7d041b3938206cc00381b5855a00020d9c2af109104d609a8326836324a4032403f807e09520d3c03f2641043601f810c810f00fc043419d807e0ce20c3c03f034d05a601f816882e700fc117416b807e07220b3c03f08e5059601f85a482b300fc0b24157807e1d52074c03f01d1053e01f816a829700fc0f64147807e059a0a2c03f0d7104f601f861880b700fc02d4121807e206a08ec03f1075046601f8824822f00fc63b4115807e22ba089c03f09ed03d601f913881df00fc45440eb807e03ba067c03f0e11032e01f88a0819300fc33f40c3807e0daa05fc03f036902be01f870f0d0222a2056c2a10572360a052c2bb000d026e4f58d3c80ff00fc03f823e8133070c39e407b80f6194a03bc23b0119016640a857708021b6a010c059011a02b401080770bca02640ba81f0813302b403b8059011a026404d81ef107215040d181a90bca07e40348613048a090c064409b807e02b403b808d013207bc2a081af046a17940fc86610042161c2c48a690a6218b4389834c813301dc04d8713039602b402c86e110ee1be47d680690e4202641b6878f0fda1f848c98854813702b403b85e50246023204ccb83027a2c1203bc099015a023402c8119216207f42bf81c3062e19840f7807702261e2c3c78739103a1fb40528145013604540a740a5a1520d7c7c68e6881371c1c0e1843710c6026c2fc899516ba2dcc9be847f1701026604c80ad00b2046485881fd0afe070c178807702261e2c40e866f10c618dc31e814501f2053c1af8f2e813302b402c8119216207f42bf81c305e2029404c803300ee05ca052c0ad011a016408c90b103ca02940a78559003e07f42bf81c305e2081c0108253062e0b3c03b81e902261d843c587890f3a1dcc40e880f019602fc1af814501860b2414280af019e193c5f840cf85de23cc050927681970bc401080f502060b1c18c8121050a14aa05fc0ad00b242c48a18005071a02fc0a290a902b63e347a240bf815a016408c90b105e2030c1648285015e256c493915105dd02be25887aa803f003c00f40a5815a016485881fd0afe070c03b82d3278a044a04cc559015a023402c8119040e094c91c874f0eb6211c0f44077815a0164858834506a605143a08187050225f2039c9b72649016605f809900ee01cc034805902ae02b405780cf01d606e409a80cb16162c248bd8b010cf229cc27686550f1e1e1c0ce91bb0efe0292065c0bf00e601a402c8077013202bc06780eb0372055c04680ad03de032c3bf878706da0bc43f1811c82270c4484540cb80e602b404681ef0fd608a4067806900b201dc04c80bf015e03ac86e80ca81d7055c04680ad14b229745198a5b14a6070c3308311211613b432a8a4f231a1e1a067c09900e6023405680cf147606cc51940cf815e02fc039808d015a033c0f787eb04622c8428c8b1a819f02bc05f80991612146458040af817e026402c8073011a02b408b8113019e08c43f581ef14662c2405793db04422c140758b02819f033c04680ad14762c8457a92e903de1ebc3c582850ee603dc0f54113822e02fc067809900ee01cc034805902ae0234056811303860db4519878703de1ebc3bf8a770fd5044e08b80bf019e026403b811300e5045e02c80ca822704d404680ad25d21e3c3c387ed0e8a1dfc27990dd04521fac0f78b0915fe095c23f8b04819f023405682f10586235a05fc09900e601a402c8157011a02b44de89fd13be280433081ef13e61fac4ff84ef0bb208a411889e70cf243743bf87810f0e1fe4974865505e20b0c4fb409980b202644de8a01037a033c4ff4099822e01dc039806900b2055c056808d03860bf41b6878b0ef202fc9a88098817f008411890c10fd61bac0f282d7050a1e141a0407780e602340568343025e02fa02cc059015a0234039814b0d2201dc04cc0bf00d202b44de8a591476070c1838117136e0a1c3c587870ef21dfc16b82db03ca1b5419287ea80b302b40468073029602fc03481130cc207bc3f587b908124f1c11480590dde02644de8a5914b628ec52781c3136e1e3c3c387ed0efe098485c8a5714aa12b40be84cb066a4c42089c0ad011a01cc0a58af5022628ca039c0d104c601cc04cc69100ed01ce0688073028e0264131827102ae15fc07b81170599051e068857f01a2098c4ca807312ee09c407b81170f95) (ReplayFast.packedGroup 6 0x2d741fc89948013248c3cd800882c7004c07041618c9e05820acc53f072d05360108120800b00144d282b905463802090c3bb029a0f0c0908d6d029a3aec2268edb1daa409c2c7414d824235b46f98c3d0f31048609084631d7610e40468207065d048601d818f2226210a025c45f02b100be9e3804b005d021e2a381a480971adc35680870a8e012a043c16309aa42ac36090a90d761adc3568ed10242477494a850508ea021c1f48ae90299058e36086bb0916117c0a641499bf60abc74a40e98c9a0354074413b9e520b1470a41318d5e0e7421f4117804223da083c16302de02fa040c51d0a2a0692025c0ef03490076162809b0325003e230845308b60084025806900ce01ec23f912121b61c4c0cf800f003a05e4275401d81022cac4f480e11662260c5978b3901520072040c10707f21a82007c65f0956003c37587b3089d019e025845b08a602142f18e0307e2019c0d484ab0dd206bc042896e80cf021402585e307e21e6c040851d0a2a069402580850f36178c03386128097045c0258922822f012c042807b070a1bbc00a808526ca25ba025c02108b6021423f813b0096469c41a86f90dca0e144ba8117026206641fb89f316be4e445ab4131a5ba27a459785b32689012e042813122da0f5c09d87df08fe008408b814913064b7459b88cf13d22cbc56188b30e061954189874d014e176c3c587870fa620743b580cf233618740254149880a041a098c021026104ee231845b002a021423c85e703060084946813187fe04e408b4015a0f6146c0a4813b002901060108ed6802b2c3c83d851b2236114c02080850a2a00540988149011a017c57393e300d21da4554907924c61bcc6a38d4d00f625d430083b7106a2d145a889f104422d3a0a4c015008247a209dc08d01ae035402f80e90df504c6084900d011a04c402f8148802b1da40208aa9002a031e01081b6802b031c06a907b0a360234020805f002a0c5a063d07b0a2e14545878ae50ed20104554929b00d649f42f480a50496031c0e780cb0d4a4c543f34131895612a4375807d070a0f3a063c01b018e04c2042cae50109046601086f2810b1da40428c3d00420462042d11b08c6021461e80210f4502160d681c7010a04ea0dfc98f165e100c5b8413b8276248a042c1c700f6021488d81ad08b6118c0df83a9238600f428d81c901c20084034837b0686074c7728a870781074e0108d2d0bee2e049da89fc8393073441b41c7a23611fc0dfd1c30a264772042d11b20f6144c042847f23b9021688d81ad0b72184c83d8513259e146c28a804108c630f403d892301660234029808501ae17bc00593a70f7a1bca08bc47f16e627f45188b86810b4b3c02991dd252a11fc4918117010a0bfa0d6c54b0ac20692025c27907161c0c12f82590b46012c2ad81ad06ea15cc98141a58b2200342c5419ba2da1f5a0ccc19907ee28545d68a31174106665038b9914622e4a0c4c18901c1064e0108ea8832315840c54181877206020c5c38f001a42320bdc0211ac502ee05d80e082f300342e881c881c326f452d80e114a6008451840e194b60c2452d8a4301c2295c0108f27105e2004034895081c3296c38381791466198c0928a43004226f40e1831106e21e2c3b180e1143a15f40bd821c81c30384389806912a2290c52d89bd00420f841fc8a4f0bc6048a070c02114b626f4188870703860dc45218179146629642bb83ed0a0225444ba81d100f2296c5218a59137a0c440bc8a330cc604940108a1d01c205ee0f285ec82f326f45218a5b060605e452c80210cae15dc33888230f221d920bcca5b0e0e01a44a88021213505d6010802682db1c1c2d54159809a013c0ac4161838e2fc2052c15f009e02920adc4c9060904be26883e70866074c24f80be823335d477682c51bf5027620181d680e325442f58992801b003447f8223044a1624034929b00e200e410a81190916122404e84571f5a04ba08cc06900e21624006929b044a088c01c82150e2607040ad8fad0231056e034823c80e301a494d800d11fe020c11182250b12006c128815b00e200ec8a981d904222e8c3ae81bb0911056e12688ff1a960ba40c98489070e1c4c9e88614828f00ec8a9817302090296026814681370ae405240719816003410385f30042026c038815b1a523b0c6f682f9010616742cf8acd11d23ae424b8e7882b70084226815b010637f20adc2b902b501c604d80211816003410385f30ae2359c6ba8d3d1a1a0be404180710b3a2b344748d59092e35aa04dcc0b004200dc0ad820702c2026c6b341618042302c0b082b91bd905860108c0b0446003410385f313d637ec041918f0f9221ac6f88de1056220141c38de682b70894097c0210233358c6f482c501063aa204ecba3122d020e2758207013a10e42408c3d0042020a064c1e30aa502761498649013a00342458239254615240c5858700d2006c2a481190192189c0d281a10b8d0276245871300d2006c2a4812303821b3432486290d7e17fc04e410180d2006c3664003800617c207dc0030e3d033e00187f481871ad435580c2806f00dc5488dec806f00dc0198d66813b07d40df82a71a79004e010835f0332027402a801304a2092c05085b7220a21940c885c500360c6c18b866124060e8407d828d025d004e080805502b60c5c04e835f0332))) (q (q (ReplayFast.packedGroup 6 0x16e15282bd1a7d01660bd8e1d058a3d02000c00700020a8c0d940298052016c52189e909f629e2014c05b01c200840318069080227f4044807100b212c40148b0705fa0cec0318069080212c402c80710112016c0708029160e27f439c809880531004340806900f213e403d80b301222dcc210866307c60494900847d20c6017c1e483a900521ea401d8466812301a4200815d13f9022602d806300d2022420093d88113077c02dc06300d201e403884f900f602cc02c84b10282024c1e5805b070a1bac2148025011101e627c89a680b713e403d84b100b2018c059809300e207340a0805b079601a404889a300f1024625884f900f6016403180b3012601c4468809081273f1437590a6812307340a0805b00f60f2c03cc103013e1732038c06300d2016427c807b00e2050403c838505fe0f2c4d381cd00b612c40488482811302540444091834e02cc08f814b011101e627c84b100b2018c03881410dd649fc07280788113073408e4079839a01ec0598167034d01c6031806901c2254c25f88ea80c7016427c807b0962248c031807103ce12fc0b140718d02178c89b80710792006c32087a9015e0e02038c70f0ba21b0a031c4f900b212c403884031672130425e80e1165a01ec00d8923091205042f1859508424a0425486e90dc20f2c0318103074e0f340948085093901c627c807b124601c402c8999097a263403c81bf10e2265a03cc5e308424a0437486e103ba018a02cc4f900f2016404e8069056901e604880690112100403c8b7a812302242018079132102265988079896a058a02cc4f903ae10048164055880a287c0cb8092807f00fc0108003021227ea01fc00313f602a408b89fc800727a40548003004227f44a084050241000e00189f5007e280442e802103a201540598f83254a0234044809702ca434c03a80e10c1e193446c89f901d603d423b9117086a07ac105815680ab02a44fe802113e60fdc0904003829a00fc50080a913fa217420283f7128227cc0e880b300aa038426b847f234e27dc37086e505fe0fc41cd8a5f00b244140018343069245bc4f34059828249fc214811300b6115c04a9276800727fc32a80a913fa00fc50086fd004227e40bb867713aa000c2ed87d5019e11b43c3818d01b5015605489fd080a25044ff83f713e602cc01f8a0100421fbc1aa878b03561f4c40e89f90992469c37186e508fe0fc420389f70736297c4ef86550c0611b41788ac4807f27a405489fd007e0c3c010831b00aa038413e878b103a06f403689ff00b2180c4fd847f13ed01b6070806d00f100fe01f80a913fa25044f48405029900fe9e3809113f627fc01f805501c206f405489fd00420432048c03f00aa038401081d1066e267c4fc89f5278e093a01fc11502ea0c5c4a089ff015227f41788021022a42a4070827d0f0e1dac3c5877306a200fc09a89f501fe18f405582cb13ee0a1434c87af2076275201fc115215203841a88941030a02a44fe82f1004209f43c3834713f2093c4fa84d501221904321877f215203840de871110ba43ec1a386c921f200fc4fc89e703ee04dc85c900104520a140fd82ef13aa044405380fa826b024431b80a9022a42a40708351128227fc0c089fd05e2008413e878f0e6204d40b080c2826b250442e873b0f262752048c1152152038405484d506a20c5c4ff89fd05e2008413e87870efe1e2c40e871101f205f436186cb012227e433a89e7026e0ca409a8229050a06243d789f70c0627a20c4c1f10d1a09320c0c0a913fa04540ba8941080a27a20bac2f1004242a40708337106a27e412789f4822b02a44fe89fb022a045e20089e8822b27ec1788174821b01644f440a980d2250405489fb13d2100c010810993fe4f1c79340a981d202a483989f2815327a4034894107f202a44ff870700424f1c06940e9801a13aa05fc0210242003c88d407d8f2e11c203cc0ff02f5019e835800f0241017e033807a808300841bd818880674f1c005c08d0072010403e810900ea035402f80d700f2087c40680df001604f4019400b80fa03ac37d85230a52146c1e983d11f7e129405f847b070a002c46c88d081bf035c0f080e880670104084807d011a01e410f880d0fe201d40348207022a0084090804709b2037c6ac8e7f1ce639f401992e30bee3f743a78291021a39ea06fc0df1aa60ab472740df808e156408b92e301be1d3c7488e95084a060400091ab1d19045e6ba8181002a359a06fc55900fa0754971874f0f8a045c77083790c421fcc2cb83d3091a037c21c844322363b0a08bd2e30e9e15640ea859f0302005475e837923e904363e2810c822b09041d0410da38e037c234848d15d6477203cc0d700ea01f485280e90476045a020d1fb002a010442b80d7011a035403a8079040e00e40108ec108de27ac21c810d1dbd010603c807527c60454020802113662caa08ac01500ea07a203cc571002a06540f4808d0ae200540ca91fb01ae01e410f805f01aa00e442b84f10332049408a869e833302348fd8571002a065406b831700f3017c768822710ae017417f83ef00f23dfa0cad1fb002a0234103819900422984034808d040e065449d8ec2833301a4903814c81b70dbc84c80da832701ec09041838f621494199406b801a01aa0bcc187011905be2498d1f005a351209cc3ff0272) (ReplayFast.packedGroup 6 0x24046821f040e025c0a680311bda00dc1dc88d100ed010e0a6802100ea010c04f808d01ae03548d5820700920bc4004821f001600c409e80368093010c04680970112008403a8033214a37a46f38077054634f2021c043187a00fc183803f029a008403a806901823a6c7528d251432023c59a85fd14f1010e61e800904a2007e1a1801e806337e46ea8dfb1bda17dc04a400d80d201ac0064011802221ca006c613000b03a40468009000a2b940f480210be6081c01893c7001900c6004806912f100366928e9b0062010a002c0690012001402e92a310a10016046804b001a297c2e880090b9e00140268048800b012c2e78a5f0ba20024002804d9fbe49440264005809615b4034801b0f9a0234006866b20e62b942e8800923da02f4894840d091615b4967806900a6454c2f184270bd20344520922300090136004806900a6454c063404b811a0034034800910a1012600482270486239a021ce9d1d4a155c74d401d803a05ea014c543015d007e0108043029a007c0148b32803f010c01f81c3004201a459a90990f161ce496e8b3704b62cbc23f812d01fa007a014c029150d010e03a803f0042010c09083071431010e0f480431f063b9c02e81d100d24084046920d252a01849b292570d3a11fc28e873500fe0c5c146817080870084090806905e2072c039878b0e7200fc1558a3501c100ce04f803280830ed4796403986ee0122015c2d51c3d009e15c82a11b09008e098817a803301d4053818b0aba148c040851f02d6064401180830b26067412580190a46147c2a4804b0e46066c1d090f9109d008e04180da802f080c233801e80272ce401f8b25166d003e1dc81208013002407c800f0636003418685e509160c5c18c81ef00ae00ac41c400981f2004c0078317042e0c6c10f80090dca040457780431c922432004c0f900d20024009831b024606ec011848b00720542009c0f90636003483985e3001e01a40098247048a028400d85e9091202e41d480b6802703e400b806922a60c6c18b80f9001a41cc00980272155004e18b804d024a03e4034801b00821f3418d8661042e00343df9073001e004c2458423009e119c92893cc809f03e418d82f1096203cc0a88552809b03e418d800d20e61222020c31b062e03e400690730082122200bc017001e004c07c806900360c6c006821f009a013c029810f0fa20c5c10b85c9041a19745348209019e18cc72482490152053c9e5400f801e00ec07c80690b92085c00d831b001a48fc0458105062e039c32e88f303ee1f34335818f0c69010e03d81c10241003e07c8091001d00e607c831b01e6174410b806900360034572821f091207a44e3846f041a119a007c0f90086048400784390ba201a418d820723f6038402a850b145e27ac01c405581f20c6c17880f302b60322025c1f32285010e07c805b009642ac18d800d00aa1c4c0e080431659016e07c90ab0ba2085c034801b0636003402583fd0e2601bc0e086dd11d215d4271405581f2174403e84e500d2079c6e1404b81261922020c51f03ee017a01ccd2902a6359a013c489010a4af200fcb2d00722da400f898d080a1c2c010803f004e038402082f101a6065c0314041807e009c183806c804f009c8548b6d003e263401c8b6900420c1c02a401f80722da438580270042007c01f85db0386010417883710f1a2044025809f1f062d541fb894d16d5012e058803f00420104178816d16d50106025803916d205341fb8b55254a0102025c03916d205341fb8b55016600fc0e1801f0bb6009c0e8808d11e2008484c87870ed6018402580d907260794325809703d2097404482290b95012e05981d10042018406c8393012e022403a864d1432453c7d6404186a20382013c03f060e009a01cc069131a0234006803903ce0fe48398b54807301a44c6803f00420f845b5402780422d9c01380712051008e389819280230034000c87300ea006410380df0902302c00087110a06008405a81428003088c8a1800100ea4a6c011801101de234c12640018446450c03a929b0902008c008818b01020ccc12880cd0001008e00880df00ea00e4325929b0146073c48b80cb009e014c0268025027e092c402812b003300840524011802226c40468273002e037c0ce82250446038c017871100321b1c01186830186322a00cc08d044a09cc00c85470446081403a804b033a0d6c02d401180ea023402580df033a0894111854700220104372855d13b600bc055835b0a0e151c0d083f500b70a54000404180ea012c071808102d2016c08d81450081038e07180df215226c2071c24500ea057c12380b881bf01d406dc9230299002e04f800a81a3122c1df812f08cd033e292828f047d03362f4814681871ee40d840af8a7e2812055c0cd120902a6083888c80b7157c04340018366000415d805a814f062c328855f0aba030a052c139024102760e281208133248c090409587721f3a049c5d101e1024603480d080bf148c02f408981be023203cc23702dd009601280a480c70c1c093405f8a261dba025c01b007643d451c915303fa014c025805f0b92173c35191210911017e046800922a601441138a390026454c0b9822d0a8e2102004d10d0aa2454c00b8053009a012c11e803b21ea22340b980e3049217240878961047e46642d080090299)) (q (ReplayFast.packedGroup 5 0x17405380090bf2015c008401b91ee0a8415c8d60802f004c0328118802701740098025000a1eb2009c025000a019400b805d026615440278317049a0b8419586390536147c0679143252a11f40028489090e004c23384d70b5d004600f83bb204e24ec01189ea801701648124009815a16d2001c061008e00ac0048ad50006011c01582810e160c1c02f4009880a2b0a000c021002201240c78009000201a401790710022013403287690d962a9c59c40058016004c002401781360072009d0a900b600cc0098017161e01e400d802100b206da00dc08d040e013c01980110d2215440a680352286008400080310372165c0624017811a081c02790a900b600cc00880130e221a4428381a3002e154400d8c3d00f2008407081210002084c03185f71fe5006e36586c324b209341368330802f42a402d80e1278e00fc07b817a802742a400480130066016c00b86bd278e02ea00bd0a900b6004438880090026141c0d181a115ca01ec2e980170b5201441df83f1003601bc8b683c48083180402040638a7a3e84018406189f201b202fc1c30215016603686bf0d7609448548032801b003459a4057801a4a82023c00d15ad01062fb80008077010442f400f811a37f40208eeb00763b1400789e0808312040db403b80ce048400681b70012000477585f7166a0edc04284e8806b003402f402f831e0eec3b4802f1d8a0b040328eaa805f27ac21c8060800337ec000802f08ca3bb416080651d6500be0178eed031e0002017c0010076444c0a44001801a000404682071aea37ec017879f0eb2011a017c02f1bf635d461e82c51dd900be7618d75006a3f6477680191dd214d40078388804705ec1c18827004611240ed8040803f02fc00f4013801200ba002c005114a021c46080130012018c0634013800a14e4460807b002617bc05e800904d642fc12183dc802700140358073002601dc002805715ca002403a817b00e2016202bd2a1080a015a009c5b9002501ee0a6800500bd01de00289b080eb07a4026c053009901ce00288c080e30ee409d400b800a002a037c5ef1efd01b6006800b8042002a012c02500a9011e02392e28017002c04c406b80160272034c00b04e9019600580cc80c7002c0c34061801617fa02fc00b0271017600585e88037006c31f405b801628e202bc00b02fd01560058916809f002c94d404d8016454a025c00b00c900ae00589688037002c00d402792ba009c0154049801605e2021c00b074500ce00591fa803f008474d400b817e002c00f81548017023404b8043004201d40058033214a37a46fe8077057a34f2005c015004201d4178800b1bf2) (q (ReplayFast.packedGroup 3 0x48200fc201002d001e01b80070061007612981828007450c001401b800e37e200bc0071a79004e0038de88023001c68d400b800e3752004cdf5000f00040038c3d0011001e00480070032015402980210016005c0088017077613f4764844913d5001e0038012802f001c6b382bf1d55004e002825080130004003802105a1001e0008009187a00245728c0b0052004c6a686f30e2a17e400b8007055e006c0128d0e80370eec93481590ea618ec4054017858a06d2009c02500122b948e18517070e017414d4011877624ea004c0090aa2004c18b87af00ca00841dd80ed08b227aa004c0650026006c0028027002e) (ReplayFast.packedGroup 2 0x468001000600640018225018d000e0108003187a004c10f8005040e001a001c0030036001400680410241000e0098207043e006c0058559007600f400b82d10de6001400a824d0c72002406e8011005a003c027805d0096007402280030072171444a4013836e004c00f8005008601743d64007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29259 : (runProg 6 (evenMask 217) (s29259,get4 s29259 0) p29259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h68 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s29259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z966,(R (R (R Z5028 u38 38) u76 76) u102 102),Z966,Z966⟩,⟨Z2047,Z6158,Z2047,Z2047⟩,⟨Z2878,(R Z7216 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4154 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1202 32),(R (R Z5238 u38 38) u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6414,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R u127 Z3153 127),Z7412,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z492,(R (R Z4610 u38 38) u102 102),Z492,Z492⟩,⟨Z1402,(R (R Z5619 u38 38) u102 102),Z1402,Z1402⟩,⟨(R Z2479 u44 44),Z6703,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7590 u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z718,Z4848,Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5811 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,(R Z7100 u104 104),Z2669,Z2669⟩,⟨Z3591,Z7852,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,Z5070,Z1005,Z1005⟩,⟨Z2110,(R Z6202 u82 82),Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R Z7237 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z290 86),Z4348,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1290 26),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2331,Z6490,Z2331,Z2331⟩,⟨Z3201,(R (R Z7505 u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),(R Z4688 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7645 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),Z4888,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,Z5861,Z1787,Z1787⟩,⟨(R u49 Z2713 49),Z7124,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4014 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1110 86),Z5137,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2144,(R Z6294 u88 88),Z2144,Z2144⟩,⟨Z2997,(R (R Z7277 u82 82) u104 104),Z2997,Z2997⟩⟩,⟨⟨Z353,(R (R Z4478 u38 38) u102 102),Z353,Z353⟩,⟨(R u26 Z1306 26),Z5453,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2364,Z6559,Z2364,Z2364⟩,⟨Z3223,(R Z7528 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5776 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z7041 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,Z7686,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),(R Z4918 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),(R Z6034 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7152 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z4092 u76 76),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R Z1154 u31 31),Z5175,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2176 108),(R Z6367 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3062 127),Z7333,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4578 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5490,Z1370,Z1370⟩,⟨(R Z2398 u102 102),Z6615,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3248 127),(R Z7555 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,Z4780,Z702,Z702⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5795 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2623 113),(R Z7082 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7766,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4986 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,(R Z6102 u82 82),Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R (R Z7188 u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R Z5042 u76 76),Z971,Z971⟩,⟨(R Z2051 u38 38),Z6167,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2884,(R Z7221 u82 82),Z2884,Z2884⟩⟩,⟨⟨Z247,Z4176,Z247,Z247⟩,⟨(R u26 Z1239 26),(R Z5248 u100 100),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z6438,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R u127 Z3164 127),(R Z7489 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4618 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u49 Z2509 49),Z6711,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z7617 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z722,(R Z4867 u100 100),Z722,Z722⟩,⟨(R Z1735 u38 38),(R (R Z5815 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2686,Z7107,Z2686,Z2686⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5094,Z1023,Z1023⟩,⟨Z2116,(R Z6218 u82 82),Z2116,Z2116⟩,⟨(R u113 Z2947 113),(R Z7247 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4432 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1294 26),Z5299,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2343,Z6503,Z2343,Z2343⟩,⟨Z3209,(R Z7511 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4710,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1471 u31 31),Z5704,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2536 113),(R Z6949 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z7651,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z5867,Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z7129,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4038,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5154 u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2154,Z6311,Z2154,Z2154⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7290 u82 82),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z368,Z4502,Z368,Z368⟩,⟨(R u26 Z1310 26),(R (R Z5471 u100 100) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2375,Z6567,Z2375,Z2375⟩,⟨Z3227,(R Z7535 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R Z4748 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1504 32),(R Z5783 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2569 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,Z7696,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z6050,Z1911,Z1911⟩,⟨(R u86 Z2783 86),Z7159,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3701⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R Z4106 u76 76),(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R Z5190 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R (R Z6375 u88 88) u104 104),Z2189,Z2189⟩,⟨(R Z3092 u44 44),(R Z7346 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4586 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5503,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6626,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7564 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,(R (R Z4804 u38 38) u102 102),Z706,Z706⟩,⟨(R u32 Z1617 32),(R (R Z5799 u38 38) u102 102),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2634 113),(R Z7086 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,Z7783,Z3524,Z3524⟩⟩,⟨⟨Z939,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z939,Z939⟩,⟨Z2022,(R Z6115 u88 88),Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R (R Z7203 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,(R Z5051 u76 76),Z977,Z977⟩,⟨Z2055,(R (R Z6179 u82 82) u88 88),Z2055,Z2055⟩,⟨(R Z2907 u88 88),(R Z7226 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4188,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1277,(R Z5269 u100 100),Z1277,Z1277⟩,⟨Z2302,Z6450,Z2302,Z2302⟩,⟨Z3177,(R Z7495 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨(R u32 Z1413 32),(R Z5650 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2524 49),Z6889,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),Z7632,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4871 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5825,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2697 u100 100) u124 124),Z7112,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1051 86),Z5101,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2128,(R Z6226 u82 82),Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R Z7254 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4446,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1298 26),Z5309,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2348,Z6534,Z2348,Z2348⟩,⟨Z3214,(R Z7519 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4718,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1482,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1482,Z1482⟩,⟨(R u113 Z2540 113),Z6971,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7670 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z4901 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),Z5883,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z7136,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4052 u76 76),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5158 u38 38) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u108 Z2163 108),Z6347,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3019 63),(R Z7308 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z377,(R (R (R Z4554 u38 38) u100 100) u102 102),Z377,Z377⟩,⟨Z1343,(R (R Z5475 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2381,Z6579,Z2381,Z2381⟩,⟨(R u63 Z3233 63),(R Z7543 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R (R Z4759 u38 38) u102 102),Z688,Z688⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5787 u100 100),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2575 113),(R Z7052 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R Z7717 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z793 79),(R Z4936 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1920 u102 102),Z6067,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2794 86),Z7171,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4116 u76 76) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1187 32),(R Z5212 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2218 108),(R Z6391 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3096 u44 44),(R Z7380 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4594 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6663,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),Z7570,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,Z4810,Z710,Z710⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z5803 u38 38) u102 102),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2647,(R Z7091 u88 88),Z2647,Z2647⟩,⟨Z3564,(R Z7800 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z949,(R (R Z5018 u76 76) u100 100),Z949,Z949⟩,⟨(R Z2028 u104 104),Z6130,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,(R (R Z7207 u82 82) u88 88),Z2855,Z2855⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5061,Z985,Z985⟩,⟨Z2105,(R Z6194 u82 82),Z2105,Z2105⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7230 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u86 Z281 86),Z4318,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1285 u90 90),(R Z5276 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2327,(R Z6466 u104 104),Z2327,Z2327⟩,⟨Z3196,(R Z7501 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),Z4648,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5673 u38 38) u102 102),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2528 113),Z6900,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z7639,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4875 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1763 u102 102),(R Z5837 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2701 49),Z7117,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1058 86),(R Z5128 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2136,Z6242,Z2136,Z2136⟩,⟨Z2977,(R Z7262 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z343 79),Z4458,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1302 26),Z5440,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2355,(R Z6542 u104 104),Z2355,Z2355⟩,⟨Z3218,(R Z7523 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z634 15),(R Z4732 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1494,Z1494⟩,⟨(R u49 Z2544 49),Z7000,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z7677,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),(R Z4908 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1830,Z5943,Z1830,Z1830⟩,⟨Z2753,Z7142,Z2753,Z2753⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4076 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R (R Z5162 u38 38) u102 102),Z1141,Z1141⟩,⟨Z2169,(R Z6359 u88 88),Z2169,Z2169⟩,⟨(R u63 Z3037 63),(R Z7317 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4566 u100 100),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1363 u31 31),(R (R (R Z5479 u38 38) u102 102) u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2390,Z6595,Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R (R Z7550 u88 88) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,Z4767,Z692,Z692⟩,⟨(R u86 Z1534 86),(R (R Z5791 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2598 49),(R Z7068 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7753 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z6091,Z1978,Z1978⟩,⟨(R u63 Z2814 63),(R Z7177 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,Z5219,Z1192,Z1192⟩,⟨Z2229,Z6402,Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R Z7401 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z472,(R (R Z4602 u38 38) u102 102),Z472,Z472⟩,⟨(R u26 Z1398 26),(R Z5611 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2454,Z6690,Z2454,Z2454⟩,⟨Z3264,Z7577,Z3264,Z3264⟩⟩,⟨⟨Z714,Z4835,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5807 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z7095,Z2665,Z2665⟩,⟨Z3575,(R Z7831 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z960,(R (R (R Z5024 u38 38) u76 76) u102 102),Z960,Z960⟩,⟨Z2037,(R Z6142 u104 104),Z2037,Z2037⟩,⟨Z2872,(R (R Z7212 u82 82) u88 88),Z2872,Z2872⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,(R Z5032 u76 76),Z967,Z967⟩,⟨Z2048,Z6159,Z2048,Z2048⟩,⟨Z2880,(R Z7217 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4156 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1205 u22 22),Z5243,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6422 u104 104),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3154 127),Z7422,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z503,(R (R Z4612 u38 38) u102 102),Z503,Z503⟩,⟨Z1404,(R (R Z5620 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u108 Z2492 108),Z6706,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3269 63),Z7596,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R (R (R Z4859 u38 38) u100 100) u102 102),Z719,Z719⟩,⟨Z1712,(R (R (R Z5812 u38 38) u102 102) u124 124),Z1712,Z1712⟩,⟨Z2670,Z7104,Z2670,Z2670⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z5072,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2112,(R Z6203 u82 82),Z2112,Z2112⟩,⟨(R u113 Z2940 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4356,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1291 26),(R (R Z5284 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2338,Z6491,Z2338,Z2338⟩,⟨Z3202,(R Z7508 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z556 79),Z4692,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1468 u31 31),(R (R Z5679 u38 38) u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2533 113),(R Z6916 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7646,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),Z4890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,Z5863,Z1788,Z1788⟩,⟨(R u49 Z2718 49),Z7125,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4016 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1111 86),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2145,(R Z6295 u88 88),Z2145,Z2145⟩,⟨Z3008,(R Z7279 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z356,(R (R Z4480 u38 38) u102 102),Z356,Z356⟩,⟨(R u26 Z1307 26),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2367,Z6562,Z2367,Z2367⟩,⟨Z3224,(R Z7529 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R Z4744 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R (R Z5777 u100 100) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2550 49),(R Z7042 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,Z7688,Z3455,Z3455⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4922 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1894 u38 38),(R Z6035 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7154 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3696⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R Z4098 u76 76),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1168,Z5178,Z1168,Z1168⟩,⟨(R u108 Z2177 108),(R Z6370 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3063 127),Z7334,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4580 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,Z5491,Z1371,Z1371⟩,⟨(R Z2399 u102 102),Z6618,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3249 127),(R Z7556 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z703,Z4781,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5796 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R Z7083 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,Z7767,Z3510,Z3510⟩⟩,⟨⟨(R Z887 u22 22),(R Z4988 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2015,(R Z6103 u82 82),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z7191 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R Z5044 u76 76),Z972,Z972⟩,⟨(R Z2052 u38 38),(R Z6170 u82 82),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2886,(R Z7223 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R Z268 u22 22),Z4178,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1242 26),Z5254,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6442,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R u127 Z3165 127),(R Z7490 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4620 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1410 26),(R (R Z5624 u38 38) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2510 49),(R Z6884 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7622,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z723,(R (R Z4868 u38 38) u102 102),Z723,Z723⟩,⟨Z1736,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1736,Z1736⟩,⟨(R (R Z2694 u100 100) u124 124),Z7108,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R Z1044 u22 22),Z5098,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,(R Z6219 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z7248 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4434 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1295 26),Z5300,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2344,Z6510,Z2344,Z2344⟩,⟨Z3210,(R Z7512 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z588 u44 44),Z4712,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1478,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R Z6955 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z7653 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),Z4898,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5869 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2732 113),(R Z7130 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5155 u100 100) u124 124),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2155,Z6338,Z2155,Z2155⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7291 u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z369,(R Z4506 u124 124),Z369,Z369⟩,⟨(R u26 Z1311 26),(R Z5472 u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2377,Z6570,Z2377,Z2377⟩,⟨Z3228,(R Z7536 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4749 u76 76) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1506 26),(R (R Z5784 u100 100) u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2570 113),(R Z7047 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,(R Z7698 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4933 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1912,Z6054,Z1912,Z1912⟩,⟨(R u86 Z2788 86),Z7162,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3703⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R Z4108 u76 76),(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z5191,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6378 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3093,Z7352,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R Z4588 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z5504 u124 124),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6642 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7565 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z707,Z4806,Z707,Z707⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2635 113),(R Z7087 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7786,Z3536,Z3536⟩⟩,⟨⟨Z940,(R (R Z5013 u76 76) u100 100),Z940,Z940⟩,⟨(R Z2024 u104 104),Z6118,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7204 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R (R Z5054 u76 76) u124 124),Z979,Z979⟩,⟨Z2083,(R Z6182 u82 82),Z2083,Z2083⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7227 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4194,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1280,(R Z5273 u100 100),Z1280,Z1280⟩,⟨Z2312,Z6451,Z2312,Z2312⟩,⟨Z3191,(R Z7498 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z513 15),Z4640,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,Z5651,Z1414,Z1414⟩,⟨(R u113 Z2525 113),Z6890,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z7633,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4872 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5827,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z7114,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1052 86),(R (R Z5118 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2130,(R Z6227 u82 82),Z2130,Z2130⟩,⟨(R u113 Z2958 113),(R Z7255 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4448,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1299 26),(R Z5310 u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2351,Z6535,Z2351,Z2351⟩,⟨Z3215,(R Z7520 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨Z1490,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1490,Z1490⟩,⟨Z2541,Z6973,Z2541,Z2541⟩,⟨Z3399,(R Z7671 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z754 79),Z4902,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1819,Z5915,Z1819,Z1819⟩,⟨(R u113 Z2743 113),(R Z7138 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4064 u76 76),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R (R Z5159 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u108 Z2164 108),(R Z6350 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3023 63),(R Z7309 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z378 u4 4),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1355,(R (R Z5476 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2384,Z6587,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,Z4764,Z689,Z689⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z5788 u100 100) u124 124),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R Z2593 u82 82),(R Z7054 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3491,Z7729,Z3491,Z3491⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4956 u76 76) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1922 u102 102),Z6071,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u86 Z2797 86),Z7172,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4120 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1189,(R (R Z5213 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u108 Z2219 108),(R Z6395 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3097 u44 44),(R Z7398 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z455,(R (R Z4596 u38 38) u102 102),Z455,Z455⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5508 u124 124),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6667,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7571 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z711,(R Z4811 u124 124),Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5804 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,(R Z7092 u88 88),Z2658,Z2658⟩,⟨Z3566,(R Z7802 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z950,(R (R (R Z5021 u38 38) u76 76) u102 102),Z950,Z950⟩,⟨Z2029,Z6131,Z2029,Z2029⟩,⟨Z2859,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2859,Z2859⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R Z5063 u100 100),Z988,Z988⟩,⟨Z2107,(R Z6195 u82 82),Z2107,Z2107⟩,⟨Z2912,(R (R Z7231 u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z284,Z4320,Z284,Z284⟩,⟨(R Z1286 u90 90),(R (R Z5277 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2328,Z6470,Z2328,Z2328⟩,⟨Z3198,(R Z7502 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z531 15),(R Z4668 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R Z5674 u38 38) u102 102),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2529 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7640,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z739 15),Z4885,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,Z5844,Z1765,Z1765⟩,⟨(R u49 Z2705 49),Z7118,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3974 u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1059 86),(R (R Z5129 u38 38) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2141,Z6246,Z2141,Z2141⟩,⟨(R u26 Z2978 26),(R Z7264 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4462 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1303 26),(R Z5441 u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2358,Z6547,Z2358,Z2358⟩,⟨Z3220,(R (R Z7524 u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z645 79),(R Z4733 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R (R Z5766 u100 100) u124 124),Z1495,Z1495⟩,⟨(R u49 Z2545 49),Z7026,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,Z7682,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4911 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5951,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R Z2774 u38 38),Z7144,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4084 u76 76) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1142,Z1142⟩,⟨(R u108 Z2173 108),(R Z6362 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3056 127),Z7321,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,(R Z4568 u100 100),Z406,Z406⟩,⟨(R Z1364 u31 31),(R (R Z5480 u38 38) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2393,Z6598,Z2393,Z2393⟩,⟨(R u63 Z3241 63),(R (R Z7551 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4769,Z694,Z694⟩,⟨(R u86 Z1535 86),(R (R Z5792 u38 38) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2610 49),Z7071,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7755,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4964 u76 76) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1980,Z6095,Z1980,Z1980⟩,⟨(R u63 Z2815 63),(R Z7178 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1199 32),(R Z5220 u124 124),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2230,Z6406,Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z7402 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4604 u38 38) u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u32 Z1399 32),(R Z5613 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2468,Z6691,Z2468,Z2468⟩,⟨(R u63 Z3265 63),(R Z7581 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,(R Z4836 u124 124),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5808 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2666,Z7096,Z2666,Z2666⟩,⟨Z3578,Z7837,Z3578,Z3578⟩⟩,⟨⟨Z961,(R (R (R Z5025 u38 38) u76 76) u102 102),Z961,Z961⟩,⟨Z2038,Z6146,Z2038,Z2038⟩,⟨Z2875,(R (R Z7213 u82 82) u88 88),Z2875,Z2875⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R Z5033 u76 76),Z969,Z969⟩,⟨Z2049,Z6163,Z2049,Z2049⟩,⟨Z2881,(R Z7218 u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z238 65),Z4158,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6426,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u127 Z3162 127),Z7423,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4614 u38 38) u102 102) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R Z5621 u38 38) u102 102),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u108 Z2493 108),Z6707,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3270 63),Z7604,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,(R Z4865 u100 100),Z720,Z720⟩,⟨(R Z1733 u38 38),(R (R Z5813 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2671,Z7105,Z2671,Z2671⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z5092 u100 100),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2113,(R (R Z6206 u82 82) u104 104),Z2113,Z2113⟩,⟨(R u113 Z2943 113),(R Z7244 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z4360,Z300,Z300⟩,⟨(R u26 Z1292 26),Z5288,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2339,Z6494,Z2339,Z2339⟩,⟨Z3203,(R Z7509 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z557 79),Z4696,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1469 u31 31),Z5693,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2534 113),(R Z6947 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,Z7648,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),Z4891,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,(R Z5864 u124 124),Z1789,Z1789⟩,⟨(R u49 Z2719 49),Z7126,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,⟨(R u86 Z1112 86),(R Z5149 u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2146,Z6302,Z2146,Z2146⟩,⟨(R Z3012 u124 124),(R Z7282 u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z357,Z4498,Z357,Z357⟩,⟨(R u26 Z1308 26),(R Z5469 u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2369 u38 38),Z6563,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3225,(R Z7530 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),(R Z4745 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5780 u100 100),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2551 49),(R Z7043 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z7690 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z765 15),(R Z4924 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),(R Z6046 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7155 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3697⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R Z4100 u76 76),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1171,Z5184,Z1171,Z1171⟩,⟨(R u108 Z2178 108),(R Z6371 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3068 u124 124),(R Z7336 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4582 u100 100) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨(R Z2400 u102 102),Z6619,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3250 127),(R Z7561 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,Z4800,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5797 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7084 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,Z7775,Z3517,Z3517⟩⟩,⟨⟨Z917,(R (R Z4989 u76 76) u124 124),Z917,Z917⟩,⟨Z2016,Z6106,Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R (R Z7195 u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R Z5047 u76 76),Z974,Z974⟩,⟨(R Z2053 u38 38),(R Z6174 u82 82),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2896,(R Z7224 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4182 u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1273,(R Z5256 u124 124),Z1273,Z1273⟩,⟨Z2295,Z6446,Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7491 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4626,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1411 32),Z5644,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2514 49),(R Z6887 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7629,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4869 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),Z5819,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2695 u124 124),Z7110,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),Z5099,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,(R Z6222 u82 82),Z2122,Z2122⟩,⟨(R u113 Z2953 113),(R (R Z7250 u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4436 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1296 26),Z5307,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2345,Z6522,Z2345,Z2345⟩,⟨Z3211,(R (R Z7515 u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4714 u124 124),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1479,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2538 113),(R Z6956 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,Z7656,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),(R Z4899 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5872 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),Z7131,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4048,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5156 u100 100),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2156,Z6343,Z2156,Z2156⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7292 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R Z374 u4 4),Z4512,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u26 Z1314 26),(R (R Z5473 u38 38) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2378,Z6571,Z2378,Z2378⟩,⟨Z3229,(R Z7538 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z669,(R Z4750 u76 76),Z669,Z669⟩,⟨(R u26 Z1507 26),(R Z5785 u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2572 113),(R Z7050 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,Z7702,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),(R Z4934 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u102 102),Z6062,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,Z7167,Z2790,Z2790⟩,Z3706⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R Z4112 u76 76),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R Z1180 u88 88),Z5209,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6379 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),Z7359,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4590 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,Z5505,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6650 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7566 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4807,Z708,Z708⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5801 u38 38) u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2636 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3546,Z7793,Z3546,Z3546⟩⟩,⟨⟨Z941,(R (R Z5016 u76 76) u100 100),Z941,Z941⟩,⟨(R Z2025 u104 104),Z6122,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z7205 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,(R Z5055 u76 76),Z981,Z981⟩,⟨Z2084,(R Z6186 u82 82),Z2084,Z2084⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7228 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z275,Z4242,Z275,Z275⟩,⟨(R Z1282 u90 90),(R Z5274 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z6454,Z2318,Z2318⟩,⟨Z3194,(R Z7499 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z517 15),(R Z4642 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z5663 u38 38) u100 100) u102 102),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2526 113),Z6891,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7634,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4873 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5833 u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z7115,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),Z5120,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2133,(R Z6230 u82 82),Z2133,Z2133⟩,⟨Z2961,(R Z7256 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z4454,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1300 26),Z5311,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2352,Z6538,Z2352,Z2352⟩,⟨Z3216,(R Z7521 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),(R Z4724 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2542 49),Z6978,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,(R Z7672 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z757 79),(R Z4903 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,Z5931,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z7139,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4070 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R (R Z5160 u38 38) u102 102),Z1130,Z1130⟩,⟨(R u108 Z2165 108),(R Z6354 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3024 63),(R Z7310 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4558 u100 100),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1356,(R (R Z5477 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2386,Z6590,Z2386,Z2386⟩,⟨(R u63 Z3237 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,Z4765,Z690,Z690⟩,⟨(R u32 Z1516 32),(R (R Z5789 u38 38) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2594,Z7057,Z2594,Z2594⟩,⟨Z3493,Z7740,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z6079,Z1923,Z1923⟩,⟨(R Z2800 u102 102),(R (R Z7174 u82 82) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4129,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1190 32),Z5216,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2223 108),(R Z6398 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,(R Z7399 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z459,(R (R Z4598 u38 38) u102 102),Z459,Z459⟩,⟨(R u26 Z1396 26),(R (R Z5589 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z7575,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,Z4812,Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2661,(R Z7093 u88 88),Z2661,Z2661⟩,⟨Z3572,(R Z7820 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z951,(R (R (R Z5022 u38 38) u76 76) u102 102),Z951,Z951⟩,⟨Z2035,Z6135,Z2035,Z2035⟩,⟨Z2865,(R (R Z7209 u82 82) u88 88),Z2865,Z2865⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u4 4),(R (R Z5064 u38 38) u102 102),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z2108,(R Z6198 u82 82),Z2108,Z2108⟩,⟨(R u49 Z2917 49),(R Z7235 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4334 u38 38) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1287,(R (R Z5281 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2329,Z6482,Z2329,Z2329⟩,⟨Z3199,(R Z7503 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),Z4680,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5676 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z6904 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7642,Z3324,Z3324⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4886,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1770,(R Z5855 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2706 49),Z7119,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3992,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1063,Z5134,Z1063,Z1063⟩,⟨Z2142,Z6290,Z2142,Z2142⟩,⟨(R u26 Z2981 26),(R (R Z7274 u82 82) u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4464 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1304 26),(R (R Z5445 u38 38) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2360,Z6555,Z2360,Z2360⟩,⟨Z3221,(R Z7525 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z646 79),(R Z4736 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R (R Z5772 u100 100) u124 124),Z1496,Z1496⟩,⟨(R u49 Z2547 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z7684,Z3451,Z3451⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R Z2775 u22 22),Z7146,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1151 u31 31),(R (R Z5164 u38 38) u102 102),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u108 Z2174 108),(R Z6363 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3057 127),Z7331,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4574 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1366 u31 31),Z5484,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2395 u102 102),Z6599,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3242 63),(R Z7553 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,(R Z4774 u100 100),Z695,Z695⟩,⟨Z1536,(R (R Z5793 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z7072,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7758,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4981 u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z6098,Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R (R Z7181 u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4150 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1200 32),Z5221,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2241,Z6410,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z7405 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4606 u38 38) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u32 Z1400 32),(R (R Z5615 u100 100) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2477 u44 44),Z6695,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),Z7584,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z716,(R (R Z4840 u38 38) u102 102),Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,Z7097,Z2667,Z2667⟩,⟨Z3579,Z7839,Z3579,Z3579⟩⟩,⟨⟨Z964,(R (R (R Z5026 u38 38) u76 76) u102 102),Z964,Z964⟩,⟨Z2039,Z6147,Z2039,Z2039⟩,⟨Z2876,(R (R Z7214 u82 82) u88 88),Z2876,Z2876⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3811,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z5035 u76 76),Z970,Z970⟩,⟨Z2050,Z6166,Z2050,Z2050⟩,⟨Z2883,(R (R Z7220 u82 82) u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1236 26),(R Z5245 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6434,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨(R u127 Z3163 127),Z7443,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4616 u38 38) u102 102) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z5622 u38 38) u102 102),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R Z2504 u104 104),Z6710,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7611,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z721,(R (R Z4866 u100 100) u124 124),Z721,Z721⟩,⟨(R Z1734 u38 38),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2680,Z7106,Z2680,Z2680⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5093 u38 38) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2115,(R Z6211 u82 82),Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R Z7245 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4368,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1293 26),Z5289,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2342,Z6495,Z2342,Z2342⟩,⟨Z3208,(R Z7510 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z586 u4 4),(R Z4704 u124 124),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1470 u31 31),Z5702,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2535 113),(R Z6948 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z7649,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R Z4892 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z5866 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z7127,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1122 86),(R Z5153 u100 100),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2153,Z6310,Z2153,Z2153⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7289 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z367,Z4500,Z367,Z367⟩,⟨(R u26 Z1309 26),(R Z5470 u100 100),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2370 u38 38),Z6566,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3226,(R (R Z7532 u88 88) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R Z4747 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1503 32),(R (R Z5781 u100 100) u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2568 113),(R Z7044 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,Z7694,Z3458,Z3458⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4927 u76 76) u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1897,(R Z6047 u88 88),Z1897,Z1897⟩,⟨Z2781,(R Z7157 u104 104),Z2781,Z2781⟩,Z3699⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R Z4104 u76 76),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1176 u88 88),Z5187,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2187,(R (R Z6374 u88 88) u104 104),Z2187,Z2187⟩,⟨Z3086,Z7340,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4584 u100 100) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z5499,Z1388,Z1388⟩,⟨Z2401,Z6623,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z7563 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,(R Z4803 u100 100),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5798 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7085 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R Z7781 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z922,(R (R (R Z4993 u38 38) u76 76) u102 102),Z922,Z922⟩,⟨Z2019,(R Z6114 u88 88),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z7202 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z975,(R Z5048 u76 76),Z975,Z975⟩,⟨(R Z2054 u38 38),(R (R Z6178 u82 82) u88 88),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2906 u104 104),(R Z7225 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4184 u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1274,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1274,Z1274⟩,⟨Z2300,Z6447,Z2300,Z2300⟩,⟨Z3175,(R (R Z7494 u88 88) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4628,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1412 32),Z5647,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2518 49),Z6888,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),Z7631,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4870 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1758,Z5824,Z1758,Z1758⟩,⟨(R Z2696 u100 100),(R Z7111 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1048 u22 22),(R Z5100 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,(R Z6223 u82 82),Z2125,Z2125⟩,⟨(R u113 Z2955 113),(R Z7251 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4438,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1297 26),(R Z5308 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2347,Z6531,Z2347,Z2347⟩,⟨Z3212,(R Z7518 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4716 u124 124),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1480,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2539 113),Z6970,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,Z7657,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z4900,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z5879,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),Z7133,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4050 u76 76),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5157 u38 38) u102 102),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2157 u44 44),Z6346,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,(R Z7307 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z375 u4 4),(R (R (R Z4553 u38 38) u100 100) u102 102),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1341,(R (R Z5474 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2380,Z6578,Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R (R Z7539 u88 88) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,Z4753,Z671,Z671⟩,⟨Z1510,(R (R Z5786 u100 100) u124 124),Z1510,Z1510⟩,⟨(R u113 Z2573 113),(R Z7051 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R Z7715 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4935 u76 76) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),Z6063,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2792 86),Z7169,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3713⟩⟩,⟨⟨⟨Z194,(R (R Z4114 u76 76) u124 124),Z194,Z194⟩,⟨Z1181,Z5210,Z1181,Z1181⟩,⟨(R u108 Z2217 108),(R Z6390 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3095 u44 44),Z7367,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4592 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R Z5506 u124 124),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6659,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7567,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z709,Z4809,Z709,Z709⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5802 u38 38) u102 102),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2645,(R Z7089 u88 88),Z2645,Z2645⟩,⟨Z3547,Z7795,Z3547,Z3547⟩⟩,⟨⟨Z948,(R (R Z5017 u76 76) u100 100),Z948,Z948⟩,⟨(R Z2027 u104 104),Z6126,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7206 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z983,Z5058,Z983,Z983⟩,⟨Z2104,(R Z6190 u82 82),Z2104,Z2104⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7229 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u86 Z276 86),Z4252,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1283 u90 90),(R (R Z5275 u100 100) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2326,Z6459,Z2326,Z2326⟩,⟨Z3195,(R Z7500 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),Z4646,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R Z5671 u100 100),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2527 113),Z6895,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R Z7636 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1762 u100 100),Z5834,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,Z7116,Z2700,Z2700⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1057 86),Z5124,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2134,(R Z6231 u82 82),Z2134,Z2134⟩,⟨Z2965,(R (R Z7258 u82 82) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4456,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1301 26),(R (R Z5434 u38 38) u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2354,Z6539,Z2354,Z2354⟩,⟨Z3217,(R Z7522 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z622 15),Z4728,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),Z1492,Z1492⟩,⟨(R u49 Z2543 49),Z6995,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3433,Z7674,Z3433,Z3433⟩⟩,⟨⟨Z758,(R Z4906 u76 76),Z758,Z758⟩,⟨Z1824,Z5939,Z1824,Z1824⟩,⟨(R u113 Z2745 113),Z7141,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4072 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R (R Z5161 u38 38) u102 102),Z1132,Z1132⟩,⟨(R u108 Z2166 108),(R Z6358 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3025 63),(R (R Z7313 u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4560 u100 100),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R Z1362 u31 31),(R (R Z5478 u38 38) u102 102),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2387,Z6591,Z2387,Z2387⟩,⟨(R u63 Z3238 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R Z4766 u124 124),Z691,Z691⟩,⟨(R u26 Z1519 26),(R (R Z5790 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2597 49),Z7067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z7747,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4962 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6090,Z1977,Z1977⟩,⟨Z2806,(R Z7176 u82 82),Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4131,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1191 32),Z5218,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2224 108),(R Z6399 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3127 63),(R Z7400 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4600 u38 38) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1397 26),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6671,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z7576,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z713,(R (R Z4829 u38 38) u102 102),Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5806 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,(R Z7094 u88 88),Z2664,Z2664⟩,⟨Z3574,(R Z7829 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z952,(R (R (R Z5023 u38 38) u76 76) u102 102),Z952,Z952⟩,⟨Z2036,Z6139,Z2036,Z2036⟩,⟨Z2871,(R (R Z7211 u82 82) u88 88),Z2871,Z2871⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z5069,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2109,(R Z6199 u82 82),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R Z7236 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4336 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1289 26),(R (R Z5282 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2330,Z6486,Z2330,Z2330⟩,⟨Z3200,(R Z7504 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),Z4684,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R (R Z5677 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2531 113),(R Z6907 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z7643,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),(R Z4887 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,Z5856,Z1786,Z1786⟩,⟨(R u49 Z2707 49),(R Z7121 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z5135,Z1075,Z1075⟩,⟨Z2143,Z6291,Z2143,Z2143⟩,⟨(R u26 Z2984 26),(R (R Z7275 u82 82) u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z349,Z4468,Z349,Z349⟩,⟨(R u26 Z1305 26),Z5451,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2361,Z6558,Z2361,Z2361⟩,⟨Z3222,(R Z7527 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),(R Z4738 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z5773 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2548 49),(R Z7040 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z7685,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),(R Z4917 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),Z6031,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7151,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1153 u31 31),Z5169,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2175 108),(R Z6366 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3061 127),Z7332,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4576 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z5485,Z1369,Z1369⟩,⟨(R Z2396 u102 102),Z6607,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7554 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z697,(R (R Z4775 u38 38) u102 102),Z697,Z697⟩,⟨(R u86 Z1546 86),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2622 113),Z7081,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,Z7765,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,Z6099,Z2001,Z2001⟩,⟨(R u127 Z2834 127),(R Z7185 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4152 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R Z5237 u100 100),Z1201,Z1201⟩,⟨(R u108 Z2269 108),Z6411,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3152 127),(R Z7409 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4608 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u32 Z1401 32),(R (R Z5618 u38 38) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2478,Z6699,Z2478,Z2478⟩,⟨(R u63 Z3267 63),Z7587,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z717,Z4845,Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5810 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,Z7098,Z2668,Z2668⟩,⟨Z3589,Z7850,Z3589,Z3589⟩⟩,⟨⟨Z965,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z965,Z965⟩,⟨Z2040,Z6155,Z2040,Z2040⟩,⟨Z2877,(R Z7215 u82 82),Z2877,Z2877⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29259 ok29259)
