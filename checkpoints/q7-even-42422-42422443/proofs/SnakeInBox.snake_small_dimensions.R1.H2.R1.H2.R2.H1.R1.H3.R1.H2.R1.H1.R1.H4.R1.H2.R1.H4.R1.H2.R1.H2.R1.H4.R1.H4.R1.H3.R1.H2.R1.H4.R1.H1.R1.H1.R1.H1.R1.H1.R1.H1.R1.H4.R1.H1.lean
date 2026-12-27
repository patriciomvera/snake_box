import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s23144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895936929988632) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 819754092523339828) (lf 4362346521) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 120953259155548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16980549875)) (node (node (lf 110511187370117) (lf 112163608985616) (lf 110511187370117) (lf 110511187370117)) (node (lf 1966254) (lf 981902380201885782) (lf 1966254) (lf 1966254)) (node (lf 103367511432038939215052822) (lf 7453313345080875483148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1056863)) (node (node (lf 44531361882121) (lf 112160655343644) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107974297) (lf 122609103093780) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 6789203551122010554406) (lf 778319) (lf 778319)) (lf 3490079)) (node (node (lf 101165808427144) (lf 13422297128) (lf 101165808427144) (lf 101165808427144)) (node (lf 1663171) (lf 103361073111100) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800360) (lf 891813888269008952) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3424599))) (node (node (node (lf 1204363) (lf 117658683621416) (lf 1204363) (lf 1204363)) (node (lf 160535408967720) (lf 1008916279774150708) (lf 160535408967720) (lf 160535408967720)) (node (lf 100949364644900102929432590) (lf 828737101985120264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577781975)) (node (node (lf 5033517067) (lf 918820096091324440) (lf 5033517067) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 8855446081551400173658) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104575551798932480008470554) (lf 76973062357004) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1958079)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 1004403883113906214) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 846767996390572070) (lf 876645) (lf 876645)) (lf 3162419)) (node (node (lf 1286173) (lf 1008926169741606952) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1004413780866187334) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 891816085681651772) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342685))) (node (node (node (lf 13221568645) (lf 14631067738) (lf 13221568645) (lf 13221568645)) (node (lf 3825541159) (lf 1008918479200059450) (lf 3825541159) (lf 3825541159)) (node (lf 1513271053890756624) (lf 828737104132898824) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16980599027)) (node (node (lf 1206980094371930122) (lf 119856968712216) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103916265447603) (lf 1004418174752014344) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810525) (lf 97863514603540) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 3691175955) (lf 981894680399265820) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 93464864358442) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 846770193803214890) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 990879889489084556) (lf 117659958689846) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7896134315035445444742) (lf 111057050468426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040714415) (lf 9003002003250161090620) (lf 16040714415) (lf 16040714415)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 123158725419104) (lf 13356032135) (lf 13356032135)) (node (lf 1053937981793255562) (lf 981897981886939214) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832787653) (lf 1098953083654373384) (lf 14832787653) (lf 14832787653)) (lf 68726792364093)) (node (node (lf 3154255887) (lf 1008916277895102488) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 1004418175020449804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733389981) (lf 103361072824340) (lf 121510733389981) (lf 121510733389981)) (lf 3293453)) (node (node (lf 48929945346069) (lf 524328) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 1099000916571226162) (lf 516151) (lf 516151)) (node (lf 16376438980) (lf 97863783284786) (lf 16376438980) (lf 16376438980)) (lf 3244363)) (node (node (lf 1269911) (lf 16107765872) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 7248535632) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662547) (lf 7248609360) (lf 16443662547) (lf 16443662547)) (lf 3342709)))) (node (node (node (node (lf 90119) (lf 837759151358033948) (lf 90119) (lf 90119)) (node (lf 6510092321) (lf 109963242897460) (lf 6510092321) (lf 6510092321)) (node (lf 121509793849485) (lf 1098999263142862940) (lf 121509793849485) (lf 121509793849485)) (lf 2007269)) (node (node (lf 900799099506311300) (lf 1080973871396290576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1008926176989413466) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 828739304498331660) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105591)) (node (node (lf 9731956877) (lf 95667980976156) (lf 9731956877) (lf 9731956877)) (node (lf 101717040857240) (lf 122609640030228) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827023) (lf 7231952430489609371686) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 3959644179) (lf 117661166649384) (lf 3959644179) (lf 3959644179)) (node (lf 178125514752004) (lf 1004413780731969604) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742763) (lf 909828287046959160) (lf 7315742763) (lf 7315742763)) (lf 3227993))) (node (node (node (lf 7158066364012550996100) (lf 11678277678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 963882482523619380) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 6789149491433807593480) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17248985273)) (node (node (lf 13624254603) (lf 10200875032) (lf 13624254603) (lf 13624254603)) (node (lf 4094074931) (lf 122610311200831) (lf 4094074931) (lf 4094074931)) (node (lf 121510733439179) (lf 990868891083964428) (lf 121510733439179) (lf 121510733439179)) (lf 8658067521)) (node (node (lf 14161436819) (lf 918833290499489820) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029082) (lf 1004413778718703654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843843) (lf 91266445082662) (lf 843843) (lf 843843)) (lf 3277113)) (node (node (lf 51129237020685) (lf 102266661453876) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 108858027212870) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 909830485801779260) (lf 7584211023) (lf 7584211023)) (lf 3440993))) (node (node (node (lf 1543577607) (lf 16912769148) (lf 1543577607) (lf 1543577607)) (node (lf 3825541129) (lf 131954818023488) (lf 3825541129) (lf 3825541129)) (node (lf 63228026183699) (lf 7453331357280361742344) (lf 63228026183699) (lf 63228026183699)) (lf 16846315739)) (node (node (lf 112709673787531) (lf 900818891721572376) (lf 112709673787531) (lf 112709673787531)) (node (lf 103366442524850) (lf 74773770788872) (lf 103366442524850) (lf 103366442524850)) (node (lf 68725987057693) (lf 891813885987192852) (lf 68725987057693) (lf 68725987057693)) (lf 3285391)) (node (node (lf 10268893319) (lf 927853683893977116) (lf 10268893319) (lf 10268893319)) (node (lf 103916399665309) (lf 122606955855914) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 93465468338218) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 990895282853224588) (lf 131953878499386) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 110514274869385) (lf 111057654505546) (lf 110514274869385) (lf 110514274869385)) (node (lf 70926084186193) (lf 891820483728162884) (lf 70926084186193) (lf 70926084186193)) (lf 3260781))) (node (node (node (lf 22541666230281) (lf 1008919579315667022) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 981902379933450326) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184259268) (lf 828739301008375820) (lf 134155184259268) (lf 134155184259268)) (lf 139105067245757)) (node (node (lf 5301985295) (lf 963882480644571160) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 76972794044428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1098986069003108372) (lf 15101304989) (lf 15101304989)) (lf 3178773)) (node (node (lf 48932092846101) (lf 14362001448) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564847) (lf 101161445752888) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 846777890384609336) (lf 7986798663) (lf 7986798663)) (lf 3457359)) (node (node (lf 1237135) (lf 14631403610) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 1004423677276291154) (lf 129206509478091) (lf 129206509478091)) (lf 16846315731) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 1335336) (lf 1106053) (lf 1106053)) (node (lf 10805780625) (lf 981883680853590068) (lf 10805780625) (lf 10805780625)) (node (lf 120960038027404) (lf 134148204068959) (lf 120960038027404) (lf 120960038027404)) (lf 2023543)) (node (node (lf 1138699) (lf 1008918476381487120) (lf 1138699) (lf 1138699)) (node (lf 11289920813158069854226) (lf 8043744299713359953998) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53332287348761) (lf 846753702739410956) (lf 53332287348761) (lf 53332287348761)) (lf 2056439)) (node (node (lf 10805715085) (lf 10469507100) (lf 10805715085) (lf 10805715085)) (node (lf 67623924949035) (lf 6980100116) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 7748461264554416341030) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162407)) (node (node (lf 12550643867) (lf 113263388508200) (lf 12550643867) (lf 12550643867)) (node (lf 13758963909) (lf 107758515585092) (lf 13758963909) (lf 13758963909)) (node (lf 16846250187) (lf 1098979471933440056) (lf 16846250187) (lf 16846250187)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 1335360) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794660253702) (lf 8265105214304626065460) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62128917192783) (lf 747672311913824264) (lf 62128917192783) (lf 62128917192783)) (lf 16510779576)) (node (node (lf 13624500363) (lf 112160386908184) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 1004393985495842824) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 91266444738580) (lf 121510733373595) (lf 121510733373595)) (lf 2105597)) (node (node (lf 10182728842672787832836) (lf 9297996768450533867548) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738222026805) (lf 1004423674323501094) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 91266713714726) (lf 1925349) (lf 1925349)) (lf 3522875)) (node (node (lf 85837127663781805736280076) (lf 117659824472116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 122608834904134) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 103361072988220) (lf 16175194347) (lf 16175194347)) (lf 3539297))) (node (node (node (lf 4765048839) (lf 1008906383028650038) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 123158993305664) (lf 1400875) (lf 1400875)) (node (lf 12470512453668770955282) (lf 846751503716155400) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846119099)) (node (node (lf 112710479093893) (lf 8264979098121896673304) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772796967) (lf 122604941901836) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 101162317971476) (lf 15101305051) (lf 15101305051)) (lf 3178761)) (node (node (lf 14429642899) (lf 1135019266753396764) (lf 14429642899) (lf 14429642899)) (node (lf 103916332548252) (lf 1004413779524010034) (lf 103916332548252) (lf 103916332548252)) (node (lf 860261) (lf 828760194950823986) (lf 860261) (lf 860261)) (lf 3342661)) (node (node (lf 778267) (lf 15033172032) (lf 778267) (lf 778267)) (node (lf 110514207752328) (lf 115455096930384) (lf 110514207752328) (lf 110514207752328)) (node (lf 1990771) (lf 990899676335702084) (lf 1990771) (lf 1990771)) (lf 3375473))) (node (node (node (lf 9740061028098481635332) (lf 85771570872336) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452199) (lf 1135026966287581274) (lf 11745452199) (lf 11745452199)) (node (lf 134155184259268) (lf 6789149493632830849036) (lf 134155184259268) (lf 134155184259268)) (lf 139104664395965)) (node (node (lf 13892722831) (lf 8043708241229526974488) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558569) (lf 122606686879764) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353229) (lf 6979977236) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 84628054252200188107210760) (lf 16912449576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806492703664705601568) (lf 105015709335608) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 9002857885863061717048) (lf 16577781959) (lf 16577781959)) (lf 3244369)) (node (node (lf 1826959) (lf 123159127523406) (lf 1826959) (lf 1826959)) (node (lf 129206375243915) (lf 1098993765584724050) (lf 129206375243915) (lf 129206375243915)) (lf 1675407238955417700) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 10939269160) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 112163609280564) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 6124949611188743929864) (lf 44535523139655) (lf 44535523139655)) (lf 2023639)) (node (node (lf 5033271307) (lf 8855401004873196158992) (lf 5033271307) (lf 5033271307)) (node (lf 133603213631667) (lf 8265123247394833252438) (lf 133603213631667) (lf 133603213631667)) (node (lf 189122443157528) (lf 945832893065330700) (lf 189122443157528) (lf 189122443157528)) (lf 2023663)) (node (node (lf 3422724115) (lf 117658213859356) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 134148203995156) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 7305757421183091310630) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309867)) (node (node (lf 12550627467) (lf 131955086458920) (lf 12550627467) (lf 12550627467)) (node (lf 13758931077) (lf 107759388057668) (lf 13758931077) (lf 13758931077)) (node (lf 13429788193594314408036) (lf 101162318364728) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195229))) (node (node (node (lf 172037) (lf 1671331) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 1008916279908368438) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513271053890756686) (lf 6936777487219280986120) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389615707)) (node (node (lf 15944059559941) (lf 98966247473176) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094074901) (lf 1004410478170505224) (lf 4094074901) (lf 4094074901)) (node (lf 8191345281055680184474) (lf 1098971775351734292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105569)) (node (node (lf 10182836931263069331460) (lf 1134992876326354972) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570860085) (lf 1099000915765919782) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 828755795293700138) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 103914654638221) (lf 138550545711156) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023060679) (lf 1099000917913403462) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943823) (lf 103361073053756) (lf 16040943823) (lf 16040943823)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 138549404860480) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380318601226) (lf 119860459274330) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16309248211) (lf 909801896888844296) (lf 16309248211) (lf 16309248211)) (lf 70926889558125)) (node (node (lf 918820095555379338) (lf 112163609051160) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101717107957911) (lf 1004410478438940684) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853197) (lf 909830483788398612) (lf 14832853197) (lf 14832853197)) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 11677319208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1135011022429913244) (lf 122607492595762) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852564549) (lf 846774593728774194) (lf 7852564549) (lf 7852564549)) (lf 3260743)) (node (node (lf 1319063) (lf 13826064462) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 120952655151184) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 107759388131396) (lf 8255332435) (lf 8255332435)) (lf 3178869))) (node (node (node (lf 110510650499207) (lf 13691387920) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452263) (lf 963883583645859918) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 801717704855011340) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609606779068)) (node (node (lf 13892706439) (lf 8855419023669752184856) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 122608163454996) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 134148204068884) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 87971199107208) (lf 112162266054696) (lf 87971199107208) (lf 87971199107208)) (node (lf 614467) (lf 103360469008444) (lf 614467) (lf 614467)) (node (lf 62129454243881) (lf 882806689282687032) (lf 62129454243881) (lf 62129454243881)) (lf 3195219)) (node (node (lf 2214830097) (lf 131956025983066) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 14966128728) (lf 129207314768011) (lf 129207314768011)) (lf 1675407238955302964) (lf 10939924496))))) (node (node (node (node (node (lf 90117) (lf 89620666974236) (lf 90117) (lf 90117)) (node (lf 6509830169) (lf 837768491032854580) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 122610311299164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980549861)) (node (node (lf 110511187435657) (lf 927851484065415184) (lf 110511187435657) (lf 110511187435657)) (node (lf 16107552912) (lf 1008923977966157910) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 828739302619283468) (lf 135804116164807) (lf 135804116164807)) (lf 1007735)) (node (node (lf 10035389081661512728588) (lf 981870486713860124) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416639157) (lf 6375997460) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 6936777503711955402790) (lf 1843423) (lf 1843423)) (lf 3522847)) (node (node (lf 1269787) (lf 13690732584) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 122608163815484) (lf 1728707) (lf 1728707)) (node (lf 1621357445551783976) (lf 891813888537444408) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3490135))) (node (node (node (lf 1335435) (lf 119857706909736) (lf 1335435) (lf 1335435)) (node (lf 160535408869380) (lf 1080973873812209716) (lf 160535408869380) (lf 160535408869380)) (node (lf 131405532717255) (lf 846751500763037704) (lf 131405532717255) (lf 131405532717255)) (lf 16577781943)) (node (node (lf 9597722763) (lf 8043483061248158040088) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 122604673818632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 1098955282677628940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445859000902036996286)) (node (node (lf 14161207443) (lf 6862999529118679597084) (lf 14161207443) (lf 14161207443)) (node (lf 138001260044443) (lf 1004406082137194534) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 846767996659007526) (lf 942181) (lf 942181)) (lf 3309875)) (node (node (lf 15944730714125) (lf 1135026961187029032) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 108858027147334) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 891816086218522684) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 13691846720) (lf 2751782921) (lf 2751782921)) (node (lf 1728595) (lf 828737105206640648) (lf 1728595) (lf 1728595)) (lf 16980599019)) (node (node (lf 1206980094170578948) (lf 123155503644696) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702591025331) (lf 74773166751752) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057755) (lf 1098976173398310932) (lf 68725987057755) (lf 68725987057755)) (lf 3219847)) (node (node (lf 3691175943) (lf 1008916278163537948) (lf 3691175943) (lf 3691175943)) (node (lf 68723570810909) (lf 122606955724842) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 846770195413827626) (lf 1925283) (lf 1925283)) (lf 3522881)) (node (node (lf 990895282853224602) (lf 131953610063926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8486430125394151096454) (lf 122609103208522) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855513644349823500462) (lf 103361341620284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 123158725681248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 1008919579651211342) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482323) (lf 990866691792273416) (lf 16443482323) (lf 16443482323)) (lf 114852675792889672658288700)) (node (node (lf 5301739535) (lf 1080973871933161496) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 76972190007308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 103361341259796) (lf 139103053766813) (lf 139103053766813)) (lf 3326221)) (node (node (lf 48930482233365) (lf 1638440) (lf 48930482233365) (lf 48930482233365)) (node (lf 516143) (lf 1004410481391730744) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1098976173398556722) (lf 1892455) (lf 1892455)) (lf 3260747)) (node (node (lf 1269903) (lf 16913072252) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 134148203995216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 134148204101712) (lf 16443662515) (lf 16443662515)) (lf 3252619)))) (node (node (node (node (lf 155655) (lf 89620667170844) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 112162266153012) (lf 10805813401) (lf 10805813401)) (node (lf 121509793800333) (lf 1099000919389798492) (lf 121509793800333) (lf 121509793800333)) (lf 16443547829)) (node (node (lf 900803497552822404) (lf 1135017066924834832) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439284441139) (lf 1135026966556016730) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 846753701128798220) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105583)) (node (node (lf 9731956873) (lf 98966515908636) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 14965997588) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 7305739406784581795878) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 6107389979) (lf 119860189937704) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259480481796) (lf 107757508788287) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 101160975990840) (lf 7181262891) (lf 7181262891)) (lf 3277145))) (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 1008918478797406260) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 6936723444023752441864) (lf 999912930287337614) (lf 999912930287337614)) (lf 17181884660)) (node (node (lf 11476787339) (lf 810731499300388888) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 14966128703) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139091) (lf 828753594659684372) (lf 138003542139091) (lf 138003542139091)) (lf 8657969249)) (node (node (lf 945853788618670227) (lf 9297969746852769595420) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227824150619963546) (lf 122606687223846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 91266713518118) (lf 942187) (lf 942187)) (lf 3359035)) (node (node (lf 51131384569877) (lf 12080119860) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027664488512300269574) (lf 122608834773062) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 945859281344397372) (lf 7584210991) (lf 7584210991)) (lf 3473761))) (node (node (node (lf 2617319431) (lf 98966985769012) (lf 2617319431) (lf 2617319431)) (node (lf 7046897705) (lf 138551887888448) (lf 7046897705) (lf 7046897705)) (node (lf 12470512453668972421186) (lf 846751502105542664) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846315707)) (node (node (lf 86321394720901) (lf 918833290231054360) (lf 86321394720901) (lf 86321394720901)) (node (lf 134153036538034) (lf 122604674154504) (lf 134153036538034) (lf 134153036538034)) (node (lf 1567320846489067610) (lf 101160438923284) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3293443)) (node (node (lf 12282175639) (lf 963882480913006620) (lf 12282175639) (lf 12282175639)) (node (lf 139100906021045) (lf 93465736896554) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315726437) (lf 7305739413381651562546) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 270359) (lf 138550948364346) (lf 270359) (lf 270359)) (node (lf 13490503876) (lf 122609103339594) (lf 13490503876) (lf 13490503876)) (node (lf 13577380161132323242064) (lf 909834882237677636) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 1008923975214694486) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 1008923977697722454) (lf 61026049810471) (lf 61026049810471)) (node (lf 14765670596) (lf 846753699786293260) (lf 14765670596) (lf 14765670596)) (lf 139105067049149)) (node (node (lf 9731956875) (lf 1008918476918358040) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 122604942589964) (lf 1515577) (lf 1515577)) (node (lf 139103322218701) (lf 1098987168514752532) (lf 139103322218701) (lf 139103322218701)) (lf 3277077)) (node (node (lf 84626873552489231146975240) (lf 14630469672) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806208975238779568160) (lf 1004418177973239864) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 846777890921480248) (lf 6912794663) (lf 6912794663)) (lf 3490127)) (node (node (lf 1564823) (lf 15034056800) (lf 1564823) (lf 1564823)) (node (lf 113813212455051) (lf 115455701016658) (lf 113813212455051) (lf 113813212455051)) (lf 16846315699) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 548904) (lf 1138821) (lf 1138821)) (node (lf 15100813465) (lf 1008905279020466228) (lf 15100813465) (lf 15100813465)) (node (lf 990904631520952460) (lf 134155384815720) (lf 990904631520952460) (lf 990904631520952460)) (lf 7986667575)) (node (node (lf 1006739467) (lf 1080976070419546128) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357093109778) (lf 8265105228598277226574) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 189122443157590) (lf 846753703007846412) (lf 189122443157590) (lf 189122443157590)) (lf 2056431)) (node (node (lf 10805715081) (lf 13423050780) (lf 10805715081) (lf 10805715081)) (node (lf 94905178124558541550665754) (lf 14966128660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471083827036192) (lf 828753596807315494) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326247)) (node (node (lf 14698127515) (lf 117661435084840) (lf 14698127515) (lf 14698127515)) (node (lf 15369576645) (lf 122608700555332) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 945857083797553208) (lf 16846250155) (lf 16846250155)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 1597504) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192706764806) (lf 8265123228703135580212) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412305) (lf 747672312182259720) (lf 53331750412305) (lf 53331750412305)) (lf 17181884600)) (node (node (lf 7453250302387237781643) (lf 981868287690604568) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107701) (lf 1004400582565707784) (lf 4094107701) (lf 4094107701)) (node (lf 138003407855819) (lf 1098969576328445972) (lf 138003407855819) (lf 138003407855819)) (lf 17249050865)) (node (node (lf 10182836931263069331474) (lf 109961632284700) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35738222026781) (lf 91266445205542) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1098969576328986662) (lf 1990885) (lf 1990885)) (lf 3244349)) (node (node (lf 103914386186381) (lf 119858847760436) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 108858899685446) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 103361341423676) (lf 16175194343) (lf 16175194343)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 102265520652346) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966965370923) (lf 131955086458944) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14698602707) (lf 846751503984590856) (lf 14698602707) (lf 14698602707)) (lf 9298289549712696230074)) (node (node (lf 702640716170477700) (lf 109961363849240) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407855638) (lf 1004393985764278284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977997) (lf 1098979471933243412) (lf 123709890977997) (lf 123709890977997)) (lf 3211529)) (node (node (lf 12282159239) (lf 7896134290838605381660) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198964) (lf 97862910869554) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852630117) (lf 846774591849726002) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 188431) (lf 16107044928) (lf 188431) (lf 188431)) (node (lf 13490503816) (lf 122609640030288) (lf 13490503816) (lf 13490503816)) (node (lf 7852679251) (lf 107759119499332) (lf 7852679251) (lf 7852679251)) (lf 3457393))) (node (node (node (lf 9740061028098951421958) (lf 9664004112) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11745452175) (lf 1080987069293920352) (lf 11745452175) (lf 11745452175)) (node (lf 16376365252) (lf 6936723446222775697420) (lf 16376365252) (lf 16376365252)) (lf 1153060609606975708)) (node (node (lf 11745222795) (lf 8265105198911463276568) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 122606955347988) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832738461) (lf 7248412692) (lf 14832738461) (lf 14832738461)) (lf 3490073)) (node (node (lf 84628054252200188107194376) (lf 819754091852234792) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806492703664705568800) (lf 122607895380024) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 882806687403638840) (lf 16577781927) (lf 16577781927)) (lf 3260753)) (node (node (lf 8191210140627507527822) (lf 131955220676686) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 120952655151192) (lf 129207314800843) (lf 129207314800843)) (lf 1675407238955417652) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 13423108136) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 927851486481334324) (lf 1466531) (lf 1466531)) (node (lf 61028331806795) (lf 6936606350433440595976) (lf 61028331806795) (lf 61028331806795)) (lf 2023607)) (node (node (lf 5033287691) (lf 85772107743256) (lf 5033287691) (lf 5033287691)) (node (lf 6863008549520194945170) (lf 8855419057754612645974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 76971720179724) (lf 1794139) (lf 1794139)) (lf 2023647)) (node (node (lf 5570207763) (lf 119857237147676) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 134155384815636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564941984) (lf 846767994779959334) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326251)) (node (node (lf 14698111115) (lf 138552156323880) (lf 14698111115) (lf 14698111115)) (node (lf 125907840311429) (lf 122608700719172) (lf 125907840311429) (lf 125907840311429)) (node (lf 1639371844329750628) (lf 1098979471933636664) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244381))) (node (node (node (lf 4630683653) (lf 1671363) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 8265105215404137693238) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513262256791076880) (lf 801715505831755784) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 8389615675)) (node (node (lf 9887580933094851559428) (lf 10201071640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852236853) (lf 1004411577682149384) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956933029675162) (lf 846774590507466772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17248952545)) (node (node (lf 1237015) (lf 112163609083932) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 860288695306485802) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 828755795830571050) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 121506840682637) (lf 12214337590) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 111057050402890) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 103361341489212) (lf 16040943791) (lf 16040943791)) (lf 3228009))) (node (node (node (lf 11208351879) (lf 13691846851) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 123158994157664) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698569875) (lf 945830694042075144) (lf 14698569875) (lf 14698569875)) (lf 70926889492573)) (node (node (lf 918820095354028164) (lf 927851484602286104) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 1004411577950584844) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 103359462211604) (lf 16980353243) (lf 16980353243)) (lf 3195149)) (node (node (lf 1253401) (lf 12080021544) (lf 1253401) (lf 1253401)) (node (lf 138551150149788) (lf 1004423675128807474) (lf 138551150149788) (lf 138551150149788)) (node (lf 958565) (lf 9002857882564526833714) (lf 958565) (lf 958565)) (lf 3342663)) (node (node (lf 1319055) (lf 14362935382) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 122610311200848) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 111057654382666) (lf 7718199347) (lf 7718199347)) (lf 3195253))) (node (node (node (lf 110511187370119) (lf 113259361976336) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959233624260750) (lf 981897982155374670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 6936804511016068513804) (lf 47834326425623) (lf 47834326425623)) (lf 1139548161054572732)) (node (node (lf 13892968591) (lf 9298140881439586730008) (lf 13892968591) (lf 13892968591)) (node (lf 31339638497305) (lf 122608700391444) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 134148204101652) (lf 794719) (lf 794719)) (lf 3408159)) (node (node (lf 101165808427158) (lf 1008905279020367912) (lf 101165808427158) (lf 101165808427158)) (node (lf 680003) (lf 122608163684412) (lf 680003) (lf 680003)) (node (lf 1621357445551800420) (lf 7453376419664914595896) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3227987)) (node (node (lf 4362346525) (lf 138553095848026) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 7248535640) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16980549875) (lf 89620398538776))))) (node (node (node (node (node (lf 155653) (lf 10940022812) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 918836590645035060) (lf 4362346513) (lf 4362346513)) (node (lf 121509793849541) (lf 120953527591004) (lf 121509793849541) (lf 121509793849541)) (lf 2072821)) (node (node (lf 684626317392527492) (lf 981894679593959440) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16107552912) (lf 1080981572004216918) (lf 16107552912) (lf 16107552912)) (node (lf 118211661586583) (lf 828739303156154380) (lf 118211661586583) (lf 118211661586583)) (lf 115457138689183988937637950)) (node (node (lf 10035389081661512728584) (lf 1008892084880736284) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416639129) (lf 14965932052) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 801731998506172454) (lf 1827035) (lf 1827035)) (lf 3178789)) (node (node (lf 3959660571) (lf 13691846696) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1099000917242314812) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 909828285167910968) (lf 1925227) (lf 1925227)) (lf 3178841))) (node (node (node (lf 1597579) (lf 123156241842216) (lf 1597579) (lf 1597579)) (node (lf 1315106070263562244) (lf 1135017069340753972) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 113813078204559) (lf 74772159561736) (lf 113813078204559) (lf 113813078204559)) (lf 16577650871)) (node (node (lf 10403029131) (lf 8264843990133075312664) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 122609640030271) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 76972793987084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067569)) (node (node (lf 12013756563) (lf 810733699129049116) (lf 12013756563) (lf 12013756563)) (node (lf 7010609527555859234970) (lf 1004410480183771174) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 882796791798988838) (lf 876647) (lf 876647)) (lf 3424567)) (node (node (lf 18143888187405) (lf 1135030259721961512) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834057990151) (lf 122608834707526) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211051) (lf 891816087292264508) (lf 7584211051) (lf 7584211051)) (lf 3375457))) (node (node (node (lf 107761535877253) (lf 15033983072) (lf 107761535877253) (lf 107761535877253)) (node (lf 7046766631) (lf 113263120072768) (lf 7046766631) (lf 7046766631)) (node (lf 63228026216531) (lf 7231970428395444469768) (lf 63228026216531) (lf 63228026216531)) (lf 16980599003)) (node (node (lf 1206980094371930116) (lf 131951596797976) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 134702859460787) (lf 122604674023432) (lf 134702859460787) (lf 134702859460787)) (node (lf 53332555816989) (lf 846777889042399252) (lf 53332555816989) (lf 53332555816989)) (lf 3227907)) (node (node (lf 5838921751) (lf 1080973872201596956) (lf 5838921751) (lf 5838921751)) (node (lf 11658630518499585720348) (lf 1004423674591936554) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990819) (lf 846770195682263082) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 12482773050) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466154191170060422) (lf 990902975072010314) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 1098981670956892220) (lf 1974385) (lf 1974385)) (lf 3195245))) (node (node (node (lf 1122313) (lf 117661435715670) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1080977173689270350) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400389) (lf 74774039298056) (lf 16443400389) (lf 16443400389)) (lf 114852675792889672121417788)) (node (node (lf 5301723147) (lf 1135017067461705752) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 122604942458892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 1098981670956531732) (lf 15101305037) (lf 15101305037)) (lf 3457297)) (node (node (lf 31337759285257) (lf 1671208) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 1004411580903374904) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1098976173398622258) (lf 7047274567) (lf 7047274567)) (lf 3342667)) (node (node (lf 1564827) (lf 13826097230) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 115455096979538) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577880275) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 109964250284060) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 927840484519837748) (lf 10805813393) (lf 10805813393)) (node (lf 120960038027460) (lf 7248609375) (lf 120960038027460) (lf 120960038027460)) (lf 2007221)) (node (node (lf 900803498022609030) (lf 927853683088670736) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 32439150206995) (lf 1080987069562355808) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108007568553853078) (lf 846753701665669132) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105567)) (node (node (lf 88520417976457) (lf 100066027552796) (lf 88520417976457) (lf 88520417976457)) (node (lf 33539064487979) (lf 120952655151124) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555800657) (lf 7453313359374526644262) (lf 53332555800657) (lf 53332555800657)) (lf 3309861)) (node (node (lf 10537361555) (lf 123158724870184) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 107758515519556) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 101162049732664) (lf 16040943819) (lf 16040943819)) (lf 3293529))) (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546759) (lf 1080976072835465268) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998050958) (lf 747672310303211528) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 140753999134904)) (node (node (lf 11476885643) (lf 83567179005976) (lf 11476885643) (lf 11476885643)) (node (lf 3557187605) (lf 74773166194696) (lf 3557187605) (lf 3557187605)) (node (lf 121510733439131) (lf 846767993437601812) (lf 121510733439131) (lf 121510733439131)) (lf 8657969217)) (node (node (lf 29139004497941) (lf 837755296893321244) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227823600260169882) (lf 1004418176765280294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13060808272824844976194) (lf 91266445148198) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3391803)) (node (node (lf 51131384569869) (lf 13423247412) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736546106338197510) (lf 1004423676470984774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927727) (lf 103359999246396) (lf 7449927727) (lf 7449927727)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 107214463828020) (lf 4764803079) (lf 4764803079)) (node (lf 7046766601) (lf 113263388508224) (lf 7046766601) (lf 7046766601)) (node (lf 12470404365078690807826) (lf 846751502642413576) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16846250203)) (node (node (lf 112709673787525) (lf 819738699360550936) (lf 112709673787525) (lf 112709673787525)) (node (lf 134153036562613) (lf 74774039224328) (lf 134153036562613) (lf 134153036562613)) (node (lf 1567305453124927516) (lf 101160975794196) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3318163)) (node (node (lf 14429659287) (lf 981896879422521372) (lf 14429659287) (lf 14429659287)) (node (lf 139100906021021) (lf 1004410480989077554) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 828760193340211250) (lf 7852597349) (lf 7852597349)) (lf 3260741)) (node (node (lf 221207) (lf 1638464) (lf 221207) (lf 221207)) (node (lf 110514207752328) (lf 111057922941002) (lf 110514207752328) (lf 110514207752328)) (node (lf 13577380161132323209296) (lf 945863679390908484) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342701))) (node (node (node (lf 9739988966106397196292) (lf 1008926174237950042) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 1080981571735781462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16376365266) (lf 76971182817292) (lf 16376365266) (lf 16376365266)) (lf 141304224719037)) (node (node (lf 9731956871) (lf 1080976070956417048) (lf 9731956871) (lf 9731956871)) (node (lf 31339772813353) (lf 76973062479884) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890863261) (lf 1098989367538040852) (lf 123709890863261) (lf 123709890863261)) (lf 3293461)) (node (node (lf 84628054252200188107210772) (lf 15033172008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705601592) (lf 105015709204536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 846777891995222072) (lf 16040911047) (lf 16040911047)) (lf 3178833)) (node (node (lf 1826967) (lf 16107798640) (lf 1826967) (lf 1826967)) (node (lf 129207314784459) (lf 122609640210514) (lf 129207314784459) (lf 129207314784459)) (lf 16309182643) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 98966985670696) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 1080962874132135988) (lf 15100813457) (lf 15100813457)) (node (lf 120960037978252) (lf 134148204101727) (lf 120960037978252) (lf 120960037978252)) (lf 2023667)) (node (node (lf 1812045835) (lf 7896134284241535614992) (lf 1812045835) (lf 1812045835)) (node (lf 102816619602099) (lf 8855401038958056620110) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549291054346977304) (lf 882782498147827724) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 2056415)) (node (node (lf 720655664502898824) (lf 13691486236) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550600218) (lf 7248535572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752589668572) (lf 828753597881057318) (lf 140752589668572) (lf 140752589668572)) (lf 3162411)) (node (node (lf 12550627475) (lf 119860458373160) (lf 12550627475) (lf 12550627475)) (node (lf 13490495621) (lf 1004423676336767044) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 101162049798200) (lf 15772246187) (lf 15772246187)) (lf 3490139))) (node (node (node (lf 106501) (lf 1638563) (lf 106501) (lf 106501)) (node (lf 100617059360903) (lf 8855446060660679245876) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 6936741458422261956616) (lf 62127843434513) (lf 62127843434513)) (lf 17181868216)) (node (node (lf 1155085) (lf 1008889885857480728) (lf 1155085) (lf 1155085)) (node (lf 3825639445) (lf 1004403881100640264) (lf 3825639445) (lf 3825639445)) (node (lf 120410684874907) (lf 828755793682972692) (lf 120410684874907) (lf 120410684874907)) (lf 17249050849)) (node (node (lf 10182836929063844724740) (lf 112160655540252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723839311931) (lf 122606687420454) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 6936804527508742930474) (lf 1876163) (lf 1876163)) (lf 3277117)) (node (node (lf 121506572230797) (lf 123157382692916) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 122608834936902) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194319) (lf 1098981670956695612) (lf 16175194319) (lf 16175194319)) (lf 3260771))) (node (node (node (lf 10134560903) (lf 1135009371618508858) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966160039946) (lf 113263389507662) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16309215443) (lf 9002857859474782650376) (lf 16309215443) (lf 16309215443)) (lf 2072701)) (node (node (lf 7526974222789667537028) (lf 112160387104792) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407757334) (lf 1004400582834143244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 882808885621522452) (lf 139103322218715) (lf 139103322218715)) (lf 3293449)) (node (node (lf 14429642887) (lf 8265105201110486532124) (lf 14429642887) (lf 14429642887)) (node (lf 1135011022429913244) (lf 122607492530226) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693637) (lf 8117414167024857743410) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 86441664369572614215221262) (lf 16912449600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490487432) (lf 6376063056) (lf 13490487432) (lf 13490487432)) (node (lf 7852679219) (lf 107759387934788) (lf 7852679219) (lf 7852679219)) (lf 3482023))) (node (node (node (lf 9740061028098951421956) (lf 109960826781712) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16040452267) (lf 1135030264822464608) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587207) (lf 747674509326467084) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609606975676)) (node (node (lf 13892706443) (lf 8855401009271242670104) (lf 13892706443) (lf 13892706443)) (node (lf 31339772715033) (lf 122607492284436) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 134148203872276) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 101715094462601) (lf 98960341893160) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 1004410481660166204) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 882806687940509752) (lf 15503777959) (lf 15503777959)) (lf 3293521)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 122610311200856) (lf 120410416439435) (lf 120410416439435)) (lf 1675403390463279156) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 13423370280) (lf 1204359) (lf 1204359)) (node (lf 6778429481) (lf 963880283500363828) (lf 6778429481) (lf 6778429481)) (node (lf 61028331806791) (lf 630578719991365640) (lf 61028331806791) (lf 61028331806791)) (lf 16577880279)) (node (node (lf 2885902347) (lf 702645109048705048) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273753084066) (lf 8855446079352376918102) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 990868890010124300) (lf 51133398278219) (lf 51133398278219)) (lf 2023615)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (node (lf 138001394393259) (lf 1004396186532397094) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589668512) (lf 846767995316830246) (lf 140752589668512) (lf 140752589668512)) (lf 3359023)) (node (node (lf 14698373275) (lf 1008919572671741992) (lf 14698373275) (lf 14698373275)) (node (lf 15369543813) (lf 1098986069003329604) (lf 15369543813) (lf 15369543813)) (node (lf 1639378441600868458) (lf 882808886426894396) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277149))) (node (node (node (lf 565253) (lf 13825761358) (lf 565253) (lf 565253)) (node (lf 1035927981061849222) (lf 112162668806202) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513271052884099088) (lf 6936804508817045258248) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8255332443)) (node (node (lf 9887580933094851559428) (lf 13423018008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299797) (lf 1004413776705437704) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 97861903990804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162371)) (node (node (lf 3691192343) (lf 927851484870721564) (lf 3691192343) (lf 3691192343)) (node (lf 35738221977629) (lf 1004410480452206634) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 828755796904312874) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 121508719730829) (lf 13423263798) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 122609103142986) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911055) (lf 990895279094595644) (lf 16040911055) (lf 16040911055)) (lf 3260777))) (node (node (node (lf 11208417415) (lf 119860190535770) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 131955087179888) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361344659) (lf 74773770665992) (lf 133605361344659) (lf 133605361344659)) (lf 68727329366109)) (node (node (lf 918820095555379332) (lf 963880281621315608) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135802102669479) (lf 76972189941772) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 945859281344233492) (lf 14832853149) (lf 14832853149)) (lf 3244301)) (node (node (lf 13745439023113) (lf 12214255656) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 122607492726834) (lf 532543) (lf 532543)) (node (lf 827461) (lf 882803388868755506) (lf 827461) (lf 827461)) (lf 3162443)) (node (node (lf 1564833) (lf 14631370842) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 6980100176) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577896691) (lf 6980042832) (lf 16577896691) (lf 16577896691)) (lf 3277173))) (node (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174669969) (lf 1008919579919646798) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038939215151174) (lf 7231952416195958210572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609204125884)) (node (node (lf 1187857) (lf 9298167903037351002136) (lf 1187857) (lf 1187857)) (node (lf 35737953443865) (lf 122608834625556) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 6789167522324991524902) (lf 778331) (lf 778331)) (lf 3440927)) (node (node (lf 101165338640520) (lf 100059853537320) (lf 101165338640520) (lf 101165338640520)) (node (lf 1614019) (lf 990896933999181884) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 891813886658396216) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277139)) (node (node (lf 6509830173) (lf 131956428636256) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 14966161496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007283) (lf 10939990040))))) (node (node (node (node (node (lf 548869) (lf 10469531676) (lf 548869) (lf 548869)) (node (lf 6509830161) (lf 9297996781644673400884) (lf 6509830161) (lf 6509830161)) (node (lf 112713566560397) (lf 122610311331932) (lf 112713566560397) (lf 112713566560397)) (lf 16980549813)) (node (node (lf 7379382255801213173892) (lf 1008916277358231568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1966224) (lf 1135024767532761174) (lf 1966224) (lf 1966224)) (node (lf 1108007568553951430) (lf 828739304229896204) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105595)) (node (node (lf 79724190736521) (lf 1134992876326158364) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622745) (lf 115455096930324) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 6936804525309719674918) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 6107144219) (lf 113263120072744) (lf 6107144219) (lf 6107144219)) (node (lf 178127595151426) (lf 1004411581708681284) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742795) (lf 909828286778523704) (lf 7315742795) (lf 7315742795)) (lf 3211609))) (node (node (node (lf 1335443) (lf 138549404860456) (lf 1335443) (lf 1335443)) (node (lf 160535408967684) (lf 927853685504589876) (lf 160535408967684) (lf 160535408967684)) (node (lf 131405532717199) (lf 1098953083653881864) (lf 131405532717199) (lf 131405532717199)) (lf 16577896633)) (node (node (lf 11476770955) (lf 9297861658262689251352) (lf 11476770955) (lf 11476770955)) (node (lf 3825639475) (lf 14965997631) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825607806998102042) (lf 990868890815528972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8658067553)) (node (node (lf 14161240211) (lf 900818891990007836) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 1004411579695415334) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 91265371340838) (lf 942183) (lf 942183)) (lf 3506487)) (node (node (lf 33537050976269) (lf 100067638165556) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687883271) (lf 1004418178912763974) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584211047) (lf 909830484191166524) (lf 7584211047) (lf 7584211047)) (lf 3408225))) (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 123158724870208) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618214931) (lf 7305757404690416893960) (lf 50033618214931) (lf 50033618214931)) (lf 16980598971)) (node (node (lf 86321394720907) (lf 810731500105793560) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702859493557) (lf 1004423672310235144) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725718605853) (lf 882806686598234132) (lf 68725718605853) (lf 68725718605853)) (lf 3252619)) (node (node (lf 10268893331) (lf 1135017067730141212) (lf 10268893331) (lf 10268893331)) (node (lf 11658900734477227950108) (lf 93465468461098) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8929278100447367282850) (lf 882798990822244394) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821)) (node (node (lf 990895282651873420) (lf 13691732026) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466157489704943750) (lf 1004423676739420234) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695761) (lf 1098981670956924988) (lf 62129722695761) (lf 62129722695761)) (lf 3244397))) (node (node (node (lf 13745036271621) (lf 1008919577168183374) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 1135020369217814606) (lf 1433647) (lf 1433647)) (node (lf 16443482309) (lf 1098953083654569992) (lf 16443482309) (lf 16443482309)) (lf 114852675792886373586534460)) (node (node (lf 5301723143) (lf 927853683625541656) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 1004423672578670604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 107757508788244) (lf 16980386013) (lf 16980386013)) (lf 3490065)) (node (node (lf 48929945329673) (lf 13825065000) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564855) (lf 909832140437930040) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 7453331383668640809016) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 1826971) (lf 14362968150) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 122609640079442) (lf 120410416455883) (lf 120410416455883)) (lf 16577880243) (lf 3187075)))) (node (node (node (node (lf 9518817189505810874372) (lf 1134996726765027356) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 15100813469) (lf 963869282075672628) (lf 15100813469) (lf 15100813469)) (node (lf 112713499443340) (lf 14966161512) (lf 112713499443340) (lf 112713499443340)) (lf 16980549813)) (node (node (lf 900803498022609028) (lf 963882480107700240) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 63225878454323) (lf 1135030265090900064) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798001593970114710) (lf 8117414146134136815628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535)) (node (node (lf 9731940489) (lf 102265050841116) (lf 9731940489) (lf 9731940489)) (node (lf 32439015923739) (lf 122610311200788) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 828753596270444582) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326245)) (node (node (lf 10537361547) (lf 131954818023464) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 1004418178778546244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 101162318168120) (lf 16040943787) (lf 16040943787)) (lf 3342681))) (node (node (node (lf 73733) (lf 12483584058) (lf 73733) (lf 73733)) (node (lf 10847144912193109426215) (lf 7896134304032744914996) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1071978770998018190) (lf 8117315064743311228936) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140753999134904)) (node (node (lf 13624369291) (lf 109961363652632) (lf 13624369291) (lf 13624369291)) (node (lf 7852171315) (lf 122604673466376) (lf 7852171315) (lf 7852171315)) (node (lf 138003542139083) (lf 91264834125844) (lf 138003542139083) (lf 138003542139083)) (lf 8657838145)) (node (node (lf 83417800140907063963435012) (lf 918836589034422300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 122606687289382) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 990883184466690086) (lf 1892581) (lf 1892581)) (lf 3506491)) (node (node (lf 85837127663781805736280084) (lf 13691682868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 108858631249990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 990895278289190972) (lf 7449731119) (lf 7449731119)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 109964250480692) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999369) (lf 117661435084864) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512451469747699730) (lf 8117414143935113560072) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846250171)) (node (node (lf 112710479126669) (lf 8264961083723387158552) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 1098953083654496264) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 101162049536020) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3350935)) (node (node (lf 12282159251) (lf 1008918477186793500) (lf 12282159251) (lf 12282159251)) (node (lf 139100905971869) (lf 1004411580500721714) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258181) (lf 828760193877082162) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 221199) (lf 1671232) (lf 221199) (lf 221199)) (node (lf 110514207752328) (lf 1098989367538212938) (lf 110514207752328) (lf 110514207752328)) (node (lf 17181843694) (lf 107758045757508) (lf 17181843694) (lf 17181843694)) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 1008926176385433690) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 1008926176720978010) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376283332) (lf 1098955282677137420) (lf 16376283332) (lf 16376283332)) (lf 141304224522429)) (node (node (lf 11745239183) (lf 7896134288639582126104) (lf 11745239183) (lf 11745239183)) (node (lf 31339772813337) (lf 1098955282677751820) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 120952453726228) (lf 139103322218653) (lf 139103322218653)) (lf 3326229)) (node (node (lf 84628054252196339615170568) (lf 16107044904) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 96718788228421268288241696) (lf 122607895248952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 846777892263657528) (lf 16040911015) (lf 16040911015)) (lf 3211601)) (node (node (lf 1564815) (lf 16913105020) (lf 1564815) (lf 1564815)) (node (lf 120410282221707) (lf 122609640243282) (lf 120410282221707) (lf 120410282221707)) (lf 2007157) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 100066497314856) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1135006070465888308) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 134155384815724) (lf 1695823) (lf 1695823)) (lf 2023655)) (node (node (lf 2885787659) (lf 8265105194513416765456) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 8265123242996786741326) (lf 102816619585683) (lf 102816619585683)) (node (lf 189121973370904) (lf 891789697402585100) (lf 189121973370904) (lf 189121973370904)) (lf 2056383)) (node (node (lf 1204243) (lf 113260167282716) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 14966161428) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709958095008) (lf 828753598149492774) (lf 123709958095008) (lf 123709958095008)) (lf 3244331)) (node (node (lf 14698111123) (lf 123158993305640) (lf 14698111123) (lf 14698111123)) (node (lf 15369609413) (lf 122608700686404) (lf 15369609413) (lf 15369609413)) (node (lf 1126030764498567338) (lf 101162318233656) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178845))) (node (node (node (lf 4630618117) (lf 1638595) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 9298167918430513791028) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 765686708812726280) (lf 62128917192721) (lf 62128917192721)) (lf 2056315)) (node (node (lf 15944059559947) (lf 1134990677302902808) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852204085) (lf 1004406080123928584) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956933029675210) (lf 846770192460890132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105585)) (node (node (lf 10182836931262867980292) (lf 1008892084880932892) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064504349) (lf 122606687453222) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 7231952432688632627242) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 121508719730843) (lf 131953475846196) (lf 121508719730843) (lf 121508719730843)) (node (lf 113812943986823) (lf 1098987168514957382) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194287) (lf 8117513251714218213436) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 13423370304) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966965346314) (lf 117661436018774) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 14430134419) (lf 882780299124572168) (lf 14430134419) (lf 14430134419)) (lf 68727732084845)) (node (node (lf 918813498284261508) (lf 1008889885857677336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107957927) (lf 860288693293219852) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 891816085010481172) (lf 123709890977949) (lf 123709890977949)) (lf 3326217)) (node (node (lf 14429905047) (lf 8265123215508996046876) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 1004418177570586674) (lf 138551150198940) (lf 138551150198940)) (node (lf 893029) (lf 846774593460338738) (lf 893029) (lf 893029)) (lf 3227975)) (node (node (lf 1319067) (lf 1671368) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 14965997648) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 1098986069003206724) (lf 7986896979) (lf 7986896979)) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 98965710602256) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419407) (lf 1135039060915486832) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254343) (lf 747674510937079820) (lf 65426915254343) (lf 65426915254343)) (lf 9445872513900345000124)) (node (node (lf 11745222791) (lf 8265123213309972791320) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542185) (lf 103360468844564) (lf 35737953542185) (lf 35737953542185)) (node (lf 9298167940976811278492) (lf 134148203937812) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3490077)) (node (node (lf 101715631349897) (lf 109963242799144) (lf 101715631349897) (lf 101715631349897)) (node (lf 581699) (lf 1004411581171810364) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 882806689014251576) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162451)) (node (node (lf 2214830105) (lf 123159932829786) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 6980100184) (lf 129206509461643) (lf 129206509461643)) (lf 13724936101522781798452) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 13691543592) (lf 1335431) (lf 1335431)) (node (lf 160532187643908) (lf 981894682009878580) (lf 160532187643908) (lf 160532187643908)) (node (lf 100949364644900102929465358) (lf 630578721601978376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880247)) (node (node (lf 5033385995) (lf 900805697581842456) (lf 5033385995) (lf 5033385995)) (node (lf 8929043885775664726162) (lf 9298239994716249522262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033349713947) (lf 76972793921548) (lf 50033349713947) (lf 50033349713947)) (lf 1958111)) (node (node (lf 5570453523) (lf 131951865233436) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 1004400584578973734) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 8117414160427787976742) (lf 843877) (lf 843877)) (lf 3506479)) (node (node (lf 8043618171440365453450) (lf 1008923970718318632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412634141899923931268) (lf 1099000917779185732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399517284) (lf 882808888037507132) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293533))) (node (node (node (lf 9463472261) (lf 14362632278) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1008916280176803898) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716473473078771728) (lf 828737103596027912) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8255135803)) (node (node (lf 1206973497100812292) (lf 13691453464) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852171285) (lf 74773166686216) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956382669815962) (lf 97862440861716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3187075)) (node (node (lf 5838675991) (lf 963880281889751068) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 1004411579963850794) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 828755797172748330) (lf 1892515) (lf 1892515)) (lf 3473729)) (node (node (lf 846764701413228684) (lf 13691699254) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8486466157489772093634) (lf 1004418179181199434) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911023) (lf 990895279363031100) (lf 16040911023) (lf 16040911023)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 119860190797914) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 963883583377424462) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 74774039101448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727329366077)) (node (node (lf 1140973575) (lf 981894680130830360) (lf 1140973575) (lf 1140973575)) (node (lf 100617327796375) (lf 945832893937762316) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766861) (lf 990895278289027092) (lf 139103053766861) (lf 139103053766861)) (lf 3260685)) (node (node (lf 31337759301653) (lf 12482723880) (lf 31337759301653) (lf 31337759301653)) (node (lf 516155) (lf 122607492759602) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 97863514849330) (lf 16443547845) (lf 16443547845)) (lf 3195211)) (node (node (lf 1826977) (lf 15034024032) (lf 1826977) (lf 1826977)) (node (lf 12175256455500754599946) (lf 14966128720) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846332147) (lf 7248478288) (lf 16846332147) (lf 16846332147)) (lf 3309941))) (node (node (node (lf 110510650499205) (lf 131951059927056) (lf 110510650499205) (lf 110510650499205)) (node (lf 1425552) (lf 1080977173957705806) (lf 1425552) (lf 1425552)) (node (lf 103366625961301253300994070) (lf 7305739392490930634764) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1056879)) (node (node (lf 44531361898505) (lf 10469310492) (lf 44531361898505) (lf 44531361898505)) (node (lf 11511025036863824265240) (lf 111057050353684) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778327) (lf 6936741474914936373286) (lf 778327) (lf 778327)) (lf 3473695)) (node (node (lf 828750302635278472) (lf 112162668757032) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1630403) (lf 103361072848956) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 891813887195267128) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3293523)) (node (node (lf 2214797329) (lf 138554572243056) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 134148203995224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16443662517) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p23144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98610c8260873f0df41cf44b78a0a12da201c38108050ff61c083fc87f70e041fd442b8a1210aa214c509085110be284842e85c70d9c17142e786ce0b9a174c36705d10cb61b2832c864f0d94193432586ca0c9211ec217047908fe10b823e84c70864131429b84360a6a14fc21b053d117e1c1845e8473085c11c43c586fe0f12247c507091d1236283848c8917141c24542e186ce0b82172c36705c90a8e10d82a2853b086c14e42a184360a82132c21904c90f1e1bf83c687870dfc1e143bf86fe0efa1e0c37f07810ffe1c083fe88030e0420044878a0e121a244c50709113b4e2da8de8897f141425f44bb8a0a12ea25cc505097112f628284bc8a2f140c28b45158a06145228dc5030a353b2e1bf8eca9d5308647544e198a0e38620e4c21b03913b463d486f18fca1bc211dc57504751bee37d81d49d9f00ec1c74ebb829a3aec0bc47838f5e1e0a392c7e50e49016e02d81f29d9b17d41c7874f0fbd3b2e0308575078d190610d86470c820a8a07bc0f701e600a2764c4fb0d5e143a28cc4e70a313b1e0fd8333030a06ba762c19b01d607ca75cc2091d713b0e32383268a2713ec2894ec18b6616c42a34ebf86ce052c1704e8d8d121a44339438d86ea00ec09a8e8d07193af61c1837d08dd3aee2838deb1d6218842464e4b8d66392c75785469d7313ec357850f1ca20dc2194c36506511c6e39b871a9d6f3abc7584eb5803a0212759c68b0cf13ac602b823c9d5f15cc2b786a29d5b191c1944e4b8d66392a3e8c7bf0dab1e8c36a417f842205fa38ec5cd0fa21c72755c0e104dd0cae1b2832a9d53165405882629d4f3a747514ea58b7e16ec2a3449788ea125a751c09704ad3a862a7838c9d3f162404b8e7f04ae3a7670386d89d371a4434386329d331a943314e97829a122a1c5c03707153a560eb81e102f13a4e05082569c4b15542c48375012e00dc712474f8f461d3a748c1d703c205fa747ce1502691bb63d186ec9d1b1d44377c7370ddd3a2e29c853b0ca537ae2ba8dea9d1316ac1b180e104d93a1e354836e9d0b13ec35584370a213a0e1ba838b8aaa0e2a740c553005e38da73fc0970f8d39f62ab8589012e388412a8e7b9c0e1c1273cc5d5023204d414887210dd1037606e86b10d4539de1bf85090a0e0f1a73ac0a104a91c863f38720830303c408a417d82fa07640c04e738252117a169c36105a539c6018838b00da39be36987489c9f0d747274e6d80620e2a11dc21700c209e411d4e6b85ae37aa734c0a907f9399e2838df1005206340f94e65886e10c44464e638e7239863f9871c9cbf07740f781149cbb1fb437a40dd8c8619042a340d981b2004c06e4e5b842e08ea6f5c2171bd539660c384a49caf16ac2e6442d8a1203ec2164e558c92116425d4e5389f6082472785111ca31d043d6c7af0f59393e10483729c9b18fc0c583129c9716c43514e498a0613a428c4e478a0a0d9432886a28cef181433b41c98bda04a414f41c7838e075c0e44e458aa20892721c56b00a20eba720c0ad0a7e14f429c8265032a00a271fc2431c7b088c71dc06f1c731c1c369c7e90da514d629a8d949c6f0aec11345358a6a18c231ac6470d4518c631a86890c6138d60de80da9c6703f406b4e318d9a1c22717c6450ce538b612682229c5719742cf47c78056040405f46c78e96171c36387c70b3538a63a98746870f0dd41c34e278a5a1f0c3f387b29c4719742fb4e21806a089a6bac5c71a9f161c2cd4d3b807e043c06b4ccd834204da1c7c375071d32162c4859a96db0e2c2cf87158e961b363f187c6821b06e408680d28d7f197c2fb45359c461afc2af8d75007a365c2a485370a6a14bc5b68b6f044e088c1528245049a344c62080570d9a08f411d8d3b04ee333415682b91a9e35ac16f8c85005204940f981130e2932162c483750a9214dc2998015007e0a84642830b012e389238ac5370a6a00a4042829702f6082c1a846cd8a6e14bc1228e208d7f157c6ba803d06ea15241c58d970122006c2af8d75007a152429b852f0e8e1d3c35f86cd0e2a1c3411182451a2608ec13882670efa34ea711c70d0d9a1d3c2af8d75007a0dd47114e2584ae1c5435f8747071d388e2a4838e9c43344c138823a9c3f06a40614e1d8ab200ec1c74e1b8ab60afc1134e198c4a055c2454e17826e385638586eb8f9e1baa709c1d50f261fb437d475d8eba1f9c36c4e1180860e7a706c6450975023e05380d2811b023c008808c8a3b140c28e45a1870238322cec5a10a421672707c5870b3d38362ca80b107fd382632783269bff00147064711814e09c4130467d8afe3824388442d8b8210b233dc67b0d0e19f202fc05f0051001e00380031bfd38362ea82908e27142421646cf8d9e1c4a6fccdf90e291f463f987d09c171f9c3ae47538d7e1d4a704c7e70f6d381e3f387149c0b1d543af4e0380061df62c482548d931b243be4e01800e00043dcc56507591b0e36187b88eab1b0c3aa4dff8b0e0f826fec7610fc61dea6fdc59f0eba37e63f387c29bef1f9c38847178fc61c5a6fac7ab0dcb1f543724df3841a032c0e04df182a205540144def82a6053c0144ded8292051c0144deb80c208f26f4c50507ce10b21b8c35d06e10a6610b853b053208fa6f3cde705660a9c6a94d6f9ada171c6b74de79a9a0aa46b4438986ea0e226f2c20906dd) (q (ReplayFast.packedGroup 6 0x12ea0c7c0eb01da00a20c6c18f031a3ece03e807700513ec60c2863b06253ebe35384c30a213eb635c851c9ebf081c2198f5e9f57184c0a282d4928b10c44a249fb9f5227ec26289209f53130c264891a9da3080c76848a78986229a7d3c20302e1270609e813f13813e9629c82628247049c09181f29f47114c2434fa183220d240df4f9f86ca06440f94f3189e63cc47c680289f3b170407d842e85a705141694eeb84123baa18ac63f03161cac18a4df581c607e42198f3d1bea040a7a9cf5302053e6e01f80d29f33114c24546f98df21bc40b54f939f26065c14d4f97809608ca7c9c1c91f260a727cac59304c53e4e2f584ba9f23053c1704f8f883e1da63b487aa9f1b06340e04f8b827e07527c4c15709193aee75d86629f0f114c34884ba85a7184c1694f858f4a14427c1c3e71efd3e060cb81f29eff1a1c34584bd1efb078c38946f589921bd27bdc14d1ca53de60f184bc9eef114c70c4f75806e0e3c05f8f738dc61d427b8c6c30e913dbe378873d06e53db61f385170a2a075c34384bc9ed739740d84f699bd60f4a7b3c2151e813d9610a85169ec70ecc1e54c2d98ba09146164e498f261e9a107c20f0d7639227b0c37103621bdc3a04f5f81c6040a7aec4f108293d6e0d48cda9eb33cbc1c74f57841a01f4014818d037d399e0658e669e77061479d4f55831a063c0144f3b86763cea16fc1f305be09ea7a9c6e50dfd3d460c681c29e9f0e842104f4d8b3e1b8c3e64f4b8b5e107a7a4c5e70d4509b62d7826c9e8f15fc7a2c6c30e0d3d0e3a087ad0a25135632284d50cf13d0635a85189e270d047894f3f8d3209ea79ec4c90d4e144272bc7ab0fa61b943d28e6101c216ac72b87e7048e041279dc63b06293ce61c8840c8ccb0dc43328f378f9e1cea79ac39107a93b7e35a8ede9e671b0c36d4f0183263c02774c2091dd11f5e3eb85ca9da3144c76881709e6303440e04f2f8e1e1d42796cdf50a253cae1b78edd02e11206309814509013ca60c5863f06293c9e1c883cc9e4b08347504f2383161292790c4f31dd93c7e1c8840e9e3b076c0f481789e37052c1734f1987ce103278bc0571cb53b8635d8ee09e2b16dc2e74f138d520dc2788c19309793c3e1c884729e1b15d41e244ed89da083c28b4f0b83c60452784c187098e3c1e31c84a49e0b093462f4f03841e13a428b4f0187ce12f277fc5571daa38c42cf44eb89d6145277ec20b03813bee1f3842c9df3085477bc4e50a353bd60ce865109793bce1d9842a9de30ecc217869909193bbe0fd86ad06e13bb61c884149dbf13bc76f4eeb8d5e0dc2774c6af06e239442884ee78fa61732772c0a901b53b8e10a851a9dc3085428c47d78fae144a76fc20f0a353b7637987408faf1eb43eb4edb8b5e09ba76cc6c90e993b3631c84a29d8b17141434ebb8f9e1e9a75bc14b02f53aae029805503e53a860c980cf03813a1e2da842e9ceb006c0424e718ab23b32736c20b02f139662da85ce9ca70ecc2464e4b8c721f5271fc0e302091cc639887b09c5704a42f682a09c47085c7254b6d86ea2db270dc2171d75379610b8eb68fef0dd473847f5805e38fa3f9c5531c451fc62a98e2a8fdb0d7472945198a0614623f5c5051d891fa60188ea08fcf0d8c75547e586ba3a1a3f1c3751cd91f762c58e748fab13f472c47b986ee1ee23d7c0391c35043601f810c8f47185c31546778d6219da388c2190e210dce1ae837284db0d8c13643e586f20f92288c4fb0a210ea61bb83a8875f0ddc1d742d586c20b52137c36304dd0f861bc83e08f2b0d746f2436f86ba0dba1b6c35d06d90dae1ae836a8e8b00ec1c4444f86f6113a1d5c37707550eb61bb83ac87630ddc1d8444b86f6112a226c37b0899128627e84a0894b13f4252441f8a02107a37ec7450df91d0e3a287428e631d1439841d58f5e075237bc7af0ded1dae3d7876a8e6f1ebc3ca46e78f5e1b9a379c7af0de51c3e39b870e8dc71cdc37146d78e6e1b5a007c7a3001d1e7e3d1879e8f1b1e8c3c647758f461dd2370c7a30dc11dfe3d1877e8fa71f543e947698faa1da23c0c7e50f011f3e3f687ea8f271fb43c9472d8fda1cb2381c7f30e051b2e3f986ca8f231fcc3c847678fe61d9a395c7f30e551ed63e787dc8f3b1f3c3ce478b8f9e1e2a39ac7cf0e691ca63e787288f371f8c3cd47718fc61dc23b0c7e30ec11cce3f187328dbb1f8c36e47878fd21e1a3b7c7e90edd1c063f387008d7b1f9c35e47778fce1dda342c7f70d091ece3fa86848e071fc4342452d8f6a14b2380c7b30a59075638081d48dff1bfc0ea46fd8e06075237cc6fd03a91b2e37c81d4801f1b2c00746c58d8a003a360c6c1001d1af635e800e8deb07f427d85110f4e1fb437a8185035e1fac31d86630f4a1fcc39582b106253b5e2a98e3686270d7c189431586be0c52253c4fd094d128e27e84a288fb13fc23e447f89fe11fa240c4ff09011086280842087bf0de41ef43e386f20f8a1eec37907b911461bd84508a1f13ec2874ec984123b22761c3651d8538362828e0c9d671a4c7594eb1842e3ac274bc5071d2d3ab61b28eac9cd715d47354e85840e3a12727c6af1c9d3a4e2c58e929cd30e047344e738bda39ca70ec3751c393b562ab8e209c9b0d7c7264e4386ee390a708c37d1c2139562828e549c130d94704427b86d209ea12fc21904bd) (ReplayFast.packedGroup 6 0x2e5c2aa905780760e3c82ac7510dde0ab409a4559912a1414284855915d639a40548407080614e447ac5070a122fe46fd88f48ab315645894e1d8a0a142454dc0b10b2a100a47ec5e3054115662ac8c0e91f3173c45345598ab200cc08d837b01ce22540f681df17f205e423a8bb102620efc37583c90e9a0e2c5cb45598236039c44a81ed0a0e077c28285090352069c6018b830ab2304c2338bf902f62e5c23a82c70aaa2ec41c68dfb0a7214ec2018021060a0ab414f8b5c8ab306a460181a10886039c44a81ed03be23e45fc817908ea2ec41df83c9172e0afc2ac48f98bde140c282865509ee2306202846e81cf2fe446080e711e3119c2e840e78ba22e5c460889508c62c4c5f6847517621d143a387510e9a1d2c371878b0d9a12645cb803b01ce230428385050a1223c45e5840917be37ec6078aeb0a72155420180b1169216247ff84370b3523c62848507172e0dd444a869f0d1a14145ef85cf1bf6303c2b185550b0e1c0422288f1086223e2073cbdf0d3e1a3428185cf01ce23ac476c43111d9039e28488e681cb039407386bc8ba31a3434d862a8ab3141c282803b0ab238743a8874d0dde1ed409a85f7022e046c2e8845f17d923064608a9b1806140c47e8bf90a1a2f7a460cc030a06230426188c2918314144604a9b8c0a2a6a773c49d11bd2a762838505209d0efe28385050a120efc1e085390036100a54dc6950d1a19ca47dc31706a1228e4518a9b11ee132447d4a9b898a131c47e48f588ea2ec2136c0e904d923be24a87870e9122567738894911f141c44785070a12225c2198a78912f140c2838a82912b225428185071506225444b85070a122f7c44cc43114f1225e2838a848e7f1cfc1b9489591de07c428381df0a122f7c47a8897112a2a542198a6d1536226244ac1f10a0e077c2848431086e297c54d8894912f07c4281850703be14245498a9d086a29ac44b8a9b8106045247acbdf0a06141c28488f515262a7421a8a6b112e020c79a48f597be141c28488f51806102c2048c0f172e2f2c2aa9055086210dc52f889501062a6c1e750558a0e142454a8433083229b444c8bb101062a6e7658acb166a012c3fb48f58a1a2fe2479c5030a0e14142848a99153610c454848ef8a06141c28488ef11e63b9c47a843117bd3b9e34f868d0b9d1cfe773873e91130824357863909860cfc4448f379e6e198a7fbcff700e9414e1e5808aa0a30b5c18442ab855604da827c3831ce541361678290a0970afc1124adb95b63b2c569504980b20f02333c6a70ccd411e04182868ccb1aa431c8664a08b15548054f0d80c23c324a2c34b1d59229e4a2893c9147228c45388a48c6b1acc31a4f719ee215f2785c1d71e15410e2a685f4a00f08547d6472d8132401a189c7b30e5a0c4a7f7c0990b0e3fba820c2a10a82098a81fc693096d40f635b862b0d32173a817ce27205d40ee15c81a71c2e089a81cc5391cb540de2ca8400a06b152c80290339e8a088a818c099017d40be2e3859aa05b02642c383e0a0570b5c11e50298ace3e5a813c5650afd409616b829ea0471bbc09a50219d1e3b5280fc0af01620caa6fdc3bf078e01641ea47338132161c6fd83e0868f089c1a387330e11407608f82a90526405c113501b8aba00f411350198c1a0b2a80bc7210e093d860fd8f6088a3047c2ed8450a02b26a44d583331215404e0b38070a0230cd44d546cf8d9e1d42807cdf70461403600a802101a9402e1c787150b353f3615f8fcd0f5d40261b283670bc60b0c14e4fcd8ba63f3235fc5d30d7d1fc62c487f0a00f12741f14fc98aca01342be806f086a0eb2718ce310b351a3e350868f1f9140162b28e058b8e15f238ec0c3098e383a2d5c0970e0a1c343848e070dc21b3412a80bf0f8e166c2cf85ab0d4a1c743f34e018832001c7028e00a00715942be50018cba2db27e3c5d30be939be018838f1cde01ba4b9cfc712e53ee601c816504923ee27acc03d1eb2089211fc29d053614ec00e823e9fff025c05f426586ca0da42ca80b104c93ff67a2857c9ff716243804ff98aa23d1c7224ff79c72088a7ecc68f06ce1a74184860d0c551ee608c82ad1fb11dfe38287530f711a5e3bf870c83cb1a5c0f2846508ce12ea7fac57500c208fa7f9c039056a05947ec4ff1803603527f7c7050e1a1c2470586e10d9a0f8405f84350b353fae2ae8fea9fdb026438686e101853fae01e8fe99eb2089a7f3c56507513f9602c83c49fc714345414fc986d23f227f0c1290bda0a8a7efc041073d3f7649580be940f0ccc5034fdb812e030a751c5891d4524ae36e870892472494491833512553f6609a8e151c893f5e01c81351c2a08927eac03d07113f4e2ed811f089d3f460b481349f9f089c7e6c5f51f971ed43854fc98b9e0a027e3cfc705e20bd44634fc791560bcc4ba41eb8d1e1a7431541dd83d607740bc4fc586ce0da47e1c0570471172e2d585ca91130cfc3f2488786be18ec38148839112220c5318435110d220e21b8431110522264448a65086629ca7e0c03d1e5f0e1c79782229e9317ac7a4421f8072087a7dfc55f1c213b8e35d8ee29f7b078425f4f4b81d23d2a296c6c90a593eee0a681789d77130c31c86a703fa3cf41a18eba9f1f081c0718f8f0a250716067820d03893ee60388fb79c72089202fc1f30246017a7dac19d0ca2))) (q (ReplayFast.packedGroup 6 0x119457d8037071e1d1c3a8874b1c161b8c36680df07c5039e2c38007093a1cb43b287631c161c6c36487c308a22bd40b08af30a96383c32a866115f20c5c0734161800e152c7518e0f061619543308af901cf0b141aa40df81321c72003cb1301be22545cb855d01ce2bac01b8007025a3fa206fc895172e15740738aeb006e2c4c06f8161071d037e06f8895172e039c57580370ba2001c281850508c62fb45fc811b071e1d1c3bb844d0922255c2798a8882c3039c6018b13112a2e5c57580370ea21b8c1e080c31692026444640df8ba205846018bf9000e2c4c0b48b7301ce2bac06f81a717060b1c33881a106b5037e44a8b9701ce2bac01b80df07121d4437180990185106e0ad80151d69058644a8b9701ce2bac01b80df07121d4437785070a0a12745f683831ce62d745898119035223ea06fc895172e039c57580370ba22f2c70e8b49012e037c5f684631626300c0d483890ea21b8c06140df81ce2bac5e58e1d1692025c44a8b97006e0dd40038aab09f2106c5898bf902c6058408d8c0f1d061d1c3a886bd0dc6025c01b8e25018602fc0c5863f0faa037c709441b81ce2bac70e8b49012e22545cb803707121d443718c0f0aaa162406184c716d90f060738aeb112a2e5c01b81a91fb5039e0738bf88557140c283822d94d610c453640e7845a300c07384f30556225c28485051cd22f2c27a8895172e1744589803b08c62fb40038aab0a0e13e44798a81150e29e43a3849f07810aae2848505045a300c07384f31cd22f2c00385d11626059c5658895172e00ec2318bed06ea140c24884751762303c02c8e770aaa161c2b1838f15121d1c222870081cf174430285d1000e08b46018b1302d22dcc44a8b9711e61d1c3bb82ab0586303c2aa846317da0dd434f868d0a06141427b840917962f7c2e7858701ce124447a85630e0211144ab812d1465039e282850309ee22545cb88f30e8e1ddc2e88b1308c62fb408d803b000e2aac283844d01ce254c20d8955025a28c24a9c5070a12254c0968a2e8837046c3bb844d0a0e13e41e08431153d0aae2e8822d18062c4c2318bed02362d7420d85d1045a300c2318bed16ba176c0f381ed0256001c5898167159600fc44a8b9700760dd423a8bb1181e0dfc02c85551cee0e3c29f85630e8e00a438080a70b122d22116c007045a124447987510dde130444a8b970a0e1414589846b007605a41c18e7316e62d7408c899f170606ac155499f8ba2001c2818505058e267c09686051466131c51b499f823222545cb803b11f70ab409b422d91e608b43a348f3912a2e5c1c38555181d08b628284c1112a11ac28385d10bc2117c0108b13070639cc5ae8119172e00ec1ba81ed0a061a6c2848bdf0a1a2a4c5358a9907963b2c6fd8b3505d214e451d840317960f6c35e822d133d22562e880070d3e1a34233846518062fb45fc8b1302ce2b2c82c8bb108ea225447d84071796173c5ef849d11e523ee44a83910ba211945f68bf9000e2c4c0b38acb20b22ec423a84671806141c0ef81e715d607040d4893e912b17442328bed17f2001c5898167159641645d8847508ce300c28185071fc62f7a446ce1d17951a16028856b0759106e2ed844e878318e4353849104061ddc1bd811b02c2113c07285d70dfa1ec4342841b1f5d0e9e1c8888c81cf127c0c58bcb1c3a10245a48c0f1c4a2baa003cb13000e2e5c0738c0307822fb41d38bcb093a303c2c3803b02363a0c3a387511c161ddc37783e308a204c409a80a116ba06840d582a5169223ec5c143c1981e001c5cb85070a0a0e0c7398b5d162600ec08c90551d05039e0738bed18262c4a073cb1320ba003400190630ea21bbc09881a1074e2f2c0508b4901322bac073889503da141c0ef850917f205e423a803f176201641e08083011d417683187471c16303c1d38bcb0b0e0f8c5898c1320c22fb2609c007172e00ec83187510dde141c28283831ce6118c5ae905d182541868308bdea0cb016473b5063981e001c5cb8555070d41866078007172e155444a8447088a418456590630e8e0e1a831cc0f000e2e5c2aa83a71796161c1bc8e0b07c210645d880591cee158c3805061981e001c5cb8555074e2f2c2c383790a0e142401887e30e8e382c1f0841917623b2c59a804b0d79416e3778130800f001c5f680e7112a07b40ef8bf902f211d482c8bb08747161c24e83dc800f303c82d8c130aa60df41d38bcb0b0e0de4073889503da141c0ef85051ce62d7458985d502320ac42308c0302f21fcc82c87d90fbe2ec470587010dda0e8c0038134a0b3141c2849058a0bf143420c8a7ca0bb04641588134a0b7039c44a81ed0a0e077c284846517da2fe40bc84751762416602c83c9078115663a68388874f15645f69023074e2c4a811c5070a0a14241fe83fb00421b7e2a0845e874f303c82c8aeb006638745a480970a0e14141c0855917da39cc5ae8119074e2e5c2028c030352030c36f86eb02610e9e82c8aeb0066141c28283810ab22fb47398b5d023214241ba83a70806008422f85e118260e2c15890230ea10e9e2aa83751c3a2d242c4905915d600cc04b85070a0a0e042ac8bed1ce62d7408c88950a72150422f801d0716389473b87470ea22ec435e86ef074e04d41478700a0b3141c28283810ab22fb47398b5d023214247348c0f080e) (q (ReplayFast.packedGroup 6 0x18342f786051156222445b43c18a7a2e9429e83c1026a1b442948b770aa215e415282c70d8e2b2c01c824b1ffa08922bcc53d164e1b4434f868d0b9e1b1c2818509136e27f44f982ad056a10cc4bd8acb13c221fc16b8083061114a63968aaf0a5214ec2a885788e5b14f4294853914ca2e842a88bb51aea1f3438786c700720ae411346d18a7a171c5da457981be15e401c903a8af3141c28281170236117c579453d8a12141c765813520b22c94363854f00760e3c3a486c316562a7c59b43c18a5214f41e085790a0e14142e985d515e639cc4bd45798d8e0f0415f854d0bea1f8438787af0d8d14a68328b270a5215e436345298d8e14a44bd8a9d15e61b44565803904961544112870d0dda127c295c11b1fa114a68328b2700ae07b434d82890a520b9411e4529a0ca2c9c7588f170d8e1544156852904ce2c9c02b8271167e14ac5578723807e1ba608780888a5700e429545298d8e00e4156855104ce2c9c2948aaf04e22cfc295c097044e1c14703872104aa14ac3914529807e00e415682cf164e015c2818ba5021e02140ad8301093e0f2c73c83c108ce2eb42868391145504d62b185670aca14a456d9065026a1b1a368d0650dd104d62b385650a522b6c09a8563164e15e615682b512f615e45654529849a14a231fc45f08dd14a62b385650a5225ec09a82ad0d8d14a6346869b0c661a3434d862b0d8e04d42f182b90ace159454e8af30d8e046c4ab8167005a04d415285290ac6141c284872d1d9639dc575863f1646011c00e86d1155e1af41508097062e2c72396cb2705ae0a7c00e902a8c7f159c2b28a9d15e6046c4ab8167005a04d415285290ac6141c2848ecb1cee2bac5918047003a1b4436b86bd05421d4418b87e9163a18fc0508a6d0e5925ee283850915f904d62b28567026a127a3b2c24d04491c8e16782d7169e046414841358aca159c09a8ad107811ba6593857980ae40aa09ac5650ace147c29385630a0e141409a8af3070639cc23285e10eca18fc22f803b022e00741c7838d1cee1d1c0b38b2715762d3c3908a34826b2c042b285670a3e149c2b185790dd204d4363811b0072059c56d9059164e3ac416782d7169e0a444bd87230dda04dc589c1a1161318141ad41358af22c242b3856515b6147c017824d044a1c3437686d500e2002c09a4b09960215942b385270ac641645938eb100ae40ac1678b4f023e0a4439186ed026b1b1c01c81348dd315e458085650ace147c293856305860b1c3b28039023625ec09a86e90dd61c843858225049a2b6c82c8b27169e28d68268eb092f700e40ad816715b641640208b2716ee015c81d8085021e2aba2bcc51f0a4e18fc3b2811b00760e341c787470eee113c248860d0d3e1a34281897b0af228d24bdc50312f528d62e78a3496031a6c346863295fb2d3c7658b1e95e7141c2848b2d1d962e9a578c03f01152bae73b804700e12b6e283850915763b2c5584ad18bde1742565c5070a122d947658b20955f141c2848ada955737dc368476397ae1d8c5d54a37821e0212363c6c7162d254e16b829c8d8f001c2a880df15a2141428489530d8e2c6c51b8b011cd229b42048afb161e00f48004a378d8e001c2a88b0512a61d9458d8a3706f240ba54fc5c70af51b1e4a986c694cb141428480a90805254e2c3858912a62c02363c0070aa2299458484650d8e2bea532c0df15a2001c34f868d0a0614145328afb08ce2c3c5368b01093a173c58285c7154214345854a6d8a0a14242038e6894cb1544363c03d160a1b1c1c74a378a0e14142e985d51612413c57a4a338a122fbc5e98bbf174e171c518c41914c928be2a58ffa933f0b44117436f9dba0dba4abc5670aca127a47dc1a1133d037e58b8957000e15442c4876501be2c2458280070d3e1a342e78a2e8feb012c3fa40df92ae037c0038381016a1a7c346850703be079c2828e7320462bd45188afb080a2c1458781c10b8e173c47d891e94631d9401a855106ea0e3c2c487470ea2381c380870f1d460a3c76a4a2f86f6141c28285c7205e27d422289f893ef1d443718ffe933f140c28284c71f5227da4abc0df12a7387457948fb8a0614144fe84c513f11a1620c868491eb159c0258247046122562a88e2c911b1544111471d92c2112610486af06e6394476440df81be001c580844911e22bec2a78037071e1d1c7058b05083240b458b44499602037c0038afd112a1c7457d8b170a12141c7658af120b22abc025824700561184584809906f21d942a5858708921edc7028b0488931af422487008e3b001c58080370a9e0e3c38e8655162e1d2c366854f0b0e16642e38b048e3b2c044468b1701be2c0400380370a9e0e3c3a38e0b01320f843a886e3070a02d434f868d0a0614142e78b05081e171c27b871d15192256346869b112a2bec479c4670c55225600380990a9e00dc1c787471c160f8c446c587162d037e06f85d08ecb141c28485670aca2bc47658afc8ec71414284841914c11cb628385090ace15945948ecb1741111e22383a50d791c760d0843301791c6e21980e3040e3cb4082463f8a0e14242b38565164a3b2c5c3449f8a0e14245978ecb1755114602b808a8783141c2848b391d962ee20b0cb311d962eb206fc0b503be079c5878b010382037c58b40e78aa2388206fc099000e152c2c380e71612) (ReplayFast.packedGroup 6 0x12741e083a1074a04c45eb43a594da2f0c1c8876282631414284841914f5013e02786c6816f11d47e9404f893e0f041d0804f074a0f2c09880b6871b0b0c14f4131953a153c01d838f0e921b0c3a6878b078204d424b84990af62f4c28480e58862276205bc3c107420e941e5804f016e127c2a7803b071e1d343c587510dde03941c680e501a2015c1e082ad0261039608b80e5075d04c609883d9092e2d5a1ecc46301ca2d6c00a81a90112043c56a43a5809e127c2a783d9074a2d621ecc04f01a202dc02b849f0a9e00ec1c787471c0e14142848a9d0bc62f9c08d838d054a0ad415c8b6f16f60b5c8158239053e0a7429c826700420c5c2018b430fba2f0a1d7c11b02322d5a1d2c11920ad058e09c8131054a045c08c80e516ae178c14f82b505ae2daa072c5070a0a178422f404f81a202dc1e083a10a0e14140ad804f0bc2117c00a805720a5013e24f854f00760e3c3a486c3009e04d42bd404f809e2f5c2e38bfc809f0f041d0850301ca013c248847517d20f2c3c68a5b09e6250a027c0e501a202dc02b849f07820e842818507009e0f2c535404f8a9e00ec1c787490d86058c3a38753026a0ea41d7804f08d6056c1bb85070a0a15ec2d484310d5614443d287a70ece1f3c20f88a1011629a401f860d074a2874279812d127d0e962f785030a0e077c0f3850507b21c0431e8605150e13dc74c832f037d0396260846a816f127c1e0854f00760e3c3a8870f0dde0e841e880b701ca130423585070a0a0e0c73983a5158a2d641568764874b14142f0850708be045c1c18e730a0605a40b38ab515660ab409b81ab0f1a2adc1638a1c81cb02dc072846317ea059c56340e5816e0f041d083d1093e153c01d838f0e921b0c3a886d70e8e1ddc3a985030a0e0e940b38ac108ea046c0728a6a874b1d4c01d854f07822b141268fc917ad0396101813509f2059c248857b15822a8c1d4844f0b5210c435585d70bb21c0c7c240b783be07b40bc83c107420f4424f854f00760e3c3a886d70dde1d1c068868d0a06141c34d85050a12237446f88db11c20e9437488ab016e045c08d811916ae178c319860d204902de1d2837709f204c407286bd03fa061c1ed8479154e2b145f3806d08f610cc05b8f5288f313e423c8475154a384c25048ab83be07b40bc850311c2142446d850511be141c01d838f0ea21b5c37785ef08c6178422f8ac7022e01b41c681310c0a10cc75d88e48dd3141c28284c1098a11ac09885e1022e117a24fc3c1074207b4281850703be14145c986c7093e2ae41e8817902ce237446f88e108ea2e3c302846311ca130c5ca449f8d8e141c282849f171e178422f801501a2015c1e083a104b222ac3748ad9021e0f2c04446e98072045c37448ab81a2015c1e083a102b6414a24fc6c717260f041d0850708ea046c2a8803904b2127c81d8b75115605a45b182c707962872455c11b00721ba68108b9a893f034402b8ad9093e1ba41e088a187420f2a3f4c0391c2e08923f0c2ad15651cb615a82248a7b00fc02b8a3681a3034459745298d3e1a342818509072223e44a140d18a520344592853d0d8d0346363803d0a9e0e3c3a486c301a22cc429483c1026a140c28385090af61cb452f8a6b08622caa396c68d0d3611d459684630c55034601e83c10a9e0e3c3a886ef0e8e1d4c29481350a06141c0ef81e70a0a13043968a6914d60ebc262800b008e013452b893f02622ac40e080d1019e056c043472d898200f41e0854f071e1d4437783850a52140c283850508ea2cb41c18e73163e11cc08c85e108be005400e872d20ae1e36248812d0c1a2882396c1190262056c0b3808b156114a61e083a10a520f2a296c001071d14a6346869b0a5223cc59845298a5a2ca429483c08a5b0f041bb83a1026a387458e878d15a6037c3968b370a9616241e5846708c22ce4596811b08ea174c296844e8e5b0f041d0878d15a61cb406f478d94da0f2a396c3c107420f2c598850303be079c5368ad3038206a42bc8b2a8da3059c45045798a1a0e444a7453d91e20f0428381df03ce2cc45688b390a7a119456981c1165a06a423a893e8a7b29b459485070a0a119c598852908ca2cb423a849d14d114a6281850916561064286839114f9127e01f804115b10966346869b0c560ab415a82b9054a0f042828509093e14a45928b7516c62d3402b82d720562a742f1829f053a08e429c8b8f00420c2c18b82670806414459e8b8902b602842c582590e321e3424b45298d1a1a6c31983c1055a0ae4152869503ce1194233853d0bc614a4591805705ae0a7411c8271065514a62338465078214a42bc9051165915e623a90511662140c2838b2b0af214341c88a6a8af3140c2838b311fc62caa29ec5030a0e077c0f38b5b16ae11d429e8b5114da070456a81a912aa14345aa453d8a0e1414284849d152210645aa4529860a178c14f801d0042119c02086050a52043c044839101ad14a60ef81e703820d6a24fc2ad056a0ae415280390a0a14245b78b2f16f62d6402b8a9d0bc60b5c815823917ce0a7c14e853904ce046c010830b062e100c5a18bc30b160284184825902b61c643768b1302610f06363849f07822b6c29e8529159514f61268551056a3fcc0058fb88a530f0456d8167049a077c0f6817905d61a34281869b0a0a22d445988ad0c56)))) (q (q (ReplayFast.packedGroup 6 0x136431f4b298d322ca424b4b6f876e018a5b6c0111fe12bf6349869915f9236e46d88e096d70aa46b14b659aa60abc6da4b638ada0f1a5aec45b097d2d562f1829e964700bc71e4b1f88ae122a44ec20903fa080c44e493796462c7a498c331067a0cfc49848d791ae07dc49b45ed8bc617b2529ca5314a210c45264b498aaa39ba42bc857101a0cf442740a3814a028c0f940d38086034a5a1c12506320a6a169c58f04c10a2e14582d2967f0e0c1be84688bdb17b42374b3d89b212da59cc4e91dc513be2778ee291b710c446d4837906e20d42a34b3784563eaa487c90f12160ccc4d446a18d421a4c34f86991d82388c10c821b155d243e19e8331121d2cd617282e302a6396a0b6c6a7025a13240b64b2f8f52143a557caaf05d12cb622a848a9657078470643d1890e11941e84aaf83c20cb23d9c45907ce12da3d3c4f3038d05b60fb850f0f521e9c3788e5d155e05b23c9c7930f652ca61d98b1c892f16f424b4b27923e0d044ff4b2586862442591c38306fe121a2f6c21b070617b42a347ff8ffa1ffc2a34845908621142a34b218bda11ba58fcdf109192c7622a84869627064c0e04afd897e07842474af38d4e3b42575c11b0fd12b960ab82e895c31a2c34c862a90f710dc218887a8ccf1f3c3334adb80b210aa56ac1d709752b4e26483410f292b46272851495970a544a246d383c20ba2360c6d30d812b1609e816c95831c9416a406b9f6e01aa55ec5651ff1170e0178ff686df0ecc2e1416f840204b419e836f02dd2aee09281f2876315ac1d84ab982ae0b9a55bd00f0e092ad60ec848c952304945484ab383f61f961a087e495631e4c39d492b886225b20e5c0351ffe24ac111416b825a05aa0b9c039044505be0b981cb02dd2abe0e681ae95570afc7f546f58d4e1bd202ec05d04792a9e1008f2a943b029450e4aa580aa123a551c19d06592a860308e5a93e701744f94a95833a064c1ac4a9186320a82543c463090d2996009801b011528d602b805505d128ce17c8960943b06cc06949f385b608f24bdc20912f5272e18d82628f2b3b24728879492f71abc7a1879492bf048c22f40c592da22a424889688183031400180c092af10cc4f9495592aa0cfc19889ca92ab271419c89d4929725844b8833512bd252605380d6927f2aac03748f9807e035a479c20d037d23c601d85d51ce123a602c83c28527175408c829291cb3dc41c748df8bb6407246ec035204122de01a90348d7f152c70242bd857a1afa3dcc0390f7122d62198f8e8deb0ce437a48b39f8a379224cc1fd093104c626281308ecb15443b248ad821e3e6a455c03504451cb601c872c9143153c767463586ca18d244fc037071d225e2a59004912b152c6ba488f805e2252442c2472051216619d8fb090ab139428b480f83f63c4a405c1fd1e790e2e2708f0086eb0dd41c547958d5e1e52404c0f11d0d1fb63f6880910aa0ccc4074809866a0d0440447ed90a6216419d880a8f1b086c10c876986a60d6c0c8832c8ec7153c3f147038086101c77246ef812e1df2375c4a908011ba63128f888da3137436844218a221da421046d188a61b4236bca6f110a10cc53046d1832612ea31ec1e103b207022ecc58d0805175e2b683c28b57083407681f28af316242d54529986e307473e8c5e8463159c11844a189420ab415f8d62894333d41578cbc80b73abc11e814900b5127e100816c8933131428744978b72151a23dc4d31ed911e63498712889f1abc3f6444781c610d42d48420883f029c13143c18d6218aa1d2c2110fd63ecc155c5051f01096610680cf030106c630686308263061c098416383fa06ba098c1fd0361037e3d887431c9d0346281850514de25042648a70809f0f041bb81df03ce1414284804f08ca04c40688ae517ce037c019846703822fd40d48163074a09645e183fd0122030c4a68949088e1b6212cc49d1299058e06f8bf5035214a45eb40d1809e11940b180d108ce2fa2068c3c1009e11d4363811b08ce1b1c027813102c60aac1c280d115ce107c02b804104b2113c0ad83910115113e0199021180d107e0f6850703be05e4563816707222372155c467112e141c2848a790d3e1a345ed84310b9e2a120b1c3c10262013c281850703be079c260816308ea0aac0e083a51506141c28284c515010e96283894a855711d4260850703be079c1d281c105550e9623a85030a0e14141c88a69098a29aa155c391127d058e2608131009e11942af80d10a06077c0f38ae101be06a40e083a5083e015c020816302b60aac04541638262013c2328ae101be06a4019838501a2058c375870b04b23b545f7441f83da077c0bc8ac102ce0e4444f43a5835207b40ef83a502f21b4456043a58a063f7c155c57917a504c602784650782140c2848a6d08ce04c41558fbf083e0e945df905f17a50e9623284671f7e107c3638a6d0a0e141423a8479074a113c5de447983da141c0ef817908f22af40b388e888f3141c282844f893a2a0220fcbe908ea0e841e98bdb074b043c44742ab94da1a7c34685070a12173c1558bdb17d22f1c60385c7083211d454a42ab874a0e4434f868d0b9e0e842838509146611d424e8a5f05562ef21d2c5070a0a0e9423a83d9872229a21d2c69f0d1a173c281850517de2f4c2e3850d154104c6027846717ea29b45e1846517ce) (q (ReplayFast.packedGroup 6 0x295c2298a5887c713fc27d878509262b8a06dc54901b6140427d83e30e0a1c343a987751f1e10ec5d980fd02022b3426bc041099f0f2473743e38a92036c2a48e21057e2c5206dc50109f6171c21c876f0eea1f143df859b0a4a15ea06cc5610a6215243a280d915d20e5c06d83e318020e4c58881a912750f8e27e84fb0726296c2688a5881b700d460681a101b630041f1870d1fde1b845e480c30122137420043e38f5e2c4206dc1a1006a140427e84fb0cba1ccc2678bc90f421b8c3878fdb1dae2d1c5c08ea9069a27ba06cc561181a15243a280d90816101c6008bc90cba0f7470587c31c1d03662b08043181a1d1427e84fb01b2068426b8c010cba036c267809101521e5c5e48e0b07c5135e27e84fb037a2c645c0865f1516135c54740db8a0213f427d865d099e1e643b78e33087503662b08043181a140427e84fb01b602440548bc90b0e0f943af876f01b210ea5ffc4ff09f6124a06cc0fd01b12fc605480d6979f140427d85c708721dcc3ce84ca95df2bbc28084fb0b8e10e25dbc4ff09f63ee41c74b9d857e1d9258cc4fd09f6138c76f8a8887bf140427e83de95df3d0c1c3444b8ba613f427f844a899713f427d84ca959f02a4014499389fa13fc2e989931d05132e32e84ca93273b64225499189fe13ec0b38495089a1ddc3c247458e8a2e7458c8f95159e30445ff876d0ee61d4c705899117e22bba4c8cf8f176e30541ee8bcf080e093428084ff130a26441d9899287bb140427e858707b93e566088bff0eda1d4c7ca87730f161d145ce804109fe13ec7c78bb707923ea40454f8f8a0213fc7f34bff9f1e30423a2cb1909fe13ec5ff87451f731d343c584929bfb1e2c24a472d84961cb21efc09907bd30266fe844c97e313f427d86c90f3a11345f88461181206a4266444d89fa13fc08d844c9f1f140427d8f8e9f6f186474b4a5594ba295452d86bb1cb13ec602683aa9f53056c24a8bfe9f2b140427f804700b20eac5db4f8f8872171c60a41899c0e027412b81890d790a462ed82909f1301dc0bf43e38b0e0f8a7c2c88114b610cc52a4f818bf6180c24b4f7186ce186c3514f6d816240da7abc0611ead084e10985169eb30d3c33d4f578aea0f0a73dce7b044d3d36310848c863b0c747ca4f4b8ab63f3a2f2c5e90bca1a8a220c4411e871dc43a545df8bbe177435147b38c921eca79fc64706593b6e0748eda8c2b185c30a85469dbb0bf476e4f1b860a3c6a273c4e70a293cf630c862a9e771864796c3b31ca63cae0f4842e8ebb40c43ae902c9dbb01a47d38edd1c9d3a1e2e08e8708593c4e76e8ba49e031a4472e4ec18d563b02772c6b10ce53b3e1d98f9c9d83081c21b851288bb16d435985ce80eb1864246407388ba12fa000c075000201ca0b7c2f902dd3aee35c85149d6b15c43514e9d9d2a070274cc21704f53a1e754827a9cf33cfc1744205840a0dc270ac039044a38540974e77935a273419f89e29ce70e0c2354e718112014c02c842e935326a480889b89cdf01640444e698c0a13d433d460f8c1e19ea72ec60507811dae1368f4b0ed61c7a4d2c04f000d04e61098fac826708440bd4005827200140994905934a131c482414d829a05ea72dc54f113d0af62a982bc965b18745964b1d8c3a2c7228cc2130a311d9601787649c7b155c4554ab98c4a2ae2550c5751541017e1bf805e85bf0da416f4e3b80ee3d5a552c059154938e62e085b5050138b612582411a5938966c682451a1d27de4fb838e9c47064c0e24e1787f602ca422c015003a022a3ffc5470ffe2114248883e9c27102477249e593ca27ac21889ec9c1b16341fd4b8f939e2e3c48a4e05848a327a6fdcd23048a370a6f2c017003e022a2ebc0590bad376669382451bb9368e0ba81f29a3b36e41228d1c9aeb346c1228db09adf05c46b1cedd06d534c602b856e9a5f078425d44b5815e12d40cf4c778aba3d62495c92b12dd319669282451ba530be617824d048634ba46ac8d50922293a072c9e101ca277a631c9cd089e277a621cc43133124ae49589669887265c2188990986739fc74e86ee986330c4698824318c930c612682451865238e4c3898d0862263a46dc8db11c52e5e5cb8a5c949329244e94c2f985e09146314c1f848631da49fc04b127d306660c8245183d22c64c98491116130b63fd882109222092615c60f18271a641e0406d805e01b471c8226981f19d4233867897f3303c5fc824b048230c25fccbf91885303e124824d04863452601c5510aae15746ec456f8ade396a5fec56f04f2396a5fcc24518512fd61228ff88bef17542fb4bed97da31441228c2a97db090c1268d2097bf25b475c896091b3290c17e88d8979730b412682431a512f0e0178e3b04492efe2ab8224914b162404b8f4d017d2276452889c9773368c6d68db91b7622dc64648d79ade35a244ec89d11ad2e3e19989c694932e3c48f4a45948e29145244bb58aa2072a5d8c4c510b92e963568372974315747e04b9788622952522c43114891f5e35587d69727082435785131ca23baa5c7c33313912e260ec81e90229229644e820103f622925c3c639030e131c251473190161cc479d4b5d832e2d721b7c56d06dd2e0e0f081e9016637b25bdc4db0ce524e6028823286730cdc19c893896ef0ae467a4b738412144a55acab50a390ec602883b08c7f) (ReplayFast.packedGroup 6 0x120c06c84fb03de157c7b183bb89b2296a1c1c3e507520f7c24184a907ce0eec1ec41ef87be0f941c1848309f213ec0f7845307b20ecc430438387060e041bf86be83df125c21184790bea151c1f9871303de0fd435143e587520f7c24180d909fa13ec23183e507b10ea61ef848309fa13ec1d483e507be036421385e107b1109e24183a909fa13ec53784fd090613ec1d4886f10da0f7c21384970ee1109e06c84fd09f6157c1e58a6e87cb0ecc53743a987be0ea422984b687530f7c24183e707ca078c2138f8707510f961f383df09060f9434983bb085d0f961f383df090613ec22984bb03c20f9421783b314b512f623283ca87bf0f7c24184fb09fe13f454c80d9097a0f9c25b8465081912f624184ff09f62a0a259c5f50a8e0fcc25e421f843e00e408c8e8e87bf120c27d84ff09fa0f7c54c44838a2a120c26887748907145428e81d903b63bc4268878688f706743288328884b186472943f58d22120c21243a983de07a427c86a307520eee1d9861c8753123c259842881b716f41dd842e81b3036c1d483f501b20ea406d868909a23e640ec851688b31a2c3448f2c884714ec29f83bb08f10fe6268851681b30ea406d850109fe03642688a5f1e1e29e206cc3f90752036c06c84ff08f6134459f85150a2e3dfc0eb81db07e6395421788650a8e0ed452b43f98752036c34583f589a214521d4c3f5075211ba1fac3a907f2036c06c84ff09f60e0c1fa845310d6116424b8429095211ca1fac38307f2108c06d80d909fe13ec1d983b510d617d422c84970a8e0fcc38981e3097a0f7e26c8a8287530fe421180db01b213fc27d837d07520f7c1d983b710d6116c22c83950052125c1fa80f50e250f7e1be84ff09f6114c435845b08b20e5423084970eae10bc1fa84ce87530fe421183df0e8a1e3c28084ff07923e745d78beb08961de43aa83a91c86158c78b8b328f370ecc7bd869908510fe61fc850109f613fc54980db07be114c3c7cbf715922fac4c88b108f13065c0144549860e05f21fcc50109f613fc549842301b603641fc845308dd0fe628084fb10d2219c27f8a93079201042298b1d1f461224348862103c237c42a383f9097d108e28084fb0846298a1f6c3ed1679108e06d842308a6152223cc497085210bc1f981e91e9a151a211c4ff09f6108c535445583c207a423c84be8847036c1ec84550d321a4c2118fbd0915115622a80db03d21c4c1f3861d89f6296a22ac3d907760dfc06d80d909f6122c348861d084a1c4c1f988610a8d10960f18425097d0f66244848703d21a6421740db89f613f41ec886d0a022a5c27f8a9910de115406c878901b62ca479584888f130f643b9c4fd09f629ba3b6c20d03010f6627f84fd0eda11543b984e507b211a23b9c4ff09fa2a023b6c50109fa1db43c48a7b0eda1e2422a848709fa1dca3c4c4550916076442a476d88aa1a2428e81d90912145427e84e50eda1dce1d98a588edb140427e8a7a88ab11543b986b90ed91dd627f84fd09ca2a023b6c4fd09fe2b4454044e78d6a139a22ac50108aa1dcc3ba83b309fa1db453d47759f5a140427e81d903b61234344869915a210bc53d476d89ca3c3a22ac77301b21e243ba84e50a2a145c344868b03b20e0c28084fd09fe29a4530885d08aa123438983bb0ed91e260ed85170f0f13943bac4fd14b11dce27e84fb14de13ec27e886d0a022a5c27f8a990706036406d8b290ee310bc0f48a891e9a394c34c861d08521db61f485468ecb10a4215869903d2123a3abc42908561a4c7bc44b7896e12e43498f7c8d7f2bf421445f58c9219342a3458b8b6a1c4a2b0c0f1085d152627f84fb14d510e63878e3c87cb1a64211848e87c709c455043df87c60f7c2e387450a0213ec1f28be508961de43b7843887cb1d141ef85c70a9a2ffc3c2878b0f0e1ddc3de87db089615ec29385f5057e2c1a1f1c3df0b8e140427d8a550e8a0f7c1f18b9107ca1d145e783de87cb11845f943e38a9a2bba1efc74507be15341f18b9887bf2fec1f2850109fa13ec5ff87850f12382c3b8879b087603f41ef8aed0086101c2058bcd180a02842668b4b0342023a1efc4fd09f60f7c5e68405180a13340d48b14899f03e401444938a0213fc27d8ebb152510fe3b8875687cb2fec1f280d909fe13ec24987850ea63e3c5d9843f159a0f247ef443f8e8a13fc27d84930f1e1c3c5ce8b1487cb2e643a2854d07c72c5401d8bb717f5028628084fd0142162c1f240db8a0213f427f84fb15320ecc54b40d98ac21d1406c83e30a92036c267843f0b8e1dcc12686bf0eca3a0415f8aff0e0606f457b46bf899e171c2a487070d86160a21fc5c70ee61afc3b680430a0213ec5e280a915861c343ba8e33087d2b0e3b282bf16191dce28084fb07ba10e43afc76f0ebd1afe2e3850109f6197421c876f0eea1f143df85990a4a093435f476d8b8e140427d840b080e10e43b687731c161e741ee84cb17890f8e06c87450ac2133c2e3850109f60f8c52ac4390ee61e2c5ff47998d6e173a1f1c0db099e171c56187990a0213ec21c83e30eda0f243a98f8f17511e6628084fb080e10e45e0876d1c160f72399c0590792022a267c0db17f62ffc3c2878f0ea61c3c7c78bb3162a010c15f8765159a043c26743e38a0213ec52a40db81b613f427f8393072e0f8c3bb844b15be))) (q (ReplayFast.packedGroup 6 0x9142bf484f886e21e230bc6170aed20ce0208088901b1aa479b836c8ecb2ec4430473f86b60c9219cc9c506720cec50b46c199163d6c6d746ad84360864328832c87031ab439f437f84023c4c24f40d58d5e03521bec6a70a1d04c6360807081bf08045d240d581be2dca012c2ed166d00664358019004a218c0128381106623ac05a82090d5e03541b987410dee216c27984d9101a215c098885e81ab1d94427402586fa0dfc1e5401989d213941c080250032401c06a48ed868215a241dc1e102f50e061c0883a91d7183475e48e78c721aa433148c785d6219630d82e290bb219442e438186fa0e0420748a5848634b240ec46f0ce211aa3b2c2f7103915ae2b58938840f081c08147458eca1d12440c2dd047921be2488ed090db093460f486b86fa39ca28cc6b50a3121a610581c2852b0a5417247e58fca265a433c20b1f3d21961a086be90bb1afc4988a0690ab3fac6b9484d9b220acc6da484b9e8610f23f2c90115a6266a177c2f905de25f2333c4c90fca0d04333873a86730ce44e247db99ee0abc65f47d190fe255c4fe459d8e961b342ce47bd856a31da3c7c15103a51e2630c8b1e8c671a64345863287ef03d41fb458b8bf6180c2a340f386d203cc05781f28a430f1c29c84028a27186c17444eb96ba13da25ec0f101d60ffa212c6b509d50fde1fb8712884300dc04b80bf0db21b8c703875104aa14841c7427da00e04e404241f581e2162a0e9c6190915073e25e82370106231c13e8a1506d2213442590070c36284c0e781f504fa285404188c7097a401c50981cf03a625d41258ddc839f080c355861b0922283c0ab848b0dd23ddc2128443074228445068e5d086216a450b8faf098618e43d284210f22073c25141d384fa28548038a13097a186c11b8083118e01941b4884d10961e244f981f504061aac2898ed10f4a074c09f8767141e109450686e90b523d3a3c4c27d142a401c5098369109a212c6c581f58862282c5068509085a07d43c483c0897b020c463897500ca09f450a8a011d6237ac18482f5027a15cc2df900714261aac25e8ed10862158450644bda00e284c04188c7092218c450784bd090d1e267c0860301b91e1e1c18f3c83eb142450b884d10960f5c1f383eb142218e426181f50f4a1e447258f071e4624940c18a03041a096406783651d563cc20fac3e714220fac50b84c301e21424353884d10961264287892503ea080c12c80cf118e3ecc71d81471f3e0d4a3bac14b00b918963128ae48ee70ecc2b047718fa215fa130c0b10b2a09823accdfd0eb11d9615782bb057e32ea3a2c745055a0ae46ad474599ca0aa466146eb8c363c6a362c6050ce51afe4918931067224b232ccfcb044d195e4d285de8c3b3d2415145f588e61bac23745e1832e116c25c45dd8ab638da2e9c20d038516b613890390e21167e1b0813d0df915e647588ed11cd15a63548187098e3d82252c5111c92129228bc2011edd0a4608f9017052102f67b980bc8a2b0cd44e344f984f60a02267c2191d31124e1b3814f15760b9630d82e489073d540df4479848a1ee222ac033034e030a1d3c5571c6238f21bcc5670af90c4e2c4859e83e3025c35e400f97b6001c0f88b9506262eb482c8ac7111e1c24366800f14da2f1c44a8c0686270c4c003800f03e22e545368bc7180e2f6c70090348627124c01c8b0e83e3157401e84931e5d058621a89f0801f2b9c01a849315ce003c5e38c071c7a1c243668e1d168a16242ab85030a12166c0e58bdb086a10dc4ce400f801e1544003400f95ce02640b08ac703e22e5401a8223161e003c6058479006a120a007c70d20b22eb41bb8b0f08aa003c02889a483e32b9c01a855d04461c343a78375180d058657383791816156c0f88bc702c200d4111870d0dc238745a28e7f17b5058670e8b45012e11e42ad8161006a2aa428384f90a12090c1268b311d962eb41bb84cf0a2a02fc6038bdb0db2162445285791d3e30cc0c487010cbe196432b8ed5051a16b42b4831283e30de4605855b15ce00d428385090132174c1218b311d962eb40f88517172907c61eb806515ce07c40ef8509099e17745ed811508320e9a2eec1f103be045420888808ba7058401a82230e1a1b54267806e86f30de40b0c5070a12012c026816086f32b9c1bc8bc71c3a2d1404b85d3172a11945f4837b0bb90de657383790132177628a8455161d145601a86c50dba14522e9c0350aba145e3f187510dc6145605f84cf82022f6a25bc10f050d115608d811908a9124e0038245134a302c23c8b0f09070afc7a544798baa174c22acb5b153a2fa2213c1970255108e2a8824d111e3d1481343f9956e088a1fac6c30af90fce7608e5117490f960708f5287bf186424343838c1217f42a340d98706036428084fd07be0f942728a7a87cb3aec1c143df87060f7c229838301b2134424943df87f2075c26884bb0d0e14521ddc19b0f110ea601f8ace8707036428084fb13e1036606c83df08b20e0c1d484fb07760f9c52d43bb870603641ef845909f60ea41dd8f7e87bf0ea406c83df09fe13ec1c18a8287bf13647c143d989ca084a1d4c0d9075213f427f84fb0d722a621d4c38301b21a2c27e84fb1e7629ba1c1c6b901b107be2728f6481b3036424183df03de17842ee83830eca0ecc3b98455091507be1f283a907be) (q (ReplayFast.packedGroup 6 0x7ec40784c711da19940c387410e721bdc39b8e61035e3c2476d80330eb9009600b822b02c60cbc011826710560bb4140827f106203a440281fb06d61cf439c87251cc2009476d883f107a20241d98834802f08ac10d801f042e005c41687d5105615141708ebf0ffa0bec31b86350ff202140348c288fab280441647b38d6e39623c6c16301d20d5a350c245199d18d6074835102c508ae011822b105a18d44f98545860a151231ac2170436008c115882d10ca008c1158303105914fe2aa87f685c3008c133821b042e14fc10c82e08a8b008c133827f0046099c2a280e90501151600c802304ce058c1408545043614dc10b830906a20d6c30d86a105d207b431a472f840235ba170c2e1166a0784348832c8e5b020c7ef471f8c1a11ca0a2c145081d0e2601b83888dd706c41a946d398e2091464346b5971239b2289c21b042e144a107c533041d19fe1a0886a8caf1a3c32b43f38c8a2dea104c20907e518fe3c68162852f065414b429586060a522eec0350bb9184e2a8872c832f05247c44073832e01ca2f6c4d90f650fde2dc83f681b3036458145b581b22e322d7c0d9157d15a606c8bdc8a8703645ec451981b22da2277c0d91681135606c8adc88bb03645f0436d81b22eea19ac0d917a10c4606c8be285c703645d1426f81b22f5207bc01904ce008c07b426b8c7e11ca107c53b0bd905b61a1816c83eb03e45b74185971205e20a2c41509c2100a074c0e9041e210a074c163065e03a40a28eeb10610516011821b042e1894416822b0a8a14dc2a1853f0e72398476d883d0b6a1dcc41b40e981d2058c1978023107e20b411581450c2620c477582f115821cf2074c8310a1603a40c28163065e3ae4260820d1092130c4208ea1107103a60b1832f00460874277845d1062210c41e85af01d207d4115882d030a3ae426088351072033c77641858032086c10b86250a8a14dc2a1853f0dd61ffa0b1c185043a058c067883882c706140e3816309ea0612102c0f10e2507e610d8217027a04fc40b862510410616402818502c607e4770863683f31fe410d821902c63b0c417826f106209ac0c2818709fa008c0fc80e102c60d8c18886cb03aa0b8c39c871f0e5e20b4102836b1c9a19fc16887e68623086c10b8335105a189441f813f06210cd609e83118a321ff2137c18502c609bc42042e3804603841b1821b042e1b2c39c88c706d509be35a84d484d709ac199883084d7086c10c81631d8624e4429426981b22d4a0faceeb1cc609ba0c2c185043608640b18ec312ad0616421880503fa086c10c81631d8620bc0c2826b042e08741348d030622201401188311dd61d0439c87371cc23b6c41e80f10c6e07d41eb82e310823b4c41c42e3898a1f52134c83110223bac134874084db0abc2ea8f4a84d7086c10c81631d86008c13382171062210c408827f050224e43578cff06da280c1158739186a20b4730862504da09ac404883c84b303645bc421d8046099c13f4163843a058c0118267100a09fc011826716720a0210ec1630ad2008c13385450a6e150c29f883110922044402882f10861aa419a82091dd61cf439c86f11cc218dc13f821d1db620f44048259076620da12cc26b04b220e2135c019003e14fc1e285450a6e150c10b808312f9087607e8219043a09146a1421d8032086c10b8023045620b4312884309f6151429b85430a7e09ac443861105d20b8c09d814b05d60c0c3fe87ff105605c410e87f486db086c10b837106da3bac10082eb104a214440041638ad206843f68849101a086c418882f10861aa4407863b030a13243a087390e761bdc39587cf02c61b4c42c480d909215a40d087ed0046099c10d8831105e1aa4407863b0e821ce439d86f70e561f3c42c863704fe3b8c2608ec70da7198c15885ef059620aa134c02306c6086c10b822b04d220b431286eb107e1ff427f8f8a8c6f008c13382808ad3212410d8219064a06444028569068220c22b4c0230c6e15a411588108c6f1b4c4164569842e086c681821919fe0c940c883270c6e067418588311022210440282f1098e07ec2b4880d0cca00d4157855b1cf63a8a369c21b042e086419383250d221b4a501c2170432090c67f485185e23afc4284a01860627ce10d821710c924c630286308047008c40848299c0a31d2011c829004616de2db8798924b3cfc1a84023804620e233cc3910795008e14380230cf2211c4148931124a248c4f8883d106220144248843086213247744931865e24c42708e2293e3033c10684e11625267668b82451b3119e601184df105203bc2678c2b033a1a4c34586791e4a0d42011c8290046033c498810f01de133c34c821717f22fb472e835b058e2b82011c8290046150c491840301de133c208840f08ce2b824bec7ff1a3924964148839124a03bc267868b1df125d610082fd070124c6197893112af20c449cc805066620ba496c21b042e08640f081e31cf1075e10d821903ae076c496832c924b20a441c8925050d24c610d8219064a0c9c0f1892d8d26133a492c217043216dc35d827b03b63bda436c86d1831248e07d85c1099d23ae27886051e1d239e279841090f306741ab486b898e239a356c4e508d906760ce86ac90c716ec13d48618c0a13d47ac4297852e0cb242fc2710501216e53a8943098e29ba42bc5670aa2) (ReplayFast.packedGroup 6 0x1e062a788e4814705dc0ba80a28d0705dc0ba81f289470b5c7fa447f8dee07ca23ec111021207ca0e6c7a90f4a1e043c8847d08fe1a0c0e684a280a7014c56d48399d4e3ffa418c20d032207023f0c60d16111f6e1dd84ba8f8304840ac47bf8ab600e4825479385c212223b2c0c900511a5e7ff81f10db102de76a8697016d1d6e15f8cda8e9f164420146c79116299c21988308d8b1f6c15f82ad1ac90fbe1f784b88d47288c50d843114411a7e26484c312811a6e0cc8695832a00a2346cd7302d2339a32cc14f025518761b3814b03e5182e106846a8c03084407781f28bcb183416645df8ac239c21f6c45307d9174622984d91f6916ae18b8e2a849f03dc13d407184e20982016c04d049e059401680708b0b044c0f9456d863e07ca0b5c1fb05f205aa110c5570441001e003856c8a43001c30540f3800e03ca284c00710cd141e003861c8927001c24940a3800e028a282c0070bbd140e0038f7080b7001c02d4479800e16aa02fc00700bd11ae0038f9e8247001c09142df800e0b7a222c0071d550f860038eae877f001c45940dd800e03721d7c0070d4507ce00381f28513001c2f2895e83db14941f041358b8e3212027c2c706b5001e027800681cf3f74073400f9daa00d47ee40078ba207b457d8007026a2694007847683cf26ac3ca89b483bf1c1c3619002809f3fac007c5d1009e07b40078ad9000e26941228551026a15fc3e0870f1c7a2e6a027c9a5000e15443638039071e1d243618856801f077c027800f037a19c4152835a83bf079c0ef89a5000e09140f68ba116e907b60278467001d079e15c86c683bf077c5c282b91635077e15d82bf15f1013e0278b00826f04dc17d82f711a504de45782f9130103460678f20809f001c06882290d1a1a6c027862a81a3001c09b846b0d8e148436284c10a06141c0ef81e70a0a14241d782c303da034450f8a6f14d204b424889410382033c36b8bd681a3119436284c10d3e1a3428181df03ce142430280d10382101c06785cf11062f4c24e8bbc83db04dc290846b009e09140f681df077e0a2482c8179115d0efe282898a851304dc29086c708d60ebc14484650072013c12283bf174e1e4c81a8bd2877f0dec09b85210d8e11ac1d785e30d8a0e5c10d869f0d3615dc13f8585007215440278245026a0efc22287010e0a088a1dfc50713110ebe2328039009e140c2838505075e180423c8b5916ae0efc4218b4f14d229ac72184c520b61d6a1dfc1ed03be141482c83bf02f23b9c5a8460188ca1b141cb8399009e04d430090590cb2059c3f084768cb304d441f84768c030ebc01c8551009e091409a869f0d3615dc34a883f17ce2d6432c8e450fd20dec2ed801f0e0a068438080d10b0a180234ac13510ae11dc3db82ad0ea62d5c23a8b4e8cb30ebc0f681e7025600e42a882450a06141441f8be7175639143f4837b00a21c143b286bd012200a2235c6c7026e013c42b87bf0e9e3f5409a84c108ee11ac15688388bef130c48145218d8a0e44260840d0d8a0e4426085070a0a142420a83d5079602a402c852088eb11d4721443988721d6a068c5030a0a216c06884c50986251a253c9b3136a130c4dc426d8ab60abc2fb4137826e09b4260847284db2c5c3468695098219cc58d865d16161b1428188310a1a2c1209bc1370aae156c60b41378d1a1a54260867304da129c54e883d153a2d8408c80390d8a3fac1138b9f0e1a0e44376813711f6278a136c4c104da110c236426d857e09b432e85f9057e00e432c426d80722fbc3c98a9d0baa09b23c9c5070a0a2d7c8278bee894f1304236447780722fd220ec475083211dc20e8793094d210e5ab8475169d1806300827e908321045478a89098e253a420c84112a2130c4a64841898a1324545483f855a2d62362c4c10d2a1a3436285030a0a27ac4f484c313dd20f641e8b1b055e2bd241ec2bf055a2d8241dc6d50b1520e654e8b4c906f13c43028e8c906b181c3588e2e8c17004c00d80ad010a05dc6d14549810615222ffc60b0bfe09fa047c1b9011d20c61c88a748c5f1864317482f841620ec77e478d898e1e3228ec1db0a39207e00b881e905b18941e3482b802e2042412c0171049205600b8814904312ac0bc48178c0a1ac41f9480d841a033c27988098dee0702400c0f900511ffe78086768ffb13c433d47f9819623ca0dfc20b03c206fc3fac0c7019612aa3f6c4dd032621a23eac4531f32136c595478d830e3b345588ab28b072a842168f56894b061c0fe84a48b031a64345862c83b3134428d81d91f31147e2c1851f0b01162e01690128adb15b475a40198032162a3c3c0190f0d0e0e00c8382875300641d444b3803212ca1ddc0190775120e00c84828ebb006473346f780323d5230ac0190c2918de00c8b82892f006424b43a580320e9231ac0191f65063600c818c831f00640c745e980323cc22a3c0191d49037600c80dc8a8b00646f744ab803237b2170c0191be100a600c802884ff00642a3426d9e9609b415f8af4845704fc357886e835f17a4255845e804b00e413640178046099c13f8017004a0bc441840e987ce0812012c22b004a03f40d7801702c60cbc0118267050220c4074878d100a30ac0fd836b0e7a1ce43928e611f563b6c41f883d0ee620d20d7c163065e008c1a4834b033a201442488411062))))) (q (q (q (ReplayFast.packedGroup 6 0x8aa4a8d03d050e0c0c6f58733207a042c089828115c2133c02c807f04f626244a88ace95b3238416548cd804223340f9482d8dee09ec0588ac1085a20b2567c1f3131211bc24288489587295414083530c16096c0ab8ac304f52b3612d8544958f17045b14ac39c722d8a440c88108e52b0616c88e112a207ca55fcdd917bd0bee23982fb08dd2aee239846f141a13dc467c45310911bde30d88ce8373086c37b41b3837206cc0f9461f8d32187a53fc02911c304844704485890a0f2a519c193038113762c78382838313740e04a2d999e0ab46a84617846e185a478c5511e8e088a466c2e9033223f236fc9ab11720bf44ad45f588de11cc2fa84a90dbd18b65aa85e3095b049409088f105390bee256845e85ef0bec17b88ba85db0bec17b82ed11991646358862c8b1b16342c848938b1a16f44374435912610d20b7c07507721e1a0b6c16f0892282452588d302da24ca515c5891071224e7328893086629fa513ca27145a10c45154581870616024bbca331151232642b8551206504de4bb813711922822549d0491fca16f41024a8d918e0c2253ec6690c5529ee28183e0932f232c4ed48b18c0603722c9c8b1132d163e2c9858f10d51ae657086b90c6218ac281830894b73f6443549cb8d321a2c4e54a29952627324e3cdaf193a069c67748d985fa25ba448cb2104d50c8646c898484c7164c18e832104c510d64488a7d086a2a324d8c6931856193a465c39113cd18ae34886870c55213e4f6884f13d5229e5cb8a5a910f103c443841490d3229c4a1485d892e10ba210cd9d191610846a047898f120ae41548cc08f13355c1568ce08457282c5148a2b0456232a37ac9b51362124445c464993de27ac4d789150dea271a09ac54b0269129626284a48907058c2414601818e21a21f7c557062506fe0b181be841f150410743ed8c9a0fb21c6c5e30719066e0cd83ee86d30da4300415182a21e22039c64900e5199e0fe86668417082c74e44778ace11da362c2b90576334a009c0131ce91afe3628a7a8a432adc2a0826a815702ac290433990ba0ce435f44b18962103a55bc40f08062ace26c84148e631cc44cb48c985fa23224bbc13712ed291e27b84ad08dd0c5654483151481238609281f28e631cc44cd416f94ea2384523894302de2882190c32105952a3e170848a835f06bc2394341924e28241a08a2493530cfc4b8490b9372242c4d5495592aa26a24eaca8f164a275253dca7b13692aa648989e313be2b4c4e643fd815e0ff2551c65f18c12a7606380cb0051182e1ad860b06a5242e1a0890a8bcb0c1c2f247f590561fd254cc61913b511fe106810b00f201fc23f48a5849a229254bc20d019e0452549c9e30682244a547c33f067a2482545ca8b049609246284a8b9ada093461e4a119422092c1208d209507065431a49db917a277c24889da9503103c4eb4a7b935626e4569890a82df1aa40b74a798f820b2a492c92506b529c61228d1694df1adc31985ce94db103c4b24a698aae38c41134a619b2a093462040e7806a039a4afc6f712bd079e4da89b3121613140f347f59cda1fd45c44a5793c6273448988ed13b9279e45f89e7092227aa52ac82b143528ee45f89e7027e287a511c0af0051287e45f872f139d286e35b8a178b9e24062d98900942b27ac75c89ce90a700fc57888530051216e42d869f128e13145384a13842a0452508cd07048a35b2507cc4f049a36f21c4c1e10166151205ec037017a0e22467c3670a8a00a40f9812505d111e650788ce81d7033c1068e5f17123c2c08a847901d527a60678f0b0381233e46789e91475283e09e872e91ab23545284a01815e28040144a0d88e611bc0db84ad09ed21262228848940f131452d473380821cca501cd09048a35da500c6f7032a0d5a4f9c0b30dee06641ab49e9827e1cba3f2c7e5130523c61b281f28ceb367c6e28d5711e2338200cc163003219d24e5c62b058e18ca4d2c6051dc91ace35985cf0d26303a035c02f00d52626091846e930314e41e3497f8e9225f6361857a8883110444f4781807a159c122878092bf1a6c1ab44b1880612c420a484b90963a0a21fc685083210fa4abc04b04862d223afc4ab02f506161088184887b1064816875f087925460568028929f02b431a494194b63ba452141af835e11ba11ac2350051240e05689ca91ef0c5c14e8541083d234647b8f2911a1193e1ad890306ad192e196864b0c9d03ae07585e89273192c196461f8d22187a429c4ab10a5240e160832c8ebb031c3ae461f8b2e187a328c651154524062d8886e82b3006c0ac43eb87d61c4a0e0c20d03812206335888091f7154470a48e586ae30ac1a8441386363aa41ab81b7082521a613380230366032c43448c78d62140a398c9010e6225fa1f0c3e1047922ce16e83ae911712140f9464f8c9e09fa443c4a91535220633783ae8c470c6c0d983568c3f188c30f827e8b7f099c011836904b60c6c25581f28b77099c01185bf0b7621be1c18ae08b2316441d7486b8c4e18a41d7415980420562434c36909561802433c5731101219630388598d6219d2429c19503e5174e11e86f70a8a07ca0edc6f70ba5070e0f181db038515f6293857c887f10fc21e4851856a3f5a424c15903e5210e6b882bf19891d6e3ad8db4907f185406e45098956142241ec50504fd) (q (ReplayFast.packedGroup 6 0x104014805500ea0234089810b021e01944ed8aa90f4e11ac155416f80e60c240468a5505023e7430690070226042c087884514ca37940b7861900ea121c49b81e10ff2079c55b88870a2505be0b78848862b105420784af0e9d0bee184827b1cd60b6c305874513590ba671c85d685b3191c4634145860601cc0468a550502044c085810f1f420b646f58e8714ca23a47d2814485b301cc0468a550502043c7ce81451d522a020a2c08d0216043c5328513028a275a14bc6b10c82141c1df83af04f6186418f884884c70ab46af422b867e0cf44a3416d80ca05b20f3c46f0e3e13dc52388ce82db216c0b6416f8596083c17d407394aa01ca06ec24518e501ce140807302de0f2c2af86290c4e099c01180dd0b1e09d442f857710790376143810b01ba16ec13d40dd80e6189c314816f0796157c14382670046401c03c810b05d601941148bfd0cae079c18486e905b60b5c11b80dd04fe182c704867911960aaa0fccd53055a336a0f3c60d00e503ce15d8b7680e701cc10e8a1b01e503de07b886282b311dc68d40f3850e01ce0b782eb14aa042c089807900fe03cc197807302b20c2480381e705d2098c1408f9d03f207cc16d82d904f6218c11586931c1a0d4c1a884e31dc908ae328822b07f61a4c2b0426394aa042c089807900fe03cc039815906120bac197900703ce0ba430d826307820a5a174c0b110be1bda131ca2704c50a5e0878f2106a9098e315822b865a0a5c511415981e601cc03f80790226042c0878a5502de0c0c14082671f3a008c0ac861907be01d449b81e10162144c128822b101212a479083fa84a3186461586b11e020eba115c62b0c9d056652a828104ce008c7ce830300fe01e4089810b021e098c128834908fe20242708ea902b208aa131c267004616840fc851303e605641ff425194aa0a04181807f00f2044c0858251069630ac3588ea904f629f41df425184ce008c7ce830314020d5c0f9884902b2048c4608fb5153608ae289840283f30eec1fe407381e60cbc03f810b021e295417580730612401c0f3828103f2186c1e041f98c160d4c566838883cf019410b821b002e20643fd862503f230b4397407382de01fc03c8113021e2954039828104ce008c23f880903ce0f7c230848483cf01fc03980f300f2043c0898a550502401c19782670046202479084c113ce2852039c0f300fe29540b781e704320a040398619126e096c1e0835680e7079c52a80f310be09448038303021605bc215807f00f2044c08782eb1e3e0ba40f9884902b2048c13184bf024611b444e832f098201cc1a5822a85d3217c1288219113a0cbc175831b12060eec4af86431dca1304115c06504562afc46a836b089e0c5439c422b94a615e41b5822b0e721cac1748a411e522a22174c49111322a12115c36b08921ce423c872b11a1079e085816f00fe043c0f381e1016608ac1708679103d08ae0f381e1060603cc08580790226043c42481231e3e11b48038a5500e619bc615866b050229ec13d4073804e13dc27580730d0e19344c483930f4609fa0f3c113021607cc18180f300fe01e40f382171d62257c35887a283cf29540858ae109f103ce03f80790226042c0b180f303ce0c2430d8ac105d207cc2a280b103ce0c2403f81630226042c03c80f30c362b0411582e983c20ba41388e411e2d08ae03c80f30216044c03f816303ce0c24560874502de10ac803810f14aa0bac03281f302ae3c7c11542ab93de273c28a8a3a83cf044c08580f300fe01e40b78a5502c62b6401480ad03e60c0c53c83df0502096c7f082ca81e701fc03c8113021e120c25383090c360f0425390070216044c1848a55021e0a040b1807f00f205bc17586e903ce00a431f82ab05d603cc16c86168557058c1c487eb09ee11b4827861683cf401c0b1807f00f200844708123029e1bdc3a286590556073c0ca890f0dea079a31fc3090dd20bac1c888910c2f1d1437a86be894f05bc087810b022601e403f867914aa0a04181851302c62b640148f9d094e186403a8fa303c2385a289c5391d62218a253c16f0216044c03c807f200e19e4181816315b200a417580651092066445f89c1171e279c50f423b848a36f206ec61701b905be0b784a70c5208ec78a8286847708743148a17050905be25386290c4e1ccc02c8a55021e042c089807f200e18fc18486750766055c70c851303e6048c23f8029119a02bc0cc816f047629ec207864313ca192233ac63f061201fc089810b021e129c02c86750d72199456384cf10d611fc2a28a7d05b62b0a329c65310d51ae603f84828ceb18fc184807f0226042c25380590cca2b1c26786b904f61bdc12d83510ce91ae656384cf0c52189c2ba8ecb085a16341c14675894e01643328ac710d6042c267863f02260c24803807f021e295439982eb00ca20b413d86f7076a0944058825b081e08ac78089d513ca35d4398466594aa0a0231fc60d094f40f4143862b15c2254418488c700b2043c085811300fe18fc253847f05b615145618482894f18ac57089510612231c31f903d050201fc089810b021e1ae4399805905d601941ad889d159e0b6c16b885f03e60c9c3a283bb094e073c4db89b3136a26e4487844f0cca171c33a4acf85d620b413d86f707720ed456080b10e8a103c1154a2785b20c640f9422b944e) (ReplayFast.packedGroup 6 0x157c1088f1d00b6384408a405b842217f43068305094e119c10984650c52181425c815b0732016c3f081631042066c4ea885b084d016e108815b102a20840cd835b10b6109c02d8450884f283c6aa8cdf0f7236f20f2c46503ca08443f584270c69082e10580cf1f7d152608584028973119c10984b9072227aa25cc211010605e40a481471d2a119c25c8efd10562a7225cc60501063a5478e839508ce119410885a71f6a12e42a4835502c6208405481148b4f18142858083072a0e4417584670bde21042a4862900b625e44ca89831112266a02dcf1d04223a5430e8179028e0e340a481dd002e30bc410877500b608e4745825b0e7d169634982fa8b4325c4264896c8ae315c41e344578042115c547459599460afc63642ed98460934670423b8476347a124c2ed0492092c62e4581876a21722bcccdf0aef0ab46aa43a996da0ea21dcc621077115ce52a88468adf006c4f9456d86ca214a29ac2170ba51076280841c8a471b1c7c244df89be20d200cc6b1003113a62d285a70e010ede1db84e882c31f4443d816110f90b860f081e905c1148660e824d193d147e63b8d9c8a2b09d41d741d3853e074c14e42a98552271a104c911123a247c10488708a0b14141e74487890e1b1442142d385a60adc42642d385a62132243c2b505660adc672429b91c20a6a1b7c36f090d0ee61dc84868a0f25546d7442b8e2610ac2de83c48a0b37ac5e5449780ae20ca200c0210256116c20040f9885a2a8407c40f581ea125c38944f9807200d463642a985521b02275c017103513a607a842e87d700a407a83ea8753087480683a888530a6c2f5832a855306ac0d68c6c83f307e415c82a9197908fe16b823e81f310ac21480f90add138e367888489c30d944aa424398ce090c69944bf94ee29d42188a6681eb03d440044b5941624d419b8a3c85770aec5b242e181660b821fcc56707f112ce0d38ca6895f3fac6ce44ad849a312a253c29f028e05e2093c12709690f961b183e4891336941228d18890b282451089270cce289223fc46f03921d1215dc2bb16d511e6256829e88ef3e746f580fa81e703cc3ad446b8b9e16c42d9858088a3256c4d4896087fb25b406a896086830ff44b64145828a0d02219c58920890e260f4838887fb10cc4b342158f8215b20f3c4c90bed07060e081e712e504de10a8451026d08561fe83d5050e199409b82151e82104c7b280b509a213a452b43fd87fa04da228c63108ce3aea211c665082703bc509440391c20a7a1fec66507bf1aec78a43d18b7e0d421ddc875130e10cc4c6413782fa06c409b43939fd635da19fc557044e1624718432d9f3a1992193c0cd0ec90c8e2e3851e81f7170407d827a863f09c43324315885a199207bc25d01ed0bee332828701de09ea17bc54f0aaa3662151c8e105450bbe2fc85230be50bb66c6824d187d0b4e15d8d6884d713c4239422b8b8e365a09bc22b0c6218cc74d813702de14d46ca8c410aa2223c21187071afe1b0c28f857f10ae17142b18d131bd6231c1358960826f08ac4ad8137045618c430285ef12e220444b6816f018a18641e88961077222241c1896b07da2592155c0a704eb09d4169426b8bde25b44ad881112e20cfc4448d6b0f2a25ec4b585fd098224ac54a84b2845709ac09b8bf91ed218c409b822b05563862115cf3513cd070611581c111710ba654b835a855711941ea429781de1992135c16f14c101767868e191bd6121c244857300b904de31885ef026e258c4ef89ad1d3629844ed860513c6273473b8889151609ac4ee428184ce1992135c6d106b508ae17681e785de22a20e9c1250655070617a89a6833f2384150416f8dbe0bdc4bb416d892e10a20a9c3270652096c34a41458456292c1a1893280ab1a3c02a40758c52141432940739d5210b202ac0550c36397402a830300e602348038a550502044c085810f14ca379403a832f06b6182c0f0815305b615142f48df3038213040a2842d0b823db413d4145914e250203ac0550606186c039808d14aa0a04089810b1bca01d4174814502ae074c0f9816d05f609ec31485750b0616343c3416d90be189418f8e2a828b01cc03a805901160ba4399808d14aa0a0402a83030c36401c085884514ca0bac7f28f0d152614ec13d8ea9028a18a452d8e4706461fe44ed816c828b09ac2fa407580e6023452a828100aa0c0c30d81130216043c4228a651bca01d402085bb005211442228a3504f60c7c82040758dd23e744eb8315081e2acc29085d910d50156039808d0226042c4228a650612183402a86b110c230ac03a834b07e6067c222884901161864020888080eb01cc422808d0216044c52a828100aa0c24615829720310156184860d00e602348038a550502044c085810f108a015403a87331bd60ba4237827b02de104c5064075861201543068073011a401c52a82810226042c087884514ca37947ce82ab0c3201d4243893703c201040a281e7062a221c32742ab80e6023452a82811f3a0154089810b021e211442482ab008216ec228827b12060c6c298859506ae239c7ef42ab80e60234085805502262114184860d200e043c53281450a422aea02ac3090c1a01cc0468a550502044c085884500aa1ccc6f582e904f60b2c2378fe1063e05be445884880ab01cc0469007108a29946f282eb02de))) (q (ReplayFast.packedGroup 6 0x80c35585a3100e10dc76087d70f4a1eac3d88e610ece1b943e985cd0a9605fc0a089090b82245c38d88b5088e3d7c0338099204e3ccc06141418a9610dc10184fb06c603843f38e89040e041402585670b1200ac04b857f0f6e37dc35e81891f2e050437e417f8f561b940348e571c7e24242e0891682fb1a2c34c8ab482f7247448a817b07ce246c1f4880502fa295448f86ab086e21c400c85610ee6226c1d083b51232080c248850f039a110c1c1846e82fb0e4448a417b923a0814438843714aa247a0bccf3b123105d6032813682a70c7428a414d803201520a5c87902c50526268845303b2146c3488ad4828f0ac41494145872a0112099ca6b14720a2c51f412b8a620ffa07bc22d14bd03b609680c0814b2c9c4e9408381da03c44c084bc80fb243c107901480ef159c1194007800e0f12039c07308ed01d613c88b28033029408780a5010613ac00c8075146620bc27984f5042205ec052810b00ee01f4241814d01062954255814b028e19940a2814903620d4c2df80f7052d01d6052817500320844085868f03e6199403a818c814b1fd400c405b895a36c200cc05b021e0062010c9d51215006600c83d5042205e402d802102c602944eb40ad8c0a1ff2052c0c9019a12aa010c05b021e04dc02d810900b6043c02d80ad014e0294010801904223eec347812b058e11cc0d7819508dd04ae02d80ad014a006410880a703322492056c30704223a5400c8fbb0d1e06641ad89250fc21ac440e82750255016e02d80ad03d2042c0bf40ad80b6084475b805b0422053405685e500b608440cb813300fa02b40b1875f02a6020c3328145003205ec09c802116aa275c0f0826714aa03f47ae840f15662a6c192833901ca10820a9c05b0422053402d80ad059a04cc041805b032e1994108807d015a058c347875f028a00644c48a5502f611fc23781af03c207240ee90070d4612ba095c3f3051102b6099807d015a016c00c8211021606c40954145885602c423b412b8c3a0d6c09581c9103904ce02d8136815b016c0f0813280eb099c011405ba00e0c1434780ad030a016c0a9816302ea0844085866503e60e942dd842700ea163c28940ad830a016c0b1817503d62b8400c846f02fa084452a810b015a26240f98e1b028a18d20a9c16302ea006472e86050d321a7430c81e508dd016e0c2807d02ea08440a9830106ce042c33281f3125a016a0a9c18502ea00640ce820b058e11cc237823509ee0d5c1b28152846b00641638473185619bc33583bf0d1e05d400c821114aa042c33282fb131207cc267894e841706741978185010605d400c821114aa0d441ad8365103a397435887e115c2054c30c828901e2229c11a419d830a01f403b817505d6006412782c708e611bc13584d90886082c0ce424f83720d6a11ac9411276281c52c420f938a0cdc48841bf9e0221620dcc8371cb9066e1c18468833305e40a5820f094d065632789b10cde136c144406380c6257a02dc351063606540cc8319046a39e200cc01900b618c20c7d04911d2188474b412b8cca0f444924019837e043c0df807d00ee05d400c812b0372066a095c1bf00fa084400c8077010605d41278fdf0a6e063440484610256063c34781f2849f20ac40641bf8032093c1088179037e180433241b38d1e06ca14bc3fb0c6d093e35a8018829312ac3ba885f0a720fec2b741158a9a17c2083c297022900660838163042200640bc81471e3a3a5430e805b0292010c41080c9014e0c1c1278745135d093e21484a683bb1d141949014829300640c24107860e084400c817902923c7474a861d03ba016c52a835b06a21ac432383e10cca099c0118ae107820bec2df825d073a185200cc307049e020c083805b06d213c47ef852f0a6218ac00c436980b607ac083824f02c605d4175830515c20da408583a5200e13da1b4c16314aa020c260805b042210142728205021607cc213829b0e8a1a8c631424f860e0c14083807d00ee016c1088a5503d62b84315835b0cde0f841a8810b0cca16fc17d420b802e200c40c88230f1a209a0f2c17d015b01f403b82110216199409181f30c6a117c056853b047a093a083c307020d06764af819b86d219920a9c19d02f9051605682fa820f016c236830502ea041c0b1821303d618ac33b817d0106216c0e4807d00ee054c4aa814482a7058c0a9866482fb084422d87eb0c6905166e08cdf004a3552083c05b0c563b941ad405b8abe119c02d817d0e5a041c067882e823f168447f410794aa157c02d817d01061cb40f7821102f6052c0a381e903c201f40cb846708ca183430285fd1d3618cc5aa84bb06b60ca44aa816307d6216c6d781450d45016e23384b900b6082c02d860509720bac233855f0bde08447ef807700fa033c0f789f10f4e20241638825002e205441388231112206202dc6050972119c108860d0bfa0c14109805b02ea041c3f0816303ca047a0a2cb7d19be100c2bb411f90b612140a28578820f016c03b81750abe12e47ef8467042611947db83050bfa1834302821114aa20540cd81e510b6047c0838407019210ac2b686a30a0d079623384651f6a3e4c0f2411f902a05d417585ef0422047c242d0090a91047e108815b0216047c270895503e6109e0cc8a82823f323c6db8cdf1aaa047c46e8484833718341ad405b8972) (q (ReplayFast.packedGroup 6 0x3f405980330006024404c80950126077417b838f0ea21b8c06081df00fe01e4087816f015e08640d0813b059205fc34d8ead0042235a0bfcea9081e07646b3413b82de07a417b81cf015e01fc10c807900523e4400c810f0a32044c085806503f6195409d8ea91b1205fc6c3413b865e1a6c4a281f303d6081c09d81d50e820dac45d89ab025a1be20fdc32f00fe01e4085811302de08640f481a10a320d5c34d820903e60d74777873903f604ec365420982de073c1ad82a510aa0e4c0e68960840f07dc0fd88ba83d70d841ae89ba83bf00cc00182f7071e1d443a486c30e1e088c7f5899d201614940ef41e984ca2d9a0efc57b145907760e7816f1aee0794684403381fa077c6bc8d771a1207a42a58567006602fc4be86da816703f405981df1ae635e469b8d77026a1f2c37080bf006700cc66340b38006025c69c8d3d19fa34dc69f854f0ace0e3c2e3897e815f073c0b78019021e044c085807900fe03f410d80af0e6602cc10581dd012200a44708ad7012e2cea0eec1dd03d2077c6438c830b8e32220f4cd731af2171c6bb41df85ee3dd20eecc0303ba321c638878118f907767ba8a0303d102ce057816f039e01e403f8209062a086c00c810b02261a3c470802901221ccc087840f03d60f1c0f0853b0166081c0cf82a501fa077c0ee420980fe086c03c80190216044c0b7868f11c200a40578733021e103c0e78ab9076607ac17080910d1e043c089810b12ca081c14d82a503be2672103c25b0cc907ae10d81f30d3607ac55c857105cd07ae1518fe10a76179c24583c6815f02bc0e7816f021e044c085807900fe03f40f58207190507ae08581130416043c07e82091b1a34546c08d991b0e1a140f584388413042c089820b0412360c6c78d171b121a143a987b710ad08260858113041603f41048d850132083e71280351fba38f2104c10b0226082c08780fd03d60822105c21b04ca02c453f42098a9600d471e88b71fde35ea103c21b190e31fc56b8c8918e2171c470843f005202c464041eb84361a3c36988e100520244058899d006a02fc36c86e30ea61f340f58d151b021a146c341eb848a225468641e99aee2ed469b41e5806a091446440af839e05bc08780fd015e38946418d8d176a34e20e6c5c714e102be00c807f00f2042c089810f039e07940f482a504361a3c4708029015e073423c8b1d109107360e78ab90cf229544f6816f00320f2c0e69007132d07361158d94815f086c5a180af152214cc0e641e9854a086c52a868f11c216940f5869b03d107ae152832b03d323f424341e582de043c10d81cf0226042c03c807f01fa1a3c47080290122077433c81df81fa259400786d283bb36640738c88832f1b4c0cb8c6883a708f429d82a2839f19940e981cf00fe01e40898bfd1f8a042c13881b11d3607720e9c1cf00fe01e40898bfd1f8a085c085853b0a8214cc78b823d107e09c44af82df0c961baa0e7c1b114aa01e4089810f02de01fc13e81d30cca217c4988267039e18c42f78483004231ec69a89b51372019c73e866683a701e40898bfd021601fc52a866504e2074a0eec21714f61ac40ee41d3854a085c31889310bfa3a6c0e981dd92be1da416f847883a73a6c31885fd04fa3f1410b81d3047a0e0c249802907ee0a942cb901f07e2067c0ee41d39d3618c42fe8609054a085c11b85750b02074c33c81dd93ca379a0b7c2eb036200640b741d9896a0764497833112510766199833d140907361c4861f05cd067607e85670aa206720d7c1a700cd021e02c83c9010d06763b8806e8337105c1d1419980ae1c8a0cbc55103be05ca0cac61b0b21028e37087c68113022400c808a8027028c009418d821616120c4c4071c21030e04b87170dba1b3475180c306760c4a0bfcc811b0a171c2ce889e82fb00d47f688aa82f70e447b14179867a019a0a0c67b063a3b9205ec17d017903563478217116101a600c828680cf019c44d8019031a0a1a033c913028224740c4880511fe244417e891500ce05ec06a844f092213044fd891908a60fb41c883b90335019e0a0891d0406063448f8189124223fc353891102fe1d0437382fd1226019c4388209086e01a471f849102f2245a0bdc913031a247c0c48141123a019c218891702f603c46f489fa831b019c3cc41899226062447f8141123a019c3588f010a061a3c48683af027a0bd430886191232063439382d50452019c358818911fe140c48682f5027a18140a0891d1dca13040ca87a90de222947d341958312050448e8ec91221063609e87830de612047d383a100ca0f4a0c4c141123a019c24889190d623c0430c81858d1e0eba0bfc2fd06e5050633290071d8a0f7c48f40bd8766116428e842e80cf20140338901123d019e2e280bd1136019c3458ad1122902f600c85bb0505019e48e8185123e02f4438843700cd02f605e891280cf16ec48f8913017a21c40338919122a1a6448481411d0a39744fd83ed08a60dba0a0c6ab0406168c40387a50f561ec40bf8e610dca1f4c2e681410b950616402890080cf1244033417d876605f205eca55123e201405e8431122e16f42dc886e817b1a6405e8919027e124472e863312420bac579891500ca3cd205ec8ff01fa20140a889150722061403f8079021e19e42dd8029154220a404880bd18c9061679a891480cf) (ReplayFast.packedGroup 6 0x1e7c3ef82ee84d30c4422e82c90a860ac419a84cb0f421e743cf870f0f921f7c76a85dd0fe209b4152825909de16ac13442c98622117416485b5006e154c1c787510e1e1ebc06c42c98562118419a42b183b20362151c50109fe0ec214fc52d07550a6e7148f8e831b156c0c642978a0213fc7d840bd8a02293427d8a5109fe293c05e8a4284db19741364293864a2552146c443170d087e156821e851719ec1a886470ce50a260968094850b3894120824b1a5109f6347868283a71a3c0e940138d1e004a0a9c68f02a5001e347800684eb1a3c513426b8d1e137203ac68f00e9067e347819e84cb1a3c47042518d1e09420aac68f02a9091e347858c848b1a3c29a423d8d1e11f202fc68f00bd08d63478444846709e469842299f32114c697421594aa229a108c1f71589077e30c8f98833701040ef4115857200e41a34095812a3382055c40717e1025666d80951846223c04a82ed19c6171c2ab87090e0e1b343618c85112e0de41084095845633541148ce30156336c04a84050816336463588950f86382c26b8215205902561158cd5012a0e4405540958456335411482330156338c2ab822b19aa337c11a8c6b080e33642c38cdb0b8e066c04a865d0b321f1436187c90f6a04520cdccdf19b608ac66a846519ba02ac11a8c6b080e336467185c70aae08a40608d4f19ae1f0c043818f1c16066a11accdb045633541148ce309ae125c66b80b3195908ce1228497195902ae1158cd50452135c66d8ce30b8e155c66b85650af6338c2e385570f761b340558c85196d02ae34787bb0d9a08ac66a8041046633141148ce302c608d412280ab195a09c402b8f171f8600a444a85391c820b5c16d840119b108d61148ce3116e252463542338452338c12588b718d608cc4a48cb68467338c12588970f761b3409a422d8aae3212115cce3045a338466d822b18d6396c3a586cd026a0c7c65b422b99c2338c66d85c70456308c11680570aaa3f543a586cd190a16b465b422d99b632b4671809319c108ae03282ed174108a666d82290006338c52a8ce105da171c4b7422999c2295467185c713c1085620c8cd6842332b466b83e3196d07b634781ec841f03a41f3903e80ff159c03f420b8a2e127a0e6c839051a1a5a097c119025d037e0878a031c4a1b4c105854f006e03f44ce81cd1096110420b850b01bd082e08786d30006211407e899d140600dc1048aab1b363fac10482a5057228b447e8a1106160c5c5158d3c84131a84655420791060e4421a41a7840e06ac0d38ca8840f324c0d48dbe83f707ec0d581a9192107ee2598dbc83e732540d38d9c8183152c06041ed9a76043c0094085800602120f5c14d050d07a67b6847b1d51077e02c83c9011104562be811483bb0b5c1c641d98aa63f320e7ca5513c9070e16288fc8363029c71a41978f1e386414f418d8e161ed415f8fc682ff005422b413b803e04ea0b8c0031e4d05be0018f34810f0104043416b86ca08520aac20d0eb904ee00883b6821722a400c887281d703ac08580f71bd21a4c1c541338c8e13d41a686768227006418440f78032015406fc0df0116000c00c810f0d1e03dc5328a55114e10540aa86190c622a1c1e18539156d03de087808b01be295400188a7031a1864001801914ca03dc2478aa5078614e425840f7882a118c318408b8006037c02080190116037c07b80190e66123207bc61901bd022e0aa808a81bf000c52a8a4514aa000c06f801911b60bf447140df8032015408780030032295446d8a45040203dc09f88a700ca044c434820d03621a8c06f873d0de21c940b884910c6213cc418863d0bfa3e3415082e50265044e001801914aa291403288db01ee04fc08981b10d45037e06f8e4f14e5044e100833d1ac605aa05bc02f00723092058c5510aba374a057c4f30385025667c80b719d22e8452a824d049609146138cd3196602bc04a8054815f02dc674811319f615540578c6f071e1d1c70380b0815f33e452a80af096e309a089c0b7007a33a205bc0b70226309c0208cf919f633d42e3813b011233b467a8a5500b2014c5188cea827733e409d8c6f016e33ec20385c714aa297205bc113016e309a060c5c7112a03043e2413b99f633e40898c27008204ec1228cb300ae02dc044413b99f233d4091c5c70aa238f41d387070a4a0fd2089ccf9015f044c0578cf4822733e452a824d12dd03062b2897c816f000c81e8286816309c413386ef197102be2e38cfa8133382c3a9804d083207b41d6409580320a1203fc2470cfa221203cc019117901461ea8003829a073c0b7810f0006345c64481e51b31000e00c80030e6602bc0e7816f021e044c085807900fe02540288d4d1aa234040598d4a80a3025407e809901fa02dc1bb80b1012e014468a85c70a961594073803500660a3c5154051812e0ddc0288035001e1a5c1468a2a816f360468585c70a96159c1228ffd1c7902c607e80c10d1e345467e8d130b8e086421e8d0d016200a40918cab1a220ab405b40c181fa02cc69e8d95043228b45b8800f1daa024438280290ea6048c23a8d928167091445b40999a1e36346be854b00a23894107803503960fe471e80990ed61dfa04acc8318fe321c2e381968007073c0b7810f0006321c6418c8918e231f4049c5c70f0100ce2c48e271909000e0b780af039e)))) (q (q (ReplayFast.packedGroup 6 0x2064e98179136e292405289e101022b2c4e182f112dd0206175857303c2040c04088c482070bcc14a89c281cb203c5588f0881c7136478c40b9817213644b240b9817213c44b240b992d6019c4b6897109ee1a9c31c80b901c6039425240e380ce25c405c896d01c6039621b83410f6625ba071c3d7017225b435381fd098214443d586e501c6040c6fa80e112ce10b44ac40e387ae02d478f8962817302e44b4896d03fa1304085849102720df205cc0b910e605bc4b140b981720384071895912ce3b3c4b140b992da258c05c880b02f60d0205cc18712da07f440987a50f561ec43c886e5170e3c2422183d71c3225741b0822901ca22a408e81430f36259c1a083db1bea38fc05c813082731ec43a1880f12c10436163847081ef092c3de40f58a5e03d2012c0430049009e013817e803b007409d40f58a76160206ec21904d5034e1258cf0803f023c1258241196100461f385e10bda03d41cc840c800f034c4eb84c101ba0f9c7c185ed01d2083c3ab85e10d26114c0038011003e03d41cb840c81bb29544eb84c10a1603dc25f84c913d221a2069c4df13ad02060408e90815f139420840ab81e2000c1d98ef31de20f343818b88811b18643ea408b856a0acc115407b9a4a15ac6e440538ac203da00dc01b002204340878a1d0469009620581b080270104029808b004a157c23380950026071c0a6819b011a0e7c24b81b3034601ec1dd823b0a1a250c0fd81a901b901ee0458013029a023424b807a811b00942338013038e02340d28066811b022c0128467011a0e4402981ce811b084c02a4013821e009423384650116014c0208163015607b40cd801307221e4c0698497011a04e405787ed0a1209f40c181590d6605dc1dd86d70a4637ec2448d1d0476130c31c865b14c629ac51f835f083905de6d58daf1b4e35d424e898a82b307ac045407b9a3636c40f28c8a804b022c0a6808b00a6009424b807b027205da03dc09501e60562012c08b012a014c0208163027205dc6da80f3004a05646a9805705ae01ec0424177a07a081a045c0530c62119c75d8177011629bc103417780a618c42338ebb012a18142328e9b0082058c6d68d691b5e05a40bb83c900b2063c04387db053e228a0bbc177012906ce1ec81ef0119014e02983c90659014e020805302c6066c44985de80a701040298088834b119c154419f8aca23c20bbcdb11b4235a40cf82b500722af209cc13900a901ee03d8177047209dc13e808103a5068e68e8bb8833f36c41258d6882b305646d8419982d221420bec4e30ec502160428088810301ec040869a829313440a44175818e15140d9414f84ea067a061c16718d902ae02180aa8167164c3f2404982360dec2c48557012e00d41138e7d1dfe29a400787050e1a1c2407086a51c0e07c437080c31d463f6c31d81a9034a068c33187ef0dce061402481048127155c0be400b9fae1c34005883a811f332c0478093198e02cc634840b080e3ce409b8093198e02cc6348407021e0664391808d0412014c1ec83ba8167333c0ba8c2119a2024c6638041033633240598cab00ae053c0444093870a333c6688cc70b8e152c0498fd519561d2c3668c85063e32d20a7c391011d04061268122811f333c6658cd10b8e29bc4f64015862e107c05388f70a8209641508a91033e00540a7823d011d035e31380d90bf6180c2a340a98aea01841224083880e010c05480610aea085c38180d702aa04440418244814704042ab88ab16461c3400480a2832b39a41a7860505d606540e042a3836a032c063854504790a7e1068f5102c62a740e3429b8d621814780867283ab3dac0ea429780720afc3df8ff90e16149c3da9042852327f45c989d284430a9c148822084e7029c7cd426f8c0617ec2a388c684db04b419e809484d31c541f7425f8ce219a44d2425984e6097a0aac10902a900ee01d83e4845300ec2cf41d580761bea0e8c03b0dfd061601d81d481cb00ec36540d98cda19a40c240bd90fa006446140a194aa039201dc26f007616bc06c80a102ce02f201dc03b00b20a6c01f80a1017a056c51b403b80760b8a050c03b05c616d406c80a103a20f2414b41d181420a6c23385430abe14040c4826d08ba0db460483a2817b13fc27d88ef1fa900ee05e8229007609a43a98747071e153c5fb8b1103a22b2205ec0d9045202f412c8bf6817b08a412c829b0aba3f5405e874702b61d4c151853d166508a611485b484db09b40504229814209b411487790eaa3e3c2b44229889a03620a4c1490d1208a214dc0d901420a7c19a846309aa0a6c01b84fd09f6150c0d484cd0f3a156214fc4d505361134364874d06ea117214dc5b509aa028423380d90a8606a427e84fb099a028414d879684531a1c1144297852e16ba14dc777089a09b214bc99104db119419a42699f1e0a5c5644259853622820e8c4ff09f6059c3ac8296807700c401d8aac817b140427f84fb092a1e143c587530e9a0a7a050c26d04d2135422e8311017a16d4021840b03a20cd4225877b0eee1d843ec80d9057a09640d881bd09de0284381836c83a309b405e84610b6902f613684c1062211742a9826909aa13f40e88681007a0ac419a838f0e8e1d44705870f07ba3b5c1b68259081212a40de894d1ec202f2158c03d132509b62a1845d0622036415f865d0996) (q (ReplayFast.packedGroup 6 0x39f438285211c0e1f7412a800b020500fe15282ad06120b5c6af403b80760a94156830905ae30ea01dc27104ce089c29487051c0e1f7412a8c590017024420380831f3a04ac005402d8b6e0a1a00dcc25049a33c200acf051bc100366a4824d186d002e1e98e10800b00146a3800b063e3192005c00b14da006c6ea800b192a38f43828df714aa00146a382611d52003418b8d5d002a07ac6b9401b9baa002c64a8e3d0e1a1b843828df71ba600146a38d9d19ce07cc0498dcb04c201c41338d250462002422a40159baa002c64a8e3d0e0a37dc6e980051a8e098403882671a4a159c4cf400d800a00346a3400b800a351c00582a50036367400a8d5d055a339a00dc2b919cd002e6ea801b18ae00bc673800b1b9d006e0028d47014e374c10c810f007e09cc47c81a119ce006c6ce802d081a06d40dd82350052045c20d88fa805b375405880051a8e10247548dd10616198408a401b800a351c0878ce704e60684053803f0162086400d8139005100361338271020900166ea8ce71ba6003462b824d111e1c3436a80050b121c1470382570012162c6e7400d801a001402a80190b120a1c33285c504ce094c6fc822c801b339c01c80050b12155c6b982b5044e1c143868e070dda3a8c12b82531d263254004800d012202746e5810f005a374c12580591b3a22b402481a110ee38540ff815f007501660878ce700b206840d5813b075101661258ce700720ad4113870b0e6a1c146fb8e15068a02ec17980771a4901266b98ce7056a00e416288ad1aba06840ab812e805b043c10e803f19ce00e46b982b5044e1c143908df71bae02340a38dcd1aba04a4014805900ae3494120807b059e072400d82cc800b0c2c0248005005a35cc0468dcd1fc203641258dd281b30b3c6eb8ce70f5e1c2c3948d73056e055c17f408d9bae339c0c687ae805b339c0028dd700920c2c0ec8dcd1c560c0c7f04005809200b464a830b0aae178c6e98ce7007200146b982c312a60a8414e8d2518ca048409282cf0ace088c11e87050e0e37dc361822f04ce0572002c04919ce00e46e98557056a184c38686ed011a00140d58dd108c637342958dce800b339c6e986130e1a1bb415a82eb02ae001205dc15b0a7a04c2046c30b19ce374c12582b51b3a070c162825f02520d646e681a115d501261858d5d061a367467382ad023201246e9808d1ae6092c0ab821e811b00e42ab82270e1a1bb41638ccd06a101266ae8ce70072155c15682270e121b3438587b5005a32541868d9d0616375c2ea87f31ba206f41ab865507dd00b606c8589012e05246eb8dd3009235cc1258e3d0e0a381c12a870d0dc21bb401a830b0aae339c15a802d017603840468d5d038604e608b87e8811b0ad45c5830f025e050c0ff8165011900b606c81491bae025c6e980491ae6092c71e870d0dc2339c0ac86710b121c14703825504ce1b5401a830b03420d541628d5d02c20b440168d250aea04e20b0cd5d1ba635cc1258160805b0b3c1688d251fea3c5c6e4802d18ad0586110816c81b305246eb8049061618146ce8dd31ae6092c4a540498292375c1858b8b01b236741868d5d058638ac6738dcd0572012206ccdd71ba6025c01a816104ce1bbc38c8e070dc21c14447888d18ae319402a823300ae09dc673886704fa05640db80d882c3375c1638dd3012e00d42ab8ce702c208fc5508d5d1b920ab41bb8565044e1c143868a2f0dc2176c0ac816d88c637320b0c2c71ba6025c01a85571a4a319471e870d0e0e1b8436181590ce20d540d080bb01fa057614185c506f1056601a8e1f1ba105260a48ce682af1a346e74149857e0a0473e414382b6057c0ae8d7300aa315a09dc4091ba104e66e4819f1ba504ce00c88be80c707840f180628263315c0b28ce681b30b1c06c8354825b3bd47888350823b10b408e816d0aea128c325411d853224e2082cdd31a4a23d462b4103849a376a03ec07d0c8e008207fc3430511002e2ab816700162efa075c6b708d503460fc895a815f0a1c4c7816f1331029671e888f1bc1023608286e503a102064f689d3014a27f403488c501022364081408181a20cbc04089d3011a27d403488c5014a27f4248813f098203ac4fc8193038a02ba075c4c1014a27f426187ff13fd034604080a513fa274c357835d011a27d403488c50922080c09f82911d720dc4260874101a227e426189ff026606544e48aa7031601940c289e901fe21fa068c9d3011a27d403488c5014a27f42488291010204fc2b980eb015f21fc76e896e810302944fe80670102132426289ff102e27e2040c9d3011a27d403488c509223ae40408102814b10944ff84ed1d76019c05289d309a627e43548069118a07dc1b8873b0f9e1d0439b867f170e17bc22186ac811b04744f0808d050e03444f6408d80ce02344ff89d3025a270c179813913fa02bc09841398992040a057c80f0e821cdc47684c71e1202d408183d713fa02bc4f6412d811a27fc03389d3101e1d0439b815703be04b2098c14913f104b670c828d13f10236033812d13a626dc30386b1026227f4046862f13f20bac262810282633d9c143412d89ce27f4033812d054a274c17c8179020613144f689f90ba20d4404a41038892040c4fa8491023b01a4462410393c2142c2278103109e05ec0b04103800605bc1e983b3039d) (ReplayFast.packedGroup 6 0x40508171039d0036093805e8017000400183d30429002602f846c8003000415280fd001600b400685571786011c33282670046002400282eb0032258480383fd12da0314227825102aa047a005c01b00060004002800b070a0c0c282401b92c6006c33280030002001402880191796093413889cd117a25d418185a908ee276200dc001054a3fac01c401580060f4a000c0090002005400d800100120014001811305ba0b5c16d823d0cca09e411b80d101aa012402d401b800a044c002800105ae00240018015009a01f406840158212085c00280190cca0c24018827906b60b641a840018012001400c81090222000400a80f309420c2410d801a802b000c5e5895a8003000c5e580011a52000c62e804b001233c40068557000a03f40848111002a01ac0b38ddc802b33c415c807b005e003a000c003179600b40048003179600140068111021202dc2ab80fd002a32bc01b82250e1a1b5400081671a4d00de15c82ad1a363414017c5e3029e18b200ac04b000602dc0ce400d801a0054695400d800a003400482a519e60ae46d982bf1bc60ab46b085e315220774090823c802b003400482a519e60ab46b082bf1bc637840018c5f005e005407e806902120b3c088862c801b33cc0018c5f005e00546f08551044a1c3436a80fd1bbe059c0004009801a002c52a8055006a03f401c80a50e1a1b54370806f001202fa006c55d14aa015400180fd174200dc0068bca8083000c211401f8d620104145401b84ea00c41a84005826e000e0a680050006275a002c10f00da105431884630006001402e801900da258c06f8e2d003e05a403c40058c66401c029863100da00640028077070e1d443718a55021e0154032802d000603f4306801b117a03b44d6406d8006401c1c2819b0c66014c00589628073002c016c071026e30943328267004603bc0168c4b0072318416380d705d2259201cc7bf0e0a0afc0168c4b18be155c175805101fa204c4b0810b12b608041608c3b0baa13a414b8380805b01b41978961007200b44b8867b09ea3d9c05c403998be00e42ab82b912b60b0c61d846518b6237c1998aea80e3000c4b1406d97420012034c93f11090136167804d00b601a403682d30a3d01b602d82d70576256a026ca5500da01c416b804d10be0124149407184920b4c4ad406d97961144026c163009a19ec10682a3020d01a6002800f189605f468d405194aa0202026c075004100c60658174805732346d68dbb02023132007ca55001d004e18f8bec801f0a1c018800f1922004c0158bed012a01441c8804c80a300c40098c51003201c445f404d9b6200c42038da901f201a44ec402b9b8602542ab80310026314407e80710b85003e018801318a236c46e180a3001e350c0188dc30aae004c628801901fa2a2c5f683e31b4a013404a802b00e201b2015c2a50105003e0188dc30aae004c628802b1b6203f404b81cb0b1228ac619800f15162fb41858267054a2a8411f8da51aae0ddc02681cc80630064018805118a2000c0a683211ad9020e18482d70f1101460188019010622fa018cd9f01fa00c4690805118a2012c6e1853f01070254038c1671b7101460a680311b3e28445d0403180a200c4628810f081d01a620b84191eae3692028c051000600c462840519b86367c0348c51029a35b40458fea8063370c032807100a2160c01840719b3e15543f1874b0d9a1d4438786e30e8e381c03280fd00d20f3c550826700e210246de808307c61fdc6a180090ef901c66d88c911cfe0f8c6a140699b3e15546d887e30ea21b8c032803100d20f8c6de8d43081239fc64840319b62367c62880311d061d243b787470ea603f46d2804d169214fc5f68071082e10ec1d584911b7101c66288d9f1b6200c474187510dc60214648840f1cfe01c46a140859b62367c07e8c51009a14fc0188e830e961b343a4876f0ea21c3c3a3875316fe02d406680cf010636f47098da90832026421d893d0756027c04d8203027e0752041c0cf1b3e130420680711a860fbc03380ff203501a67ab84c1082a033c2068db11b3e31440188e830e921dbc07e841707ce0fa421d869f00d2255c6a187111a4101a61348e8280c30aac3cc405580aa320c0308c9f01ee31b202ac05500c20e140f5852107aa01a4457405599360154641816918d901560ad80c300aa3072030cca118da0184651800b0f7e165438587b5031a326464a82ef0cba118464e406198da021464f8c6d055a0ae463c8c8b0bc6086c2a88c950abe31b427c8c9b00160b1423281971522020c47888c90332158c2b28c7519060e0c06e8c9700c2254c76586290c4e091c08e4085810a020c64a4085992a13e4005808702b6022460e8c9b02d2320c0428c9f157a325a044c00b010e059c64d40879fae154464f4085829a021a041c11b08ca326203ec385001501ee1318cf080ef15542a78de0806f00dc4fb4075865e01f442c404186a219ac020827500ea2aba02cc32f00fa09bc42c4057849e02b2024c02103222552020c25b02a500fe24d890503ce1314483403b86962a32006c31f001900b662f8aa31895002e3328005001600b402a85b700d100b6020826700460a1402b8085011203ac823401b81a6023a005c249016e19941338005179609c400680150aae162400d802d003200ec126803f044e))) (q (ReplayFast.packedGroup 5 0x8142008028802b001401f8041001e00cc003811305ae000452a80fd002a0f8c04085c70046371c1578d588083006c01040338036008401f8003000a0004009800f0066171c02082cf022500ce0018a55006501066e38d230a9a01fa01fc01b06b500ee009824d001d006e30281bf0036199401d8ea9085a401c0dc803d839e000201dc0050cca03bc00d88e504f60d4418180279bd60054003401b800a0064323860510b2304c01d400794aa278480380010142277c01380050006001c00d8665085a0f5c3b6830300e60d2c4eb8efb00ce27344f180e513b9009e00180070eda0064013803d007e24cc4698a0901fe292a01fc003000e1db401380050cca10b401e8b8913ae3bec42d83e91f3a38e427580f105d6112402080db077a0544596803f07d609fc1cd8414808300644ed403f880a000c1de8151008a0faa01ec019015a22fc521806704da2862013c0030eda001400c835b06a2191c71c8a8c800f13ac00380cf13ad001e4e689d7000a0bac4ef8e4f0e821eb4355800100ce009c224849915a613044ee89e3000e0f9c0748645025a3aca013c0c9019a00644ed8a99004d00e60028c2b0c1e04343818204804f009c49b83bd064d00de01f89a303ce268201ac00114aa238a017c10901960a8c0ba81da802700bc00980371836312c01a8c52806f00bc030800f1896314c2e38080806b048c007403397da02ba017c00f189630d40178c45007a314c2e38432805f314c61a800f0aa2312c2e385890b3600dc3e187cd1c0e1c3c01980351516157c0078c4b0072311c1e9802f0182306c0c48c488073003c2a88aa11cd6099c61c8e03044e0ab404a4035801e15442e3859b0f9a1c3c01a4033801e154461a85891896171c2cd87c50d860c8c0078551186a312c2e380370b12166c3e187c50d86315401c8565188e1c845458deb1cd60b3c61c80331bfe0cfa01cc00f153e312a01bc00f0aa216242cd87cd0e1e2fb401ac173012900be04b83770aca00ba019cc55057e0252017c5c7020200d42a88589026a0cfc01987c3054a381c12a8ea304ce0c2c147823f187100b6002801b8036000c78588f3005a010401780310002295404080031862171c5f6860d0c56090c432865f145205bc4f7403194aa000400c892b018a02ac4b1402f80ce295404082eb000600640178c31115202e44b0813d034e0dfa017c06714aa020417580010b8e1724007802f05d6329409e806703ee06bc0d6821104161bc459789d0805f000c00c80fd021602f443681ad089222ea016c303137e05bc4de401b803637ac18180048047003c2e38d451926025c073401b8006199420986651f3a) (q (ReplayFast.packedGroup 4 0x32c07880190cca38e42168f9d003a02a454e802f01f609941848073069207a2000c00d001e001400c81110212199400b80010612186c004835b01ae007a004c0050cca003400b800100320c24014805900410006004800d002e003c8038001000e002c0b781ce8017001418186650212044400c80f500e611dc71c8ecf04ba00742ff816b059500260028303004e003400b800f000a000c52a80230086002400582fb0d2630ac031864e801700140078003001a008c3328703085a401c004800b081630bc06482c702820d5c1e98ef510b50026007802300860014163800d002e04240888011014e00940a086230011004652a89cb05f50036008800d0026130414d899a801b401c00a800d11d600d2006c00f002a03c406480cd022219947ce842d1246102402b80390c1e0d2c006401592e2004600a90070caa004c01b84c114aa00040a5892b00220e5c07140158caa00544c24013800a0bac803896d00261c7200aca55200e001417580010032310c05580b28027401c018400f8036001400a804f0006008c00d802d000e0084009800f012a00ac0b38391026500a6001803a8047000c1ea8006802b001c0028015000600b400d83570cca3c2c315864f04b6097408381d7200e000c002802d063e272c1608f0b17123cd40a2803d03ea) (ReplayFast.packedGroup 0 0x52a828700023c0c003816f007a001c40f8001041a000c0c080c7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23144 : (runProg 6 (evenMask 217) (s23144,get4 s23144 0) p23144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h116 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4106,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z5510 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1922,(R Z6691 u116 116),Z1922,Z1922⟩,(R u106 Z2997 106)⟩,⟨⟨Z182,(R (R Z4859 u36 36) u38 38),Z182,Z182⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5802 u38 38),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2214,Z6974,Z2214,Z2214⟩,(R u63 Z3235 63)⟩,⟨⟨Z366,(R (R Z5064 u38 38) u84 84),Z366,Z366⟩,⟨Z1423,(R Z6140 u74 74),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7320,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3465⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z5258 u36 36) u84 84) u96 96),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6523 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z7657 u116 116),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4230 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z5547 u36 36),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z2002,(R Z6736 u74 74),Z2002,Z2002⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z213 1),(R Z4912 u38 38),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1286,Z5863,Z1286,Z1286⟩,⟨Z2317,(R (R Z7020 u104 104) u118 118),Z2317,Z2317⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5087 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,Z6248,Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R Z7350 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3553⟩,⟨⟨Z671,(R Z5303 u84 84),Z671,Z671⟩,⟨Z1765,Z6572,Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7698 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4294 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z972 18),(R Z5676 u38 38),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6824 u108 108),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4947 u22 22) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1315,Z6008,Z1315,Z1315⟩,⟨Z2348,(R (R Z7104 u74 74) u116 116),Z2348,Z2348⟩,Z3319⟩,⟨⟨(R u15 Z524 15),(R Z5152 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,(R Z6323 u104 104),Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R Z7437 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3618⟩,⟨⟨(R Z719 u74 74),(R (R Z5346 u22 22) u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1813,(R Z6611 u108 108),Z1813,Z1813⟩,⟨(R u127 Z2852 127),Z7729,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4574 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),(R Z5763 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2167 106),(R Z6868 u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3197⟩,⟨⟨(R u15 Z308 15),(R Z5017 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,Z6080,Z1388,Z1388⟩,⟨Z2383,(R (R Z7125 u74 74) u116 116),Z2383,Z2383⟩,Z3378⟩,⟨⟨Z569,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z569,Z569⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6448,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7616 u104 104) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3665⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),(R (R Z6647 u104 104) u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z7830 u104 104) u116 116) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R (R Z5532 u36 36) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1959,Z6699,Z1959,Z1959⟩,(R u124 (R u106 Z3005 106) 124)⟩,⟨⟨(R Z190 u84 84),(R Z4865 u36 36),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,(R Z5807 u38 38),Z1235,Z1235⟩,⟨(R Z2237 u108 108),(R Z6980 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z5073 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z6148 u74 74),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7333,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3491⟩,⟨⟨(R u15 Z630 15),(R (R Z5271 u36 36) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6540,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z7665 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4254 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5553 u38 38),Z917,Z917⟩,⟨(R Z2024 u104 104),Z6767,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u124 Z3110 124)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1293 18),Z5938,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2326,(R Z7032 u118 118),Z2326,Z2326⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z452 65),(R Z5106 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1496,Z6264,Z1496,Z1496⟩,⟨(R u49 Z2516 49),(R (R Z7380 u104 104) u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3585⟩,⟨⟨Z689,(R (R Z5328 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1786 u36 36),(R Z6583 u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),(R Z7709 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4310 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z984 18),(R (R Z5714 u36 36) u96 96),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2102,Z6831,Z2102,Z2102⟩,(R u127 Z3162 127)⟩,⟨⟨Z277,(R Z4969 u36 36),Z277,Z277⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z6019 u116 116),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2364,(R Z7109 u74 74),Z2364,Z2364⟩,Z3324⟩,⟨⟨(R u79 Z543 79),(R Z5157 u38 38),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1532,(R Z6340 u116 116),Z1532,Z1532⟩,⟨Z2541,(R (R Z7471 u104 104) u116 116),Z2541,Z2541⟩,Z3633⟩,⟨⟨(R Z723 u74 74),(R (R Z5360 u22 22) u86 86),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1848,(R Z6619 u116 116),Z1848,Z1848⟩,⟨Z2873,(R Z7734 u104 104),Z2873,Z2873⟩,Z3814⟩⟩,⟨⟨⟨Z158,Z4636,Z158,Z158⟩,⟨Z1141,(R Z5774 u36 36),Z1141,Z1141⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6889 u74 74),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3210⟩,⟨⟨(R u15 Z320 15),(R Z5023 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,(R Z6091 u116 116),Z1393,Z1393⟩,⟨(R u106 Z2387 106),(R Z7136 u74 74),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3412⟩,⟨⟨Z581,(R (R (R Z5202 u22 22) u84 84) u86 86),Z581,Z581⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6467 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),(R Z7636 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3684⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5385 u22 22) u38 38) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,Z6660,Z1900,Z1900⟩,(R u113 Z2955 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z789 79),(R Z5537 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6707 u116 116),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3018⟩,⟨⟨Z194,(R Z4872 u38 38),Z194,Z194⟩,⟨(R Z1259 u17 17),Z5823,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2249,(R Z6989 u116 116),Z2249,Z2249⟩,(R u127 Z3253 127)⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1465,(R (R Z6159 u74 74) u116 116),Z1465,Z1465⟩,⟨Z2478,Z7337,Z2478,Z2478⟩,Z3498⟩,⟨⟨(R u79 Z647 79),(R (R Z5277 u38 38) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1749 106),(R Z6551 u108 108),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2743 113),(R Z7672 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u17 17),Z5573,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2038,(R Z6776 u116 116),Z2038,Z2038⟩,(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z4928 u38 38) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,Z5968,Z1298,Z1298⟩,⟨Z2330,(R (R Z7065 u74 74) u116 116),Z2330,Z2330⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R Z481 u42 42),Z5137,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1501,Z6280,Z1501,Z1501⟩,⟨(R u113 Z2526 113),(R (R Z7395 u116 116) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3596⟩,⟨⟨Z695,(R (R Z5334 u22 22) u86 86),Z695,Z695⟩,⟨Z1791,(R Z6592 u116 116),Z1791,Z1791⟩,⟨(R u127 Z2834 127),(R (R Z7715 u104 104) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4454,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z5721 u38 38) u96 96),Z1023,Z1023⟩,⟨(R Z2108 u42 42),(R Z6836 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3166 127)⟩,⟨⟨Z291,Z4998,Z291,Z291⟩,⟨Z1343,(R Z6032 u74 74),Z1343,Z1343⟩,⟨(R u106 Z2375 106),(R (R Z7116 u74 74) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3351⟩,⟨⟨(R u79 Z551 79),(R Z5164 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z6420,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7575 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3641⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6631 u104 104),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2912,(R Z7750 u104 104),Z2912,Z2912⟩,Z3826⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4752 u22 22) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1156 88),(R Z5782 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6920,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,Z3222⟩,⟨⟨(R u79 Z335 79),Z5031,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1399,(R Z6108 u74 74),Z1399,Z1399⟩,⟨(R u106 Z2391 106),(R (R (R Z7155 u74 74) u104 104) u116 116),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3434⟩,⟨⟨Z590,(R (R (R Z5207 u22 22) u84 84) u86 86),Z590,Z590⟩,⟨(R Z1630 u24 24),(R Z6482 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z7642,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3691⟩,⟨⟨(R u79 Z755 79),(R (R Z5393 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1907,Z6671,Z1907,Z1907⟩,(R (R Z2986 u42 42) u60 60),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4210 u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5542 u36 36) u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,Z6715,Z1978,Z1978⟩,(R u127 (R u124 Z3050 124) 127)⟩,⟨⟨(R u1 Z201 1),Z4891,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1274,Z5853,Z1274,Z1274⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z7016 u104 104),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5082 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1479,(R Z6167 u74 74),Z1479,Z1479⟩,⟨(R Z2503 u108 108),Z7344,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3524⟩,⟨⟨(R u79 Z658 79),(R (R Z5282 u38 38) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1756 106),(R Z6563 u118 118),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2774 u38 38),(R (R Z7685 u116 116) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3743⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R (R Z4278 u22 22) u38 38) u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z964 u84 84),(R Z5613 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6807,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u63 Z3127 63)⟩,⟨⟨Z258,(R (R Z4938 u22 22) u86 86),Z258,Z258⟩,⟨(R u18 Z1305 18),Z5992,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2343,(R Z7081 u74 74),Z2343,Z2343⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R Z485 u42 42),(R Z5147 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1507,Z6292,Z1507,Z1507⟩,⟨(R u113 Z2530 113),(R Z7427 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩,⟨⟨Z711,(R (R Z5339 u22 22) u86 86),Z711,Z711⟩,⟨Z1799,Z6600,Z1799,Z1799⟩,⟨(R u127 Z2846 127),(R (R Z7724 u108 108) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4550 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1049 u17 17),(R (R Z5756 u36 36) u38 38),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u106 Z2115 106),(R Z6856 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3188⟩,⟨⟨(R Z297 u86 86),(R (R Z5012 u36 36) u38 38),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1370,Z6064,Z1370,Z1370⟩,⟨(R u106 Z2379 106),(R Z7120 u74 74),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3372⟩,⟨⟨Z562,(R (R (R Z5193 u22 22) u84 84) u86 86),Z562,Z562⟩,⟨(R Z1551 u86 86),(R Z6432 u108 108),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2549 49),(R Z7586 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3647⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5374 u22 22) u36 36) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,(R Z6639 u104 104),Z1885,Z1885⟩,⟨(R u49 Z2929 49),(R (R Z7766 u116 116) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3842⟩⟩,⟨⟨⟨Z174,(R (R (R Z4790 u22 22) u38 38) u86 86),Z174,Z174⟩,⟨(R u88 Z1162 88),(R Z5790 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2198,(R Z6964 u104 104),Z2198,Z2198⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z344 79),Z5048,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1406,(R Z6128 u74 74),Z1406,Z1406⟩,⟨Z2401,(R (R Z7171 u74 74) u116 116),Z2401,Z2401⟩,Z3460⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5226 u38 38) u84 84),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6507 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2654,(R Z7650 u118 118),Z2654,Z2654⟩,Z3699⟩,⟨⟨(R u15 Z760 15),(R (R Z5409 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R (R Z6680 u108 108) u116 116),Z1917,Z1917⟩,(R (R Z2991 u42 42) u60 60),(R (R Z3986 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z5521 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R Z6692 u116 116),Z1923,Z1923⟩,(R u124 Z3002 124)⟩,⟨⟨Z185,(R Z4860 u36 36),Z185,Z185⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5803 u38 38),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2229,(R Z6975 u104 104),Z2229,Z2229⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z377 u24 24),(R Z5068 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u124 Z1424 124),(R (R Z6143 u74 74) u104 104),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7321,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3467⟩,⟨⟨Z618,(R (R (R Z5259 u38 38) u84 84) u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6524 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z7658 u118 118),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4234 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5548 u36 36),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2015,(R Z6737 u74 74),Z2015,Z2015⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z221 65),Z4916,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1287,Z5874,Z1287,Z1287⟩,⟨Z2318,(R Z7021 u104 104),Z2318,Z2318⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z447 65),Z5103,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1493,Z6252,Z1493,Z1493⟩,⟨(R u49 Z2511 49),(R Z7351 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩,⟨⟨Z676,(R Z5306 u84 84),Z676,Z676⟩,⟨Z1782,(R Z6575 u104 104),Z1782,Z1782⟩,⟨Z2806,(R Z7700 u108 108),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4298 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z973 18),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2083,(R Z6826 u116 116),Z2083,Z2083⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4948 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1318,(R Z6011 u108 108),Z1318,Z1318⟩,⟨Z2351,(R Z7106 u74 74),Z2351,Z2351⟩,Z3320⟩,⟨⟨(R u15 Z529 15),(R Z5153 u36 36),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1519,(R Z6332 u108 108),Z1519,Z1519⟩,⟨(R u113 Z2536 113),(R Z7441 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3619⟩,⟨⟨(R Z720 u74 74),(R (R Z5349 u22 22) u86 86),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1814,(R Z6612 u108 108),Z1814,Z1814⟩,⟨Z2855,(R (R Z7730 u116 116) u118 118),Z2855,Z2855⟩,Z3810⟩⟩,⟨⟨⟨Z139,(R Z4576 u36 36),Z139,Z139⟩,⟨(R Z1074 u86 86),(R Z5764 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2168 106),(R Z6878 u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3200⟩,⟨⟨(R u15 Z309 15),(R Z5018 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,(R Z6083 u108 108),Z1389,Z1389⟩,⟨Z2384,(R (R Z7126 u74 74) u118 118),Z2384,Z2384⟩,Z3380⟩,⟨⟨Z578,(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),Z578,Z578⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6456,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z7617 u104 104),Z2594,Z2594⟩,Z3666⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),(R Z6651 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z7832 u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4146 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),(R (R Z5533 u38 38) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1968,Z6700,Z1968,Z1968⟩,(R u124 Z3006 124)⟩,⟨⟨(R Z191 u84 84),(R Z4867 u36 36),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1236,(R Z5810 u38 38),Z1236,Z1236⟩,⟨(R Z2238 u108 108),(R Z6985 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u88 Z385 88),(R (R Z5074 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,(R (R Z6152 u74 74) u108 108),Z1447,Z1447⟩,⟨Z2454,Z7334,Z2454,Z2454⟩,Z3493⟩,⟨⟨(R u15 Z634 15),(R (R Z5272 u36 36) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6541 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),(R (R Z7668 u104 104) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4258 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z5555 u38 38),Z922,Z922⟩,⟨(R Z2025 u104 104),Z6768,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩,⟨⟨(R u65 Z232 65),(R Z4923 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,(R Z5942 u116 116),Z1294,Z1294⟩,⟨Z2327,(R Z7056 u74 74),Z2327,Z2327⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z455 u74 74),Z5114,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1497,(R Z6268 u104 104),Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R (R Z7381 u104 104) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3589⟩,⟨⟨Z690,(R (R (R Z5329 u22 22) u86 86) u96 96),Z690,Z690⟩,⟨(R Z1787 u36 36),(R Z6584 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),(R Z7712 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4378 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z985 18),(R (R Z5716 u36 36) u96 96),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2104 u42 42),(R Z6832 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3163 127)⟩,⟨⟨Z284,(R Z4970 u38 38),Z284,Z284⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z6020 u116 116),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7111 u74 74) u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3325⟩,⟨⟨(R u79 Z544 79),(R Z5159 u38 38),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1533,(R Z6343 u118 118),Z1533,Z1533⟩,⟨(R u49 Z2542 49),Z7569,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3635⟩,⟨⟨(R u15 Z727 15),(R (R Z5362 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6620 u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R Z2883 u24 24),(R Z7741 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3816⟩⟩,⟨⟨⟨Z162,Z4678,Z162,Z162⟩,⟨Z1142,(R Z5775 u36 36),Z1142,Z1142⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6890 u74 74),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,Z3213⟩,⟨⟨(R u79 Z328 79),(R Z5025 u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,(R Z6092 u116 116),Z1394,Z1394⟩,⟨Z2388,(R Z7144 u74 74),Z2388,Z2388⟩,Z3417⟩,⟨⟨Z586,(R (R (R Z5203 u22 22) u84 84) u86 86),Z586,Z586⟩,⟨(R Z1627 u24 24),Z6472,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),(R Z7638 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5386 u22 22) u38 38) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1901,(R Z6663 u116 116),Z1901,Z1901⟩,(R u113 Z2956 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z791 79),(R Z5538 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1975 u118 118),(R Z6708 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u1 Z195 1),(R Z4873 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1260 u17 17),Z5824,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z6990 u118 118),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1470,(R (R Z6160 u74 74) u116 116),Z1470,Z1470⟩,⟨Z2479,(R Z7338 u108 108),Z2479,Z2479⟩,Z3506⟩,⟨⟨(R u79 Z648 79),(R (R Z5279 u38 38) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1752 106),(R Z6552 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2744 113),(R Z7675 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u17 17),Z5577,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2039,(R Z6777 u118 118),Z2039,Z2039⟩,(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩,⟨⟨Z244,(R Z4932 u84 84),Z244,Z244⟩,⟨(R u18 Z1299 18),Z5980,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2338,(R Z7067 u74 74),Z2338,Z2338⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z482 u42 42),(R (R Z5138 u36 36) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1503,(R Z6283 u116 116),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R Z7396 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3601⟩,⟨⟨Z705,(R (R Z5335 u22 22) u86 86),Z705,Z705⟩,⟨Z1796,(R Z6595 u118 118),Z1796,Z1796⟩,⟨(R u127 Z2837 127),(R (R Z7716 u104 104) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4470 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5722 u38 38) u96 96),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2110 106),(R Z6837 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3175⟩,⟨⟨(R Z294 u86 86),(R (R Z5002 u36 36) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1364,Z6040,Z1364,Z1364⟩,⟨Z2376,(R Z7117 u74 74),Z2376,Z2376⟩,Z3352⟩,⟨⟨(R u79 Z555 79),Z5166,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6423 u104 104),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),(R Z7581 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3642⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6632 u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2920 49),(R (R Z7751 u104 104) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3829⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u88 Z1158 88),(R Z5783 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z6921,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z340 79),Z5043,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,(R Z6112 u74 74),Z1400,Z1400⟩,⟨(R u106 Z2392 106),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3437⟩,⟨⟨Z591,(R Z5222 u84 84),Z591,Z591⟩,⟨(R Z1631 u24 24),(R Z6484 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),(R Z7645 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3692⟩,⟨⟨(R u79 Z757 79),(R (R Z5394 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z6675 u108 108),Z1911,Z1911⟩,(R (R Z2988 u42 42) u60 60),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4214 u36 36) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5543 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1980,Z6720,Z1980,Z1980⟩,(R u127 (R u124 Z3051 124) 127)⟩,⟨⟨(R u1 Z207 1),(R (R Z4905 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1282,Z5854,Z1282,Z1282⟩,⟨Z2295,(R (R Z7017 u104 104) u108 108),Z2295,Z2295⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5083 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,(R Z6168 u74 74),Z1481,Z1481⟩,⟨(R Z2504 u104 104),(R Z7346 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3525⟩,⟨⟨(R u79 Z659 79),(R (R Z5284 u38 38) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1757,(R Z6564 u118 118),Z1757,Z1757⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7686 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4280 u22 22) u38 38) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z5639,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6811 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u18 Z1306 18),Z5996,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2344,(R Z7096 u74 74),Z2344,Z2344⟩,(R u127 Z3298 127)⟩,⟨⟨Z512,(R (R Z5148 u36 36) u38 38),Z512,Z512⟩,⟨Z1510,Z6302,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z7429 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩,⟨⟨Z712,(R (R (R Z5341 u22 22) u86 86) u96 96),Z712,Z712⟩,⟨Z1808,(R Z6603 u104 104),Z1808,Z1808⟩,⟨(R u127 Z2847 127),(R (R Z7725 u108 108) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4556 u36 36) u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R (R Z5757 u36 36) u38 38),Z1063,Z1063⟩,⟨(R u106 Z2116 106),(R Z6863 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3191⟩,⟨⟨(R Z298 u86 86),(R Z5013 u36 36),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1375,Z6068,Z1375,Z1375⟩,⟨(R u106 Z2380 106),(R (R Z7121 u74 74) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3373⟩,⟨⟨Z565,(R (R (R Z5194 u22 22) u84 84) u86 86),Z565,Z565⟩,⟨(R (R Z1552 u86 86) u96 96),Z6436,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7587,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3651⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,(R Z6640 u104 104),Z1886,Z1886⟩,⟨(R u49 Z2932 49),(R (R Z7800 u104 104) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3843⟩⟩,⟨⟨⟨Z176,(R (R Z4791 u22 22) u86 86),Z176,Z176⟩,⟨Z1181,(R Z5791 u38 38),Z1181,Z1181⟩,⟨Z2204,Z6971,Z2204,Z2204⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z346 79),Z5050,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1408,(R Z6132 u74 74),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7172 u74 74) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3462⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5231 u84 84),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6516 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2668 u36 36) u60 60),Z7652,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3701⟩,⟨⟨(R u15 Z761 15),(R (R Z5411 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R (R Z6683 u108 108) u118 118),Z1918,Z1918⟩,(R u124 Z2992 124),(R Z4054 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4126 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z5523 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1955,(R Z6695 u118 118),Z1955,Z1955⟩,(R u124 (R u106 Z3003 106) 124)⟩,⟨⟨(R Z188 u84 84),(R Z4863 u36 36),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5804 u38 38),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2230,(R Z6977 u108 108),Z2230,Z2230⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z378 u24 24),(R Z5069 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u124 Z1430 124),(R (R Z6144 u74 74) u104 104),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7325 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3488⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,Z6532,Z1712,Z1712⟩,⟨Z2700,(R Z7660 u104 104),Z2700,Z2700⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4238 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5550 u36 36),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2016,(R (R Z6741 u74 74) u104 104),Z2016,Z2016⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z225 65),Z4917,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1288,Z5930,Z1288,Z1288⟩,⟨Z2319,(R (R Z7028 u108 108) u116 116),Z2319,Z2319⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z449 65),(R Z5104 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1494,Z6256,Z1494,Z1494⟩,⟨(R u49 Z2514 49),(R Z7355 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575⟩,⟨⟨Z682,(R Z5309 u84 84),Z682,Z682⟩,⟨Z1783,(R Z6576 u104 104),Z1783,Z1783⟩,⟨(R u63 Z2808 63),(R Z7702 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z4300 u22 22) u86 86),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 Z974 18),(R (R Z5709 u36 36) u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2095,Z6829,Z2095,Z2095⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4949 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1321,(R Z6012 u108 108),Z1321,Z1321⟩,⟨Z2352,(R Z7107 u74 74),Z2352,Z2352⟩,Z3321⟩,⟨⟨(R u15 Z531 15),(R Z5154 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1521 u22 22),Z6336,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2538 113),(R Z7442 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3620⟩,⟨⟨Z721,(R (R (R Z5352 u22 22) u86 86) u96 96),Z721,Z721⟩,⟨Z1815,Z6615,Z1815,Z1815⟩,⟨Z2859,(R Z7731 u116 116),Z2859,Z2859⟩,Z3811⟩⟩,⟨⟨⟨Z141,(R Z4598 u38 38),Z141,Z141⟩,⟨Z1075,(R Z5765 u36 36),Z1075,Z1075⟩,⟨(R u106 Z2170 106),(R (R Z6881 u116 116) u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3201⟩,⟨⟨(R u15 Z315 15),(R Z5020 u36 36),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1390,(R Z6084 u108 108),Z1390,Z1390⟩,⟨(R u106 Z2385 106),(R Z7127 u74 74),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3395⟩,⟨⟨Z579,(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6460,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z7626 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3670⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5382 u22 22) u38 38) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R Z6655 u108 108),Z1897,Z1897⟩,(R u113 Z2952 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4152 u36 36),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z5534 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6703 u116 116) u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u124 (R u106 Z3007 106) 124)⟩,⟨⟨(R Z192 u84 84),(R Z4868 u38 38),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1241,(R Z5811 u38 38),Z1241,Z1241⟩,⟨(R Z2240 u108 108),(R Z6987 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3251 127)⟩,⟨⟨Z390,(R (R Z5075 u22 22) u86 86),Z390,Z390⟩,⟨Z1452,(R Z6155 u74 74),Z1452,Z1452⟩,⟨Z2465,Z7335,Z2465,Z2465⟩,Z3495⟩,⟨⟨(R u79 Z645 79),(R (R Z5273 u36 36) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6543 u104 104),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),(R (R Z7670 u104 104) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4262 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z925,(R Z5556 u38 38),Z925,Z925⟩,⟨(R Z2027 u104 104),(R Z6772 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u124 (R Z3119 u116 116) 124)⟩,⟨⟨(R u65 Z237 65),(R (R Z4926 u84 84) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1296 18),(R Z5959 u74 74),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2328,(R Z7057 u74 74),Z2328,Z2328⟩,(R u63 Z3273 63)⟩,⟨⟨Z471,(R Z5127 u96 96),Z471,Z471⟩,⟨Z1499,Z6272,Z1499,Z1499⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z7389 u108 108) u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3591⟩,⟨⟨Z691,(R (R (R Z5330 u22 22) u36 36) u86 86),Z691,Z691⟩,⟨(R Z1788 u36 36),Z6588,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2824 63),(R (R Z7713 u104 104) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4380 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z986 18),(R (R Z5717 u38 38) u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2105 u42 42),(R Z6834 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3164 127)⟩,⟨⟨Z286,(R Z4980 u96 96),Z286,Z286⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z6023 u118 118),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z7113 u74 74) u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3326⟩,⟨⟨(R u79 Z545 79),(R Z5160 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1536,Z6412,Z1536,Z1536⟩,⟨(R u49 Z2543 49),(R Z7571 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3637⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6623 u118 118),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2884 u24 24),(R Z7748 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3817⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4694,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1153 u24 24),(R Z5776 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z6894 u74 74) u104 104),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,Z3216⟩,⟨⟨(R u79 Z331 79),(R Z5026 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1396,(R Z6095 u118 118),Z1396,Z1396⟩,⟨Z2389,(R Z7151 u74 74),Z2389,Z2389⟩,Z3418⟩,⟨⟨Z588,(R (R (R Z5204 u22 22) u84 84) u86 86),Z588,Z588⟩,⟨(R Z1628 u24 24),(R Z6474 u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R Z7640 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3689⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5387 u22 22) u38 38) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1905,(R Z6664 u116 116),Z1905,Z1905⟩,(R u113 Z2958 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4198 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R Z5539 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6711 u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u127 (R u124 Z3045 124) 127)⟩,⟨⟨(R u1 Z199 1),Z4877,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1262,Z5825,Z1262,Z1262⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6994 u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5079 u22 22) u38 38) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1471,(R (R Z6163 u74 74) u118 118),Z1471,Z1471⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7340 u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3517⟩,⟨⟨(R u79 Z656 79),(R (R Z5280 u38 38) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1753 106),Z6556,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2745 113),(R (R Z7679 u108 108) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4274 u22 22) u36 36) u86 86),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z960,Z5581,Z960,Z960⟩,⟨Z2040,Z6782,Z2040,Z2040⟩,(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩,⟨⟨Z247,(R Z4933 u84 84),Z247,Z247⟩,⟨(R u18 Z1302 18),Z5984,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2339,(R Z7070 u74 74),Z2339,Z2339⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5139 u38 38) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1504,(R Z6284 u116 116),Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z7423,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3602⟩,⟨⟨Z706,(R (R Z5336 u22 22) u86 86),Z706,Z706⟩,⟨Z1797,(R Z6596 u118 118),Z1797,Z1797⟩,⟨(R u127 Z2840 127),(R Z7717 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4510,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5753 u36 36) u38 38),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2112 106),Z6838,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3177⟩,⟨⟨Z295,(R (R Z5003 u38 38) u96 96),Z295,Z295⟩,⟨Z1366,Z6052,Z1366,Z1366⟩,⟨Z2377,(R Z7118 u74 74),Z2377,Z2377⟩,Z3357⟩,⟨⟨(R u79 Z556 79),Z5179,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1549 u96 96),(R Z6424 u104 104),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2547 49),Z7584,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3644⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z6635 u104 104) u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2921 49),(R (R Z7752 u104 104) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3830⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4774 u36 36) u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1159 88),(R Z5785 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2191,(R Z6925 u104 104),Z2191,Z2191⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z341 79),Z5044,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1402,(R Z6120 u74 74),Z1402,Z1402⟩,⟨(R u106 Z2393 106),(R (R Z7157 u74 74) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3452⟩,⟨⟨Z599,(R (R Z5224 u84 84) u96 96),Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7647 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3694⟩,⟨⟨Z758,(R (R Z5405 u22 22) u86 86),Z758,Z758⟩,⟨Z1912,(R Z6676 u108 108),Z1912,Z1912⟩,(R (R Z2989 u42 42) u60 60),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4216 u36 36) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z879 18),(R Z5545 u36 36),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1983,(R Z6724 u104 104),Z1983,Z1983⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z211 1),(R Z4910 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1283,Z5857,Z1283,Z1283⟩,⟨Z2300,(R Z7018 u104 104),Z2300,Z2300⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z5084 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1482,Z6236,Z1482,Z1482⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7348 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3536⟩,⟨⟨(R u79 Z660 79),(R Z5288 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1758 106),Z6567,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7690 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3746⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4282 u22 22) u86 86),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z967 u84 84),(R (R Z5654 u38 38) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6818,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3136 63)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4942 u22 22) u36 36) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1307,Z6000,Z1307,Z1307⟩,⟨Z2345,(R (R Z7100 u74 74) u104 104),Z2345,Z2345⟩,Z3317⟩,⟨⟨(R u15 Z518 15),(R Z5149 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1512,Z6312,Z1512,Z1512⟩,⟨(R u113 Z2532 113),(R Z7431 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616⟩,⟨⟨Z717,(R (R (R Z5342 u22 22) u36 36) u86 86),Z717,Z717⟩,⟨Z1809,(R Z6604 u104 104),Z1809,Z1809⟩,⟨(R u127 Z2849 127),(R Z7727 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4570 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,(R (R Z5758 u36 36) u38 38),Z1064,Z1064⟩,⟨Z2128,(R (R Z6866 u104 104) u116 116),Z2128,Z2128⟩,Z3194⟩,⟨⟨(R Z299 u86 86),(R Z5015 u36 36),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1376,(R Z6075 u104 104),Z1376,Z1376⟩,⟨(R u106 Z2381 106),(R Z7122 u74 74),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3375⟩,⟨⟨Z567,(R (R (R Z5195 u22 22) u84 84) u86 86),Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6440 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7590 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3661⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),(R (R Z6643 u104 104) u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2940 113),(R (R (R Z7824 u104 104) u108 108) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩⟩,⟨⟨⟨Z178,(R (R Z4795 u22 22) u86 86),Z178,Z178⟩,⟨(R u88 Z1218 88),(R Z5792 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2210,Z6972,Z2210,Z2210⟩,(R Z3229 u118 118)⟩,⟨⟨Z353,Z5053,Z353,Z353⟩,⟨Z1411,(R Z6136 u74 74),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7295,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3463⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z5236 u84 84) u96 96),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6518,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),(R Z7653 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3703⟩,⟨⟨(R u15 Z762 15),(R (R Z5412 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R (R Z6684 u108 108) u118 118),Z1919,Z1919⟩,(R u124 (R u106 Z2994 106) 124),(R (R Z4058 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4127 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z767 15),Z5531,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1957,(R Z6696 u118 118),Z1957,Z1957⟩,(R u124 Z3004 124)⟩,⟨⟨Z189,(R Z4864 u36 36),Z189,Z189⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5806 u38 38),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2236 u108 108),(R Z6979 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨Z380,(R Z5072 u84 84),Z380,Z380⟩,⟨(R u124 Z1436 124),(R Z6147 u74 74),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7332,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3489⟩,⟨⟨(R u15 Z622 15),(R (R Z5269 u36 36) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6536,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z7664 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4250 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z5551 u38 38),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2019,(R Z6747 u74 74),Z2019,Z2019⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z226 65),Z4920,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1290 18),(R Z5934 u108 108),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2321,(R Z7031 u116 116),Z2321,Z2321⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z450 65),(R Z5105 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1495,Z6260,Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R (R Z7378 u104 104) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3578⟩,⟨⟨Z688,(R (R Z5327 u22 22) u86 86),Z688,Z688⟩,⟨Z1785,Z6580,Z1785,Z1785⟩,⟨(R u63 Z2811 63),(R Z7705 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3759⟩⟩,⟨⟨⟨Z88,(R (R Z4302 u22 22) u86 86),Z88,Z88⟩,⟨Z980,(R (R Z5713 u36 36) u96 96),Z980,Z980⟩,⟨Z2096,Z6830,Z2096,Z2096⟩,(R u127 Z3154 127)⟩,⟨⟨Z275,(R Z4968 u96 96),Z275,Z275⟩,⟨Z1327,Z6016,Z1327,Z1327⟩,⟨Z2358,(R Z7108 u74 74),Z2358,Z2358⟩,Z3322⟩,⟨⟨(R u79 Z539 79),(R Z5156 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1525 u22 22),(R Z6339 u116 116),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2540 113),(R Z7446 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3632⟩,⟨⟨(R Z722 u74 74),(R (R (R Z5354 u22 22) u38 38) u86 86),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1817,Z6616,Z1817,Z1817⟩,⟨Z2871,(R Z7732 u118 118),Z2871,Z2871⟩,Z3813⟩⟩,⟨⟨⟨Z152,Z4634,Z152,Z152⟩,⟨Z1129,(R Z5767 u36 36),Z1129,Z1129⟩,⟨(R u106 Z2179 106),(R Z6882 u116 116),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3203⟩,⟨⟨(R u15 Z318 15),(R Z5021 u38 38),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1392,Z6088,Z1392,Z1392⟩,⟨(R u106 Z2386 106),(R (R Z7130 u74 74) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3397⟩,⟨⟨Z580,(R (R (R Z5200 u22 22) u84 84) u86 86),Z580,Z580⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6462,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z7635,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3680⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5384 u22 22) u38 38) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,(R Z6656 u108 108),Z1899,Z1899⟩,(R u113 Z2953 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4186,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z788 79),(R Z5536 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6704 u116 116) u118 118),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u106 Z3010 106)⟩,⟨⟨(R Z193 u84 84),(R Z4870 u38 38),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1242,(R Z5813 u38 38),Z1242,Z1242⟩,⟨Z2241,Z6988,Z2241,Z2241⟩,(R u127 Z3252 127)⟩,⟨⟨(R u88 Z391 88),(R (R Z5076 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1464,(R Z6156 u74 74),Z1464,Z1464⟩,⟨Z2477,(R Z7336 u104 104),Z2477,Z2477⟩,Z3496⟩,⟨⟨(R u79 Z646 79),(R (R Z5274 u36 36) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6548,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2739 113),(R (R Z7671 u104 104) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4266 u22 22) u86 86),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z939 u17 17),Z5560,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2028 u104 104),Z6775,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u124 (R Z3120 u108 108) 124)⟩,⟨⟨(R u65 Z238 65),(R (R Z4927 u36 36) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1297 18),(R Z5960 u74 74),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2329,(R (R Z7061 u74 74) u104 104),Z2329,Z2329⟩,(R u63 Z3274 63)⟩,⟨⟨Z480,(R Z5129 u38 38),Z480,Z480⟩,⟨Z1500,(R Z6276 u108 108),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z7392 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3595⟩,⟨⟨Z694,(R (R (R Z5331 u22 22) u38 38) u86 86),Z694,Z694⟩,⟨(R Z1789 u36 36),(R Z6591 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7714 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4384 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z990,(R (R Z5719 u38 38) u96 96),Z990,Z990⟩,⟨(R Z2107 u42 42),Z6835,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3165 127)⟩,⟨⟨Z288,Z4987,Z288,Z288⟩,⟨Z1341,Z6027,Z1341,Z1341⟩,⟨(R Z2372 u38 38),(R (R Z7115 u74 74) u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3328⟩,⟨⟨(R u79 Z550 79),(R Z5161 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1545,Z6416,Z1545,Z1545⟩,⟨(R u49 Z2544 49),(R Z7573 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3639⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6627,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z7749 u104 104) u108 108),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4696,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1154 u24 24),(R Z5779 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6900 u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,Z3219⟩,⟨⟨(R u79 Z334 79),Z5030,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1397,Z6099,Z1397,Z1397⟩,⟨Z2390,(R (R Z7154 u74 74) u104 104),Z2390,Z2390⟩,Z3420⟩,⟨⟨Z589,(R (R (R Z5205 u22 22) u84 84) u86 86),Z589,Z589⟩,⟨Z1629,(R Z6476 u108 108),Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z7641 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3690⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5389 u22 22) u38 38) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1906,(R Z6668 u118 118),Z1906,Z1906⟩,Z2965,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4202 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5541 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z6712 u118 118),Z1977,Z1977⟩,(R u127 (R u124 Z3049 124) 127)⟩,⟨⟨(R u1 Z200 1),Z4890,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,Z5828,Z1273,Z1273⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z7002 u104 104),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,(R u127 Z3256 127)⟩,⟨⟨Z406,(R (R Z5080 u22 22) u86 86),Z406,Z406⟩,⟨Z1478,(R (R Z6164 u74 74) u118 118),Z1478,Z1478⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7341 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3521⟩,⟨⟨(R u79 Z657 79),(R (R Z5281 u38 38) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1755 106),(R Z6560 u116 116),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2750 u118 118),(R (R Z7680 u108 108) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4276 u22 22) u36 36) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5583,Z961,Z961⟩,⟨Z2050,(R Z6786 u104 104),Z2050,Z2050⟩,Z3124⟩,⟨⟨Z249,(R Z4936 u84 84),Z249,Z249⟩,⟨(R u18 Z1303 18),Z5988,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2342,(R Z7071 u74 74),Z2342,Z2342⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R Z484 u42 42),(R Z5144 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1506,(R Z6288 u118 118),Z1506,Z1506⟩,⟨(R u113 Z2529 113),Z7424,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613⟩,⟨⟨Z707,(R (R Z5337 u22 22) u86 86),Z707,Z707⟩,⟨Z1798,Z6599,Z1798,Z1798⟩,⟨(R u127 Z2841 127),Z7719,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4516 u36 36) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5755 u36 36) u38 38),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2113 106),(R Z6841 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3182⟩,⟨⟨(R Z296 u86 86),(R Z5008 u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1369,Z6054,Z1369,Z1369⟩,⟨Z2378,(R Z7119 u74 74),Z2378,Z2378⟩,Z3359⟩,⟨⟨(R u79 Z557 79),Z5183,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6428,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7585 u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3645⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R Z6636 u104 104) u108 108),Z1871,Z1871⟩,⟨(R u49 Z2926 49),(R Z7753 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3831⟩⟩,⟨⟨⟨Z172,(R (R Z4785 u22 22) u86 86),Z172,Z172⟩,⟨(R u88 Z1161 88),(R Z5787 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2197,(R Z6929 u116 116),Z2197,Z2197⟩,Z3226⟩,⟨⟨(R u79 Z343 79),Z5047,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1405,(R Z6127 u74 74),Z1405,Z1405⟩,⟨Z2398,(R (R Z7166 u74 74) u108 108),Z2398,Z2398⟩,Z3456⟩,⟨⟨Z608,(R (R Z5225 u36 36) u84 84),Z608,Z608⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6500,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),(R Z7649 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3697⟩,⟨⟨(R u15 Z759 15),(R (R Z5408 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,(R (R Z6679 u108 108) u116 116),Z1913,Z1913⟩,(R Z2990 u42 42),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4218 u38 38) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z5546 u36 36),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z2001,(R Z6728 u116 116),Z2001,Z2001⟩,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z212 1),(R Z4911 u36 36),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1285,Z5861,Z1285,Z1285⟩,⟨Z2313,(R (R Z7019 u104 104) u116 116),Z2313,Z2313⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5085 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,Z6244,Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z7349,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3542⟩,⟨⟨Z669,(R Z5299 u84 84),Z669,Z669⟩,⟨Z1761,Z6568,Z1761,Z1761⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7694 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4290 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5668 u36 36),Z969,Z969⟩,⟨(R Z2055 u36 36),(R Z6822 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4943 u22 22) u38 38) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u18 Z1308 18),(R Z6003 u104 104),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2347,(R (R Z7102 u74 74) u108 108),Z2347,Z2347⟩,Z3318⟩,⟨⟨(R u15 Z519 15),(R Z5151 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1513,Z6316,Z1513,Z1513⟩,⟨(R u113 Z2533 113),(R Z7432 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3617⟩,⟨⟨(R Z718 u74 74),(R (R (R Z5343 u22 22) u38 38) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1812,Z6608,Z1812,Z1812⟩,⟨(R u127 Z2850 127),(R Z7728 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4572 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z5762 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,(R (R Z6867 u104 104) u118 118),Z2135,Z2135⟩,Z3195⟩,⟨⟨(R u15 Z305 15),(R Z5016 u36 36),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1381,Z6079,Z1381,Z1381⟩,⟨Z2382,(R Z7124 u74 74),Z2382,Z2382⟩,Z3376⟩,⟨⟨Z568,(R (R (R Z5196 u22 22) u84 84) u86 86),Z568,Z568⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z7615 u104 104) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3663⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5378 u22 22) u36 36) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),(R (R Z6644 u104 104) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2943 113),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3848⟩⟩,⟨⟨⟨Z180,(R (R Z4796 u22 22) u86 86),Z180,Z180⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5793 u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2211,Z6973,Z2211,Z2211⟩,(R u63 Z3234 63)⟩,⟨⟨Z360,(R (R (R Z5057 u22 22) u84 84) u86 86),Z360,Z360⟩,⟨(R Z1418 u60 60),(R Z6139 u74 74),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7296,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3464⟩,⟨⟨(R Z616 u108 108),(R (R Z5249 u38 38) u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6521 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z7655 u108 108),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3704⟩,⟨⟨(R u15 Z763 15),(R (R Z5416 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,(R Z6687 u108 108),Z1920,Z1920⟩,(R u124 Z2995 124),(R (R Z4060 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23144 ok23144)
