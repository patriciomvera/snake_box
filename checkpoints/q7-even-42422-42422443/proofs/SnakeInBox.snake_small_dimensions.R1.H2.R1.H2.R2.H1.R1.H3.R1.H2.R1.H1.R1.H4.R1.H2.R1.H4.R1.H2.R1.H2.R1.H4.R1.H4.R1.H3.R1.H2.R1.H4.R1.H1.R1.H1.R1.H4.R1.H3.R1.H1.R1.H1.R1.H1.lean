import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s33880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 765693303332306964) (lf 57349)) (node (lf 6509830173) (lf 981886984287633466) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 13825065000) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194287) (lf 1004423673115541524) (lf 16175194287) (lf 16175194287))) (node (node (lf 9740061028098951421956) (lf 3539303) (lf 97860561813540) (lf 9740061028098951421956)) (node (lf 58827831894059) (lf 9297843639466133225488) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810581) (lf 1135043453861691436) (lf 1810581) (lf 1810581)) (node (lf 16712130791) (lf 1099000915765919782) (lf 16712130791) (lf 16712130791))) (node (node (lf 82814444134824463330082835) (lf 1008895936393117712) (lf 891803992932794406) (lf 82814444134824463330082835)) (node (lf 134152768102548) (lf 1080947480969183256) (lf 134152768102548) (lf 134152768102548)) (node (lf 121510733389981) (lf 1135019268766662714) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056887) (lf 1004418178778546244) (lf 1056887) (lf 1056887))) (node (node (lf 12416393365) (lf 119859854393384) (lf 1044942872669356092) (lf 12416393365)) (node (lf 68723839311931) (lf 1135006072613863452) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845)) (node (lf 3457291) (lf 765686706262540296) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1138823) (lf 3342663) (lf 9002812830075578630164) (lf 1138823)) (node (lf 8265006124671490523280) (lf 1135012670153392192) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120960038027460) (lf 1117015860944044072) (lf 120960038027460) (lf 120960038027460)) (node (lf 1990771) (lf 14965768228) (lf 1990771) (lf 1990771))) (node (node (lf 1269899) (lf 3441009) (lf 120952453562404) (lf 1269899)) (node (lf 61026049810447) (lf 7084369458605781860368) (lf 61026049810447) (lf 61026049810447)) (node (lf 16577650887) (lf 12886376512) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710125199416) (lf 93465736896554) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1243008891927830532) (lf 878304192119652376) (lf 909820588183748650) (lf 1243008891927830532)) (node (lf 9076653869361651925142) (lf 9150422813661565763608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 14362968150) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 1004423676470984774) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 13691805740) (lf 909834884116725828) (lf 12550627475)) (node (lf 1564855) (lf 138548935098396) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1004393985495842824) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 8117315064743311228936) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122437) (lf 3293523) (lf 1098959680723976212) (lf 1122437)) (node (lf 56628540153895) (lf 16912769148) (lf 56628540153895) (lf 56628540153895)) (node (lf 7584096335) (lf 12214255660) (lf 7584096335) (lf 7584096335)) (node (lf 16846315699) (lf 127558314950692) (lf 16846315699) (lf 16846315699))) (node (node (lf 918820095555354756) (lf 3506553) (lf 1044946171204288548) (lf 918820095555354756)) (node (lf 16174817425) (lf 1080976070419546128) (lf 16174817425) (lf 16174817425)) (node (lf 51133398278219) (lf 1135020367875637326) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 882810542673657912) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 878304192388087836) (lf 97863783120946) (lf 3691192343)) (node (lf 101717107974297) (lf 1080976070956417048) (lf 101717107974297) (lf 101717107974297)) (node (lf 843843) (lf 138552827412566) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 1099000918181838922) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345243) (lf 13087653934) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 360488) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 945830694914506760) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309863) (lf 7305739390291907379208) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 828753594659684388) (lf 11208351879)) (node (lf 31338833174565) (lf 1008926176385433690) (lf 31338833174565) (lf 31338833174565)) (node (lf 16309215443) (lf 13825065004) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 882796792805621798) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706443) (lf 878285499884830736) (lf 8560054953404329705510) (lf 13892706443)) (node (lf 102816485367955) (lf 819738698689347608) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 138550679928886) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 115455096930364) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143619751945) (lf 1134996726765027356) (lf 8117450199120411656248) (lf 18143619751945)) (node (lf 33539064422427) (lf 1008892084880736284) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990851) (lf 1008923977966157910) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 1099005860212703327) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 112163273752630) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 12214255656) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408036) (lf 747678908379611156) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 8560172030501967134728) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 990873288056274964) (lf 548869)) (node (lf 4362346513) (lf 1116994973108994106) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 16107044904) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 1098983322371915796) (lf 16040911023) (lf 16040911023))) (node (node (lf 684626317392527492) (lf 3309929) (lf 101159096746020) (lf 684626317392527492)) (node (lf 1053944579064422562) (lf 79167790317584) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482309) (lf 105564793733166) (lf 16443482309) (lf 16443482309)) (node (lf 16577880247) (lf 882798991828877354) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 9003056034351061729318) (lf 14161191059)) (node (lf 65424633258023) (lf 864790094702706712) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101304989) (lf 119859653066816) (lf 15101304989) (lf 15101304989)) (node (lf 1007711) (lf 1044957722250641476) (lf 1007711) (lf 1007711))) (node (node (lf 12416393353) (lf 138549404860456) (lf 990902974870536252) (lf 12416393353)) (node (lf 35738221912093) (lf 9150422815860589019164) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986815079) (lf 12818571300) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 891787497707962376) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3260747) (lf 7748461254658811691028) (lf 1204363)) (node (lf 417827) (lf 13825064995) (lf 417827) (lf 417827)) (node (lf 5302214671) (lf 864786790262095916) (lf 5302214671) (lf 5302214671)) (node (lf 7852679219) (lf 108864469516324) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 3539313) (lf 891820483057057828) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 105562780467216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843415) (lf 13825900622) (lf 1843415) (lf 1843415)) (node (lf 16712114409) (lf 1004403883919212594) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537312403) (lf 981891931351760920) (lf 8560172049193664806954) (lf 10537312403)) (node (lf 35737953558569) (lf 8265006119719660945432) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 16644669560) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 1098987168514957382) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 117660831105068) (lf 1098986069003436100) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 8043708243428550230044) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 860288693024784392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 6789167505832317108232) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1613957) (lf 3490135) (lf 8117459186528457113620) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 123158993854560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 184725470445646) (lf 1116992771199516716) (lf 184725470445646) (lf 184725470445646)) (node (lf 68727597867109) (lf 134153237332004) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 112160656195716) (lf 3375485) (lf 115455969345572) (lf 112160656195716)) (node (lf 131954281660560) (lf 9150593946049359642640) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357895706) (lf 105565330604086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 1004418177973239864) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 112163273539612) (lf 9002920932959310135346) (lf 10268893319)) (node (lf 136901614297241) (lf 9150512885654113337368) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 138553095848026) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 115455969452114) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489084564) (lf 100067639058486) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 123151745122344) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1044940126038065160) (lf 7449976939) (lf 7449976939)) (node (lf 3522857) (lf 8560117987306438590472) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 990883183660941348) (lf 13356032135)) (node (lf 57728185999399) (lf 1080987066810892384) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 16107044908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 945860936248999974) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 89619861700624) (lf 9002812839971183280166) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 927825091356852248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605853) (lf 9298276005921082507318) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 122610311200828) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345598984) (lf 107214061027368) (lf 8560181064089500958776) (lf 10330428900450345598984)) (node (lf 94905178124558541550600218) (lf 837755296490553372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 1135030265090900064) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 666607514057605128) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 1008906383028650038) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 1080963973643681832) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590572) (lf 1004400583371014164) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522871) (lf 891787500258377736) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 747678906030800916) (lf 155659)) (node (lf 10805813393) (lf 112163072270400) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 123158993305640) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211053) (lf 122606686879780) (lf 7584211053) (lf 7584211053))) (node (node (lf 83572548509828) (lf 3244397) (lf 990893079265738788) (lf 83572548509828)) (node (lf 33538124898341) (lf 1008885487810969616) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098999269451923604) (lf 131953073193006) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9150697582724241866934) (lf 909832139498405930) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 89620398538776) (lf 7231952432688632627242) (lf 14161240211)) (node (lf 101717107957927) (lf 100065759117336) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353229) (lf 138551351017536) (lf 16980353229) (lf 16980353229)) (node (lf 115457138689183988937637950) (lf 1098986074036666436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 107214597963820) (lf 1044950569250865212) (lf 3959660571)) (node (lf 11658900736126696767532) (lf 9150449837458353291292) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7986798663) (lf 127558314950719) (lf 7986798663) (lf 7986798663)) (node (lf 3277077) (lf 1044909887320260616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 9002839851673342902292) (lf 7158066364012550996100)) (node (lf 24741763391493) (lf 14631329882) (lf 24741763391493) (lf 24741763391493)) (node (lf 43435743043599) (lf 102266661453868) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 122609103093796) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279627) (lf 3277173) (lf 1098986069003108388) (lf 10537279627)) (node (lf 16040452267) (lf 113259361976336) (lf 16040452267) (lf 16040452267)) (node (lf 15101255833) (lf 16107602032) (lf 15101255833) (lf 15101255833)) (node (lf 141303956185273) (lf 1004411580500721714) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516071190661) (lf 89620666974236) (lf 909820590465564714) (lf 99516071190661)) (node (lf 66524279136297) (lf 13691453464) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 123159127523406) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 990902975072010314) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237069845) (lf 131952334995500) (lf 8117513259410799607882) (lf 51129237069845)) (node (lf 12953526433) (lf 9150593952646429409308) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860044900) (lf 122604673794056) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 7453250292487068925960) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 8117513229723985657876) (lf 4764803079)) (node (lf 127005875364007) (lf 138552156905596) (lf 127005875364007) (lf 127005875364007)) (node (lf 184725470445584) (lf 1008908577555300396) (lf 184725470445584) (lf 184725470445584)) (node (lf 1675405039932162148) (lf 1004396186532397094) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5301723147) (lf 3539325) (lf 127550597431332) (lf 5301723147)) (node (lf 11289668611578869858322) (lf 7084252369413516525592) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139035) (lf 8855301946572114755638) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 1098983324787834936) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 981874339434151964) (lf 882806686598266936) (lf 14429642899)) (node (lf 136902151184537) (lf 8855446045267516456984) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876131) (lf 136355548954736) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 1099000918718709842) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 117659825102934) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 11677319208) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 122604674187272) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 891787497708158984) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293831) (lf 3162467) (lf 828755793682972708) (lf 22541129293831)) (node (lf 57727112224777) (lf 684626310882066448) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728661) (lf 138552156323884) (lf 1728661) (lf 1728661)) (node (lf 16443547829) (lf 1044940128051331110) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956873) (lf 819744752043212816) (lf 828753598149492774) (lf 9731956873)) (node (lf 134702591025331) (lf 1134990677302902808) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839492374438441861148) (lf 9150449853951027707962) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245789) (lf 7248535612) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101715094462601) (lf 102265520603176) (lf 945857084065988664) (lf 101715094462601)) (node (lf 138001260044443) (lf 1008892084880769052) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 9150666037728258162766) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 7231790284410349322248) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 12483584058) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 12885426216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 81370236289044) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 945830695786921992) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 765693304540315668) (lf 1138821)) (node (lf 12953329817) (lf 981890282822516800) (lf 12953329817) (lf 12953329817)) (node (lf 8634058124478159274122) (lf 1080977167783411752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 122607492284452) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033385995) (lf 3211631) (lf 107756703416356) (lf 5033385995)) (node (lf 1351139265865949220) (lf 1134986279256424464) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 12617996332616565440534) (lf 1135007173736103990) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 113643749955258445950943288) (lf 990896932791222314) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944596496403) (lf 98966986489880) (lf 8560118005998136262698) (lf 15944596496403)) (node (lf 135802102669479) (lf 8855256894083166552088) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 9150512907644345892928) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 1004413780866187334) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 107215269134380) (lf 127550597431356) (lf 10537361555)) (node (lf 516151) (lf 119857237147676) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 105012487553032) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 6789149491433807593480) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 945837291111677972) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 16107462768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 999912930287337614) (lf 123157382692908) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 120959097602084) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758505093) (lf 3375481) (lf 1044943972181000228) (lf 13758505093)) (node (lf 8781505959233624260750) (lf 136349106503696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2039961) (lf 119860459110490) (lf 2039961) (lf 2039961)) (node (lf 8389615731) (lf 1098983324385181746) (lf 8389615731) (lf 8389615731))) (node (node (lf 12147990677) (lf 98966986522652) (lf 1044928579286925354) (lf 12147990677)) (node (lf 66524816023577) (lf 131951596797976) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 119861129461846) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 111063493083210) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875818004) (lf 138549404860460) (lf 1098993765584830546) (lf 10478164982626875818004)) (node (lf 565315) (lf 12079956008) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 1004411577682149384) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 801715504489578504) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3195229) (lf 1044916484659019796) (lf 9597689991)) (node (lf 1035927981531652258) (lf 1135020366734786638) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12470404365078690807826) (lf 112163071459372) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114419) (lf 1004403883113906214) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956871) (lf 3441023) (lf 765703200144965670) (lf 9731956871)) (node (lf 92487031319406406267060242) (lf 9150287705672744402968) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956933029675210) (lf 113261912113206) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 107758515421244) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 1080953531236483100) (lf 990893079265771576) (lf 7896026202252887867526)) (node (lf 1116998273120780440) (lf 85764860084252) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892515) (lf 1008919579919646798) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 122610311331932) (lf 17248952513) (lf 17248952513))) (node (node (lf 778263) (lf 138550546030716) (lf 778263) (lf 778263)) (node (lf 1026932878448541828) (lf 1474600) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772246187) (lf 105013292859412) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 1044909887320457224) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9739988966106397196292) (lf 3309923) (lf 909820588183601188) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7600743184681767469072) (lf 1400875) (lf 1400875)) (node (lf 14161584277) (lf 1008926169741606956) (lf 14161584277) (lf 14161584277)) (node (lf 8121147447) (lf 91266713640998) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 13087408144) (lf 1044926379994873894) (lf 1812111379)) (node (lf 134152768102578) (lf 10200907800) (lf 134152768102578) (lf 134152768102578)) (node (lf 14832853197) (lf 123157785346106) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975708) (lf 909834883244310596) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 101715631349909) (lf 1597480) (lf 1044936275868319800) (lf 101715631349909)) (node (lf 1126004372998013082) (lf 864790094971142172) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564517) (lf 9150593986731289870426) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 8559955857719852957704) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 927843788759089210) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1080969471201902632) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 891794096455729172) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3277117) (lf 1044909887589253128) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 828743699055018004) (lf 90117)) (node (lf 2214797329) (lf 981891933633462330) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 14362001448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1044957719029415956) (lf 16040943823) (lf 16040943823))) (node (node (lf 84122371432583) (lf 3178857) (lf 909824986230177828) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 7084252365015470014480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2007237) (lf 819754099905314862) (lf 2007237) (lf 2007237)) (node (lf 16712130775) (lf 1004400584847409194) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 909818391442309158) (lf 10134659219)) (node (lf 1499191) (lf 1116976278525018136) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 13691781184) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 990899676537126980) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349897) (lf 123156241842216) (lf 107759387836476) (lf 101715631349897)) (node (lf 33539064438813) (lf 7084387479601361141788) (lf 33539064438813) (lf 33539064438813)) (node (lf 134155989721284) (lf 9298276029010826690656) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375377) (lf 828737101985251336) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1204359) (lf 3162443) (lf 828743699323617300) (lf 1204359)) (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1135030259721961512) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 107764957872164) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400971) (lf 3457393) (lf 127550328635428) (lf 1400971)) (node (lf 61026049777679) (lf 100065222246416) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 112163072409664) (lf 14430036119) (lf 14430036119)) (node (lf 136905775554793) (lf 122606955888682) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321931657363) (lf 13087473688) (lf 990885382684377130) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 105563317338136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 14631403610) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 1044957722384859206) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 113260637044780) (lf 8560235113882099269700) (lf 14698111123)) (node (lf 1564847) (lf 981896879422521372) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 860280996443275272) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 8560036922513145774088) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 8117450179329202356244) (lf 10000343173)) (node (lf 30239724199943) (lf 16913031292) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510206993) (lf 927841584031383596) (lf 6510206993) (lf 6510206993)) (node (lf 16309182643) (lf 12818677796) (lf 16309182643) (lf 16309182643))) (node (node (lf 112159850840196) (lf 3539321) (lf 111057922768932) (lf 112159850840196)) (node (lf 12886327440) (lf 7896134284241535614992) (lf 12886327440) (lf 12886327440)) (node (lf 67626206978131) (lf 1008926175378800730) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599027) (lf 1004410481391730744) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 864780749122306076) (lf 1098976173398392882) (lf 5838675991)) (node (lf 136901614297269) (lf 1135019266484961304) (lf 136901614297269) (lf 136901614297269)) (node (lf 843811) (lf 123159932829786) (lf 843811) (lf 843811)) (node (lf 8657969249) (lf 990907373118521426) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805813397) (lf 112163273687086) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 13690568744) (lf 1630403) (lf 1630403)) (node (lf 136355549880550) (lf 1004418174752014344) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375401) (lf 7453313342881852227592) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 91263491948580) (lf 13355835527)) (node (lf 22542605918217) (lf 1080983768276009050) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 14362001452) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 1004410480183771174) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 765703203366191142) (lf 11745222791)) (node (lf 133603213615283) (lf 864774695634141208) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810525) (lf 1117004869988712502) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 122609640030268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31338296188949) (lf 1135014318951071772) (lf 8560172056890246201400) (lf 31338296188949)) (node (lf 67624059232299) (lf 1116978477548240924) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990819) (lf 1008926176989413466) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 1099005867393450088) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 927848737836482614) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 112162400288808) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110016824881924623630630956) (lf 1004393986301149204) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424567) (lf 882780301003620360) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 81371108507668) (lf 90119)) (node (lf 6509830161) (lf 1116999922454822970) (lf 6509830161) (lf 6509830161)) (node (lf 129207314784459) (lf 16643981352) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040714415) (lf 1098959680724262932) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174032212100) (lf 3342697) (lf 882806686598234148) (lf 79174032212100)) (node (lf 1053937981793255562) (lf 864770297587630096) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832672917) (lf 13691633710) (lf 14832672917) (lf 14832672917)) (node (lf 16577781975) (lf 1004410480452206634) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 801734196187250730) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 12080840728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218701) (lf 123158187999296) (lf 139103322218701) (lf 139103322218701)) (node (lf 974959) (lf 107764958199876) (lf 974959) (lf 974959))) (node (node (lf 6789122479188201341064) (lf 107214061027372) (lf 1044946171204288572) (lf 6789122479188201341064)) (node (lf 68723839311917) (lf 9297996768450533867548) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 122606687084582) (lf 7047274567) (lf 7047274567)) (node (lf 3424531) (lf 909801896485879816) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1335435) (lf 3293515) (lf 8117396136133673811988) (lf 1335435)) (node (lf 1368227) (lf 13825761358) (lf 1368227) (lf 1368227)) (node (lf 7449731143) (lf 11677319212) (lf 7449731143) (lf 7449731143)) (node (lf 7986896979) (lf 122608834625572) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476885643) (lf 3178869) (lf 909834881834975268) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 8265006115321614434320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2040023) (lf 14362771542) (lf 2040023) (lf 2040023)) (node (lf 136905641238713) (lf 122607492366386) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147925139) (lf 1008895936929988632) (lf 882798992701292586) (lf 12147925139)) (node (lf 35737953558553) (lf 8855301930079440338968) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 16913105020) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 1099000917913403462) (lf 1958111) (lf 1958111))) (node (node (lf 8043618171440365453450) (lf 119857706909740) (lf 990900776921169990) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 9298086840443081441308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1004403881100640264) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 765686707470549000) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3539287) (lf 9002902902068126203924) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 123158994116704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 184724396556304) (lf 864793387331960876) (lf 184724396556304) (lf 184724396556304)) (node (lf 13724936103172250681444) (lf 134148203995172) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1171471) (lf 3391869) (lf 1044956066809085988) (lf 1171471)) (node (lf 131954281660560) (lf 9150666003643397701648) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733439179) (lf 918839889314185270) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1004423675531460664) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 927831143905607708) (lf 9003001997752602951730) (lf 12282175639)) (node (lf 106115288703129) (lf 9298086838244058185752) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925349) (lf 131956428636256) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 122609640243282) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 102266662314042) (lf 270363) (lf 270363)) (node (lf 178127595151426) (lf 131948911886376) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742795) (lf 1044957718224109576) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 828737105475076104) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 1044926379994693668) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1135030262339436640) (lf 57727112241161) (lf 57727112241161)) (node (lf 1810643) (lf 16643981356) (lf 1810643) (lf 1810643)) (node (lf 16712114357) (lf 1004418176765280294) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187857) (lf 107212047745040) (lf 828753594928267302) (lf 1187857)) (node (lf 8929061900174174208146) (lf 1008889885857480728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725987057693) (lf 105565599039546) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 127550328922172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84122774184073) (lf 12080930856) (lf 891813888537444408) (lf 84122774184073)) (node (lf 102816351084699) (lf 10469343260) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 8265123242996786741326) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 6124985639985762959368) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 1080963977066709046) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 1116992771199516712) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314358828) (lf 828743701672427540) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326265) (lf 8117477194329896861704) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 7231871355800711905300) (lf 548883)) (node (lf 12953329821) (lf 112163273834560) (lf 12953329821) (lf 12953329821)) (node (lf 8043708269824413548682) (lf 131955086458920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211049) (lf 105014769303588) (lf 7584211049) (lf 7584211049))) (node (node (lf 1138699) (lf 3260781) (lf 1044936275599491108) (lf 1138699)) (node (lf 59926403964965) (lf 1080943082922639376) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761367) (lf 837769598329110582) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 909820589593149482) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 89620398571544) (lf 7305739408983605051434) (lf 14161436819)) (node (lf 101717107957911) (lf 918834389742698520) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832738461) (lf 927853686309896256) (lf 14832738461) (lf 14832738461)) (node (lf 2105595) (lf 1098986069003329604) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 102265520603180) (lf 115455969345596) (lf 6107144219)) (node (lf 1564735) (lf 9298023790048298139676) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 134155384815679) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 74774038741000) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3260753) (lf 882786895388966932) (lf 1089541)) (node (lf 10773348923201055662114) (lf 15033720928) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 131405532717255) (lf 105565196386348) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 115461539381284) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758505099) (lf 3309941) (lf 909835981346619428) (lf 13758505099)) (node (lf 11745419407) (lf 119856431841296) (lf 11745419407) (lf 11745419407)) (node (lf 16711868569) (lf 16644472952) (lf 16711868569) (lf 16711868569)) (node (lf 16712016057) (lf 1004413779524010034) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268876933) (lf 89620667007004) (lf 8117513241818613563434) (lf 10268876933)) (node (lf 66524279136281) (lf 113259898847256) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304993) (lf 131955220676686) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 1004423676739420234) (lf 2105473) (lf 2105473))) (node (node (lf 51129505521685) (lf 131954482479148) (lf 990902975944425546) (lf 51129505521685)) (node (lf 17248559289) (lf 9298239962830412316700) (lf 17248559289) (lf 17248559289)) (node (lf 13282160193960349040680) (lf 882810539452432392) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178789) (lf 8117333079141820743688) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 9002956945263654748180) (lf 2617368583)) (node (lf 127005338427527) (lf 981897979403911246) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728595) (lf 1116994970222805036) (lf 1728595) (lf 1728595)) (node (lf 1675407238955417700) (lf 860285396503117862) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5301723143) (lf 3359103) (lf 1099005860212703268) (lf 5301723143)) (node (lf 11289920815357227327522) (lf 85772107743256) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003407855819) (lf 9150449851752004452406) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 1098979471933562936) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 891813885987225656) (lf 12282159239)) (node (lf 864792845495992472) (lf 9150593950447406153752) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 138554572243056) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 1044956066809110620) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 119858848358490) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 100067638165544) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 1098983321566609416) (lf 16040943787) (lf 16040943787)) (node (lf 3408175) (lf 909801896486076424) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541666164741) (lf 3195235) (lf 93462515236900) (lf 22541666164741)) (node (lf 57728185999369) (lf 6715299469142098378768) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482323) (lf 981897974504865836) (lf 16443482323) (lf 16443482323)) (node (lf 9298276040563618513076) (lf 1044926379995160614) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187977) (lf 837759150552727568) (lf 9002839861568947552294) (lf 1187977)) (node (lf 134702322573461) (lf 98966247407640) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101305051) (lf 9298023806540972556346) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 134155384815676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893321) (lf 105564055535656) (lf 8560280143281303289912) (lf 10268893321)) (node (lf 855786745484361882) (lf 1116978477548273692) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693637) (lf 8265123247394833252438) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 7305577260705321746440) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 13087752250) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 112163071459368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960527) (lf 882810540257738772) (lf 7449960527) (lf 7449960527)) (node (lf 3473723) (lf 8560280116893024223240) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 8117333085738890510356) (lf 1204357)) (node (lf 12953329809) (lf 1008911880586788928) (lf 12953329809) (lf 12953329809)) (node (lf 13758980293) (lf 1117005965339246632) (lf 13758980293) (lf 13758980293)) (node (lf 16175194345) (lf 105015708942372) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 3285391) (lf 108856349261860) (lf 5033517067)) (node (lf 1433647) (lf 95667175669776) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 864793395116638266) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 1004423674591936554) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1243008891927830546) (lf 819744752580083736) (lf 828755797172748330) (lf 1243008891927830546)) (node (lf 100617327796375) (lf 9150404799263056248856) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 9150593972437638709312) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 945864779774967878) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 1335340) (lf 1099005860212703292) (lf 10537361547)) (node (lf 516143) (lf 123155772080156) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 74773166325768) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 747672308961034248) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 990873288056471572) (lf 2483200005)) (node (lf 1368103) (lf 16107044931) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 138550545711148) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 120952655151140) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603409) (lf 3408249) (lf 108858899480612) (lf 13758603409)) (node (lf 12953444497) (lf 138548129792016) (lf 12953444497) (lf 12953444497)) (node (lf 16711950489) (lf 123158993993824) (lf 16711950489) (lf 16711950489)) (node (lf 8389615723) (lf 1099000916571226162) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147925125) (lf 819744752848519196) (lf 9002839868166017318962) (lf 12147925125)) (node (lf 66524279021593) (lf 136349643374616) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 123159664394326) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 111057922941002) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 878301994572759086) (lf 1044956067077619804) (lf 85837127663781805736280084)) (node (lf 581699) (lf 100059182366760) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 909801897895477256) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 9002812823478508863496) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 9003056024455457079316) (lf 10134560903)) (node (lf 1035923583015338118) (lf 981902379597906006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512451469747699730) (lf 1008911876090232876) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641320629) (lf 105014501015590) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745239183) (lf 3506559) (lf 7231889380094826070054) (lf 11745239183)) (node (lf 102816619602099) (lf 9297861658262689251352) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191345281055680184474) (lf 123157516910646) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 122608700391484) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1253401) (lf 1080971123422527516) (lf 1044936275599523896) (lf 1253401)) (node (lf 1116998273120764056) (lf 864776894657396764) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1990891) (lf 1080977173957705806) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 1099000919389798492) (lf 17248821441) (lf 17248821441))) (node (node (lf 778255) (lf 837769597188259894) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 117659824472104) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 81370236092436) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162419) (lf 74774038937608) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3342691) (lf 990885382684229668) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 8264825971336519286800) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443400341) (lf 1135026961187029036) (lf 16443400341) (lf 16443400341)) (node (lf 7986896983) (lf 122606687453222) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422724115) (lf 112163273441296) (lf 91266713354278) (lf 3422724115)) (node (lf 1098979476296319124) (lf 112160386940952) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353243) (lf 131953878499386) (lf 16980353243) (lf 16980353243)) (node (lf 140754468946140) (lf 1004413780731969604) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10805780629) (lf 13691543592) (lf 9003056044246666379320) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 12080873500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 9298239996915272777818) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 666607518889443336) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 927848738104918074) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 1116998268757737512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 1004411578487455764) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 9003056017858387312648) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 81367887282196) (lf 155653)) (node (lf 4362346521) (lf 1008908582051905594) (lf 4362346521) (lf 4362346521)) (node (lf 120410416455883) (lf 14630469672) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 81371108990996) (lf 16040943791) (lf 16040943791))) (node (node (lf 84122371432581) (lf 3211625) (lf 97863783039012) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 85771570872336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613973) (lf 837768498414829614) (lf 1613973) (lf 1613973)) (node (lf 16712130743) (lf 105014769451050) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 8560280133385698639910) (lf 10403094675)) (node (lf 31339772796967) (lf 1134990677302935576) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305037) (lf 113262583201856) (lf 15101305037) (lf 15101305037)) (node (lf 1056863) (lf 1004423676336767044) (lf 1056863) (lf 1056863))) (node (node (lf 10805780617) (lf 131952334995496) (lf 1044943972181000252) (lf 10805780617)) (node (lf 68723570860077) (lf 102265050841116) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 105012488036360) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 74770817515528) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335431) (lf 3195211) (lf 7231952420594004721684) (lf 1335431)) (node (lf 319523) (lf 1671331) (lf 319523) (lf 319523)) (node (lf 5302214727) (lf 1135043453861691432) (lf 5302214727) (lf 5302214727)) (node (lf 8255348851) (lf 107758515421220) (lf 8255348851) (lf 8255348851))) (node (node (lf 1663115) (lf 3482023) (lf 7248248868) (lf 1663115)) (node (lf 11142112669538808283150) (lf 9150404794865009737744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 1135012671294242880) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130793) (lf 1098971775352168490) (lf 16712130793) (lf 16712130793))) (node (node (lf 99516071190675) (lf 112161126023192) (lf 1044928579018129450) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 918839887300919320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 15034056800) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 108858899685446) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 113262784528428) (lf 8560280149878373056580) (lf 12550627467)) (node (lf 1581121) (lf 1008918477186793500) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1004396184519131144) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 747672312182259720) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 8560172037099036901396) (lf 13221568645)) (node (lf 56628540203047) (lf 113263389204558) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583948817) (lf 963870381587218476) (lf 7583948817) (lf 7583948817)) (node (lf 2007157) (lf 7248535588) (lf 2007157) (lf 2007157))) (node (node (lf 112160656195722) (lf 3187075) (lf 1098989367538040868) (lf 112160656195722)) (node (lf 16107700398) (lf 8265069165716397735952) (lf 16107700398) (lf 16107700398)) (node (lf 51133398278171) (lf 1135026964945403994) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599019) (lf 1004411580903374904) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 878307490923020316) (lf 9002893911361545863218) (lf 5838921751)) (node (lf 106115288719513) (lf 8265069170114444247064) (lf 106115288719513) (lf 106115288719513)) (node (lf 942187) (lf 131956025983066) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 1044950569250971730) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832378013) (lf 981891932828155950) (lf 14832378013) (lf 14832378013)) (node (lf 1663171) (lf 113254932512808) (lf 1663171) (lf 1663171)) (node (lf 136355549880548) (lf 990866691188293640) (lf 136355549880548) (lf 136355549880548)) (node (lf 3424553) (lf 7748461248061741924360) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 882796790993436708) (lf 11208417415)) (node (lf 57727112241189) (lf 1117012567442522202) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309248211) (lf 14630469676) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028021) (lf 1004411579695415334) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892706439) (lf 89619861667856) (lf 6789203551122010554406) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 10200875032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057755) (lf 9150512902146787754038) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 120952453587004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 10939105320) (lf 882806689282687032) (lf 31337759285257)) (node (lf 67623924949035) (lf 1134992876326158364) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 1135026966556016730) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 134148204101727) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 981884785264377910) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 927841584031383592) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144620) (lf 1004396185324437524) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473719) (lf 9002893888271801679880) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 1098959680723779604) (lf 155655)) (node (lf 6510092321) (lf 1135009371618508858) (lf 6510092321) (lf 6510092321)) (node (lf 120410282221707) (lf 16912449576) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 1099000914557960212) (lf 1974385) (lf 1974385))) (node (node (lf 83572078723204) (lf 3178861) (lf 891813885987192868) (lf 83572078723204)) (node (lf 1053944578863022218) (lf 9664004112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482261) (lf 113261375242286) (lf 16443482261) (lf 16443482261)) (node (lf 16577781943) (lf 891817740988891178) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 9002812842170206535722) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 112162266873880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890863261) (lf 131954281152576) (lf 123709890863261) (lf 123709890863261)) (node (lf 974943) (lf 107759388057668) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 12080930860) (lf 111057922768956) (lf 1269787)) (node (lf 68723839311901) (lf 105563585773596) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 107764958093380) (lf 7047274535) (lf 7047274535)) (node (lf 3490067) (lf 945830694041714696) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1597579) (lf 3178833) (lf 8560117993903508357140) (lf 1597579)) (node (lf 1400995) (lf 13826023502) (lf 1400995) (lf 1400995)) (node (lf 5302181903) (lf 1008901980485435436) (lf 5302181903) (lf 5302181903)) (node (lf 8255332435) (lf 111063492804644) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624369291) (lf 3195253) (lf 1044942872669356068) (lf 13624369291)) (node (lf 11745452199) (lf 9150449830861283524624) (lf 11745452199) (lf 11745452199)) (node (lf 1761433) (lf 14631207002) (lf 1761433) (lf 1761433)) (node (lf 16712114361) (lf 882810542271004722) (lf 16712114361) (lf 16712114361))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 891806191956049962) (lf 99516339658901)) (node (lf 66524816023607) (lf 9150449835259330035736) (lf 66524816023607) (lf 66524816023607)) (node (lf 8657838173) (lf 117661569302606) (lf 8657838173) (lf 8657838173)) (node (lf 1958079) (lf 945866978798223434) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 119859854393388) (lf 9003002008747719229510) (lf 1286173)) (node (lf 11806492703664705601568) (lf 8265105201110486532124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 74771019038728) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473695) (lf 7231889363602151653384) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 8117477200926966628372) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 131955086876784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 184725470298128) (lf 12482723884) (lf 184725470298128) (lf 184725470298128)) (node (lf 13724936103172250681444) (lf 134155384815652) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 3416479) (lf 120953527566372) (lf 3154255887)) (node (lf 16107700368) (lf 702645107438092312) (lf 16107700368) (lf 16107700368)) (node (lf 138003542139083) (lf 7600923349557583544374) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 101162318291000) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 927848736091652124) (lf 9003056040948131495986) (lf 14429659287)) (node (lf 136902151184565) (lf 8265123213309972791320) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990885) (lf 136354475212896) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 1098993770618060882) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 1597620) (lf 270351) (lf 270351)) (node (lf 178125514752004) (lf 136347495268392) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742763) (lf 105012488142856) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 9002839845076273135624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3514795) (lf 91266713174052) (lf 1122313)) (node (lf 31338833158153) (lf 1135030264486920288) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728709) (lf 16912449580) (lf 1728709) (lf 1728709)) (node (lf 16980549861) (lf 990896932522786854) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224996691971784712) (lf 878297594512916496) (lf 7231952430489609371686) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 1080947480969150488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567320846489067610) (lf 918839889582620730) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672121417788) (lf 127558314950716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094462613) (lf 100066497314856) (lf 909828287046959160) (lf 101715094462613)) (node (lf 138001260109995) (lf 927827290380140572) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 8855419053356566134862) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 6789068426640514777096) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 1135007172595253302) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 1135007169977434152) (lf 127007486173319) (lf 127007486173319)) (node (lf 1957999) (lf 1004403881905946644) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 909801898767892488) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 9002758786880050085908) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 927847087293972544) (lf 15100813469) (lf 15100813469)) (node (lf 8634004080183119200394) (lf 136353133035560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194665) (lf 122606955348004) (lf 7584194665) (lf 7584194665))) (node (node (lf 2885804043) (lf 3309933) (lf 101162317971492) (lf 2885804043)) (node (lf 59927477723179) (lf 1116971880478474256) (lf 59927477723179) (lf 59927477723179)) (node (lf 65426781003847) (lf 864791196093382710) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 1004413778987139114) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 107212584615960) (lf 7453313361573549899818) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 7600878297068635340824) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 1117004870659801152) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 1099000917779185732) (lf 2105591) (lf 2105591))) (node (node (lf 3959644171) (lf 107214866432044) (lf 1044956066809086012) (lf 3959644171)) (node (lf 532543) (lf 13691486236) (lf 532543) (lf 532543)) (node (lf 108203214782563847118569510) (lf 860268901815189512) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326229) (lf 1098953083654012936) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 891794094777925652) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 15033983072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 1474604) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 115455096930340) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758603403) (lf 3342709) (lf 945864778902454308) (lf 13758603403)) (node (lf 16040452263) (lf 123154966773776) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 16912908412) (lf 2040033) (lf 2040033)) (node (lf 9445854497302812360888) (lf 1044957721042681906) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147957909) (lf 107212853051420) (lf 8560280135584721895466) (lf 12147957909)) (node (lf 35737953443865) (lf 117657945423896) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214564941984) (lf 136353267253326) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 1044946171204460618) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 136350381572140) (lf 990907373990936658) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 9298275991627431346204) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 882780300131205128) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195173) (lf 8560054936911655288840) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 990873289130475540) (lf 4764852231)) (node (lf 127005875298439) (lf 1008919577168183374) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026216531) (lf 1135009369000722476) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407239156768868) (lf 1004400584578973734) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5301985295) (lf 3383707) (lf 134148204101668) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 8043483061248158040088) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410684874907) (lf 9298023804341949300790) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 1099000916973879352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 909828284765143096) (lf 14429642887)) (node (lf 1116998273120780468) (lf 9298167903037351002136) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990887) (lf 138555109113976) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 1044957723861254236) (lf 17249018049) (lf 17249018049))) (node (node (lf 778267) (lf 123157383241824) (lf 778267) (lf 778267)) (node (lf 15369609413) (lf 102266661453864) (lf 15369609413) (lf 15369609413)) (node (lf 16846250187) (lf 1098953083654496264) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 945830694041911304) (lf 3440943) (lf 3440943)))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 882798990016725028) (lf 22541666230281)) (node (lf 10920940896786378440740) (lf 7084234350616960499728) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14832787605) (lf 1135020364117164076) (lf 14832787605) (lf 14832787605)) (node (lf 2023543) (lf 1044957720237375526) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 864780748316999696) (lf 882796790993616934) (lf 1319057)) (node (lf 134702591025301) (lf 819738698689380376) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977997) (lf 113262180548666) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975708) (lf 891820484734795844) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416393367) (lf 327715) (lf 990893080339775544) (lf 12416393367)) (node (lf 1126004372998078634) (lf 1134992876326191132) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693605) (lf 9298167937122211463254) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 7453151213295266594824) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 112162669617210) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 927847081589604392) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960495) (lf 882786897200971796) (lf 7449960495) (lf 7449960495)) (node (lf 3506491) (lf 990866692060708872) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 765693307761541140) (lf 1335429)) (node (lf 15100813457) (lf 1080969474624847936) (lf 15100813457) (lf 15100813457)) (node (lf 14832738507) (lf 1135020364117164072) (lf 14832738507) (lf 14832738507)) (node (lf 17248952553) (lf 122607894986788) (lf 17248952553) (lf 17248952553))) (node (node (lf 9814001136677396004875) (lf 3375473) (lf 111055640952868) (lf 9814001136677396004875)) (node (lf 25841409253391) (lf 12080775184) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 12483723322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 1044928579018416170) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1243006692703223812) (lf 878301993096364056) (lf 882798990016872490) (lf 1243006692703223812)) (node (lf 7010591510958326464662) (lf 9297978751853001097240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 9298276011418640646208) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 1004418178912763974) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 1597484) (lf 134148204101692) (lf 12550643867)) (node (lf 1581247) (lf 131951865233436) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 122604673597448) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 7231871349203642138632) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 1044916484390223892) (lf 4630683653)) (node (lf 30239724216359) (lf 16107724912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 837769590141796396) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 122610311200804) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758603397) (lf 3424633) (lf 1098987168514752548) (lf 13758603397)) (node (lf 16174817455) (lf 927853683088670736) (lf 16174817455) (lf 16174817455)) (node (lf 136354475983000) (lf 138552156782716) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615707) (lf 105015708975160) (lf 8389615707) (lf 8389615707))) (node (node (lf 6641530511650192507012) (lf 878301993364799516) (lf 990889780730888242) (lf 6641530511650192507012)) (node (lf 11511056563710617518104) (lf 138548666662936) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 876647) (lf 131955757547606) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 122609103372362) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164998020239958042) (lf 878304193596047406) (lf 1098999263142969436) (lf 10478164998020239958042)) (node (lf 614467) (lf 102258474057768) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 1004413776705437704) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326245) (lf 828737102253850632) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 1098959680724369428) (lf 11208302727)) (node (lf 1035927981061849222) (lf 1135024762163740739) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668770955282) (lf 1116998268757737516) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 122606687060006) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 3539327) (lf 7305676356389798494246) (lf 13892722831)) (node (lf 100617462112403) (lf 83565836828696) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675162) (lf 131953610063926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 122608834625596) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 13745439023113) (lf 1116982328255512604) (lf 101162318004280) (lf 13745439023113)) (node (lf 1531963) (lf 10469310492) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1117005970976735310) (lf 1925315) (lf 1925315)) (node (lf 9482761497348356702400) (lf 127550597431391) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 86441664369572614215221262) (lf 864791194952532022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 138550545711144) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722712109) (lf 122605478903828) (lf 62129722712109) (lf 62129722712109)) (node (lf 3277107) (lf 1098953083654209544) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061028098481635332) (lf 3424615) (lf 1044928579017981988) (lf 9740061028098481635332)) (node (lf 25841543503883) (lf 8855121781696298680336) (lf 25841543503883) (lf 25841543503883)) (node (lf 1810629) (lf 1117015860944044076) (lf 1810629) (lf 1810629)) (node (lf 7986667575) (lf 1098983323579875366) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 8560172046994641551398) (lf 5570207763)) (node (lf 1098979476296319124) (lf 927825091356885016) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853149) (lf 138550948364346) (lf 14832853149) (lf 14832853149)) (node (lf 139105000128732) (lf 945863686705791044) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 101715094446217) (lf 113260637044776) (lf 1098979471933669432) (lf 101715094446217)) (node (lf 35738222026797) (lf 981883685282988060) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443580645) (lf 9298276025712291807322) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 9002677715489687502856) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 963872585778118714) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 1135012667535654952) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 1004413777510744084) (lf 16175194343) (lf 16175194343)) (node (lf 3375425) (lf 1098953083654602760) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 882786895388770324) (lf 286725)) (node (lf 6509830169) (lf 1080966176089964602) (lf 6509830169) (lf 6509830169)) (node (lf 129206509478091) (lf 15033172008) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 122605479493652) (lf 16040911055) (lf 16040911055))) (node (node (lf 684626317392527492) (lf 3228009) (lf 1098976173398310948) (lf 684626317392527492)) (node (lf 837765199679471754) (lf 8264843985735028801552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2007189) (lf 12081020974) (lf 2007189) (lf 2007189)) (node (lf 16577880279) (lf 882810541734133802) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 1044926380263669798) (lf 12013707411)) (node (lf 30239992635415) (lf 819754098428919832) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980386013) (lf 117660629778496) (lf 16980386013) (lf 16980386013)) (node (lf 1007727) (lf 1044942872669577284) (lf 1007727) (lf 1007727))) (node (node (lf 12416458905) (lf 136350381572136) (lf 108858899480636) (lf 12416458905)) (node (lf 68723570860061) (lf 8264979100320919928860) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 14965792804) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 882780298319003656) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597575) (lf 3244363) (lf 7453313349478921994260) (lf 1597575)) (node (lf 352291) (lf 1671363) (lf 352291) (lf 352291)) (node (lf 7449731147) (lf 837765192095219756) (lf 7449731147) (lf 7449731147)) (node (lf 7852679251) (lf 122608700391460) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 3506545) (lf 134148203708452) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 102264245534736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 1671348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 860288695843356722) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876947) (lf 112163273506840) (lf 93465736609834) (lf 10268876947)) (node (lf 1515577) (lf 7600923333064909127704) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 16107798640) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 122608834936902) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 117658683621420) (lf 1044942872938086468) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 1135019266753396764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 1004400582565707784) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 9002758780282980319240) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1220741) (lf 3424599) (lf 9002893894868871446548) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 119860459233370) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7584096273) (lf 1008906378532012076) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867123) (lf 14966161444) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112160656146564) (lf 3219847) (lf 990907372917112868) (lf 112160656146564)) (node (lf 16107552912) (lf 9150512881256066826256) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357961242) (lf 1135030263480287328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 1004413779926663224) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 13087506460) (lf 9002902918560800620594) (lf 10268893331)) (node (lf 136902151184567) (lf 8855364980474223640600) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 136354072559706) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 1044957723190165586) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832345237) (lf 1116999921649516590) (lf 14832345237) (lf 14832345237)) (node (lf 1728707) (lf 117653515894824) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1004423672310235144) (lf 1925227) (lf 1925227)) (node (lf 3457321) (lf 8117396129536604045320) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 891803990382395428) (lf 13355901063)) (node (lf 31338833174537) (lf 1135026965952036954) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698569875) (lf 15033172012) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 1004413778718703654) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 107212047712272) (lf 801731997163995174) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 112160386908184) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555816989) (lf 9150593966940080570422) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 120952655151164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598996) (lf 13086588968) (lf 9002893914660080746552) (lf 10330428900450345598996)) (node (lf 94905178124558541550665754) (lf 98966515843100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1080987069562355808) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 134155384815724) (lf 3252619) (lf 3252619))) (node (node (lf 1826977) (lf 981891933365026870) (lf 1826977) (lf 1826977)) (node (lf 12027736550504384708614) (lf 1008906378532012072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314407980) (lf 801722103908155412) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506487) (lf 8117459179931387346952) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 6789149498030877360148) (lf 286727)) (node (lf 10805813401) (lf 13087801408) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 113263388508200) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 105014500835364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83572548509830) (lf 3195245) (lf 909828284765110308) (lf 83572548509830)) (node (lf 8633913991695749628042) (lf 927820693310341136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443285653) (lf 123156980039726) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 1004411579963850794) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 878287699444989976) (lf 828755793951522858) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 7084369463003828371480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 136352327729216) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 122608700719172) (lf 909407) (lf 909407))) (node (node (lf 1946378251) (lf 100066497314860) (lf 990907372917112892) (lf 1946378251)) (node (lf 68723570745373) (lf 8265006121918684200988) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449927751) (lf 122608834625599) (lf 7449927751) (lf 7449927751)) (node (lf 3178773) (lf 990866690986508296) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3211601) (lf 828743702544842772) (lf 1597587)) (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 100067638165548) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 111057050353700) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 3228021) (lf 107759387836452) (lf 13624500363)) (node (lf 11745452175) (lf 13691387920) (lf 11745452175) (lf 11745452175)) (node (lf 16711950551) (lf 15033860192) (lf 16711950551) (lf 16711950551)) (node (lf 17249018089) (lf 1004410480989077554) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537345173) (lf 1116999920173121560) (lf 8560199070791429079082) (lf 10537345173)) (node (lf 31339772715033) (lf 9298023787849274884120) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321697) (lf 119860592590926) (lf 6510321697) (lf 6510321697)) (node (lf 1827007) (lf 1004418179181199434) (lf 1827007) (lf 1827007))) (node (node (lf 33537051025429) (lf 123156241842220) (lf 1044943972449714246) (lf 33537051025429)) (node (lf 11806492703664705568800) (lf 9150566931048665137180) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 105012487749640) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 7305676339897124077576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 9002920916466635718676) (lf 2617319431)) (node (lf 100617059360903) (lf 136353133650040) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890732048) (lf 112162668757036) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1675407239156768882) (lf 860280998456541222) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5301739535) (lf 3506557) (lf 1098999263142838308) (lf 5301739535)) (node (lf 1466419) (lf 702645107706527768) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 8265006136212335362102) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 122607895412792) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 1098976173398786098) (lf 12282159251)) (node (lf 136901614280857) (lf 9298140881439586730008) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876163) (lf 138553498501216) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 1098993765584724050) (lf 17249050817) (lf 17249050817))) (node (node (lf 778273) (lf 13691682979) (lf 778273) (lf 778273)) (node (lf 1459221259480481796) (lf 138546786959400) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 74774039224328) (lf 7181262891) (lf 7181262891)) (node (lf 3457325) (lf 882780298319200264) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 1098969576328445988) (lf 13745036271623)) (node (lf 57728185999397) (lf 1135039058432458864) (lf 57728185999397) (lf 57728185999397)) (node (lf 2007251) (lf 131955086458924) (lf 2007251) (lf 2007251)) (node (lf 16980549813) (lf 1004423674323501094) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187983) (lf 98966986424336) (lf 8560118003799113007142) (lf 1187983)) (node (lf 101716973740181) (lf 1116976278524985368) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567305453124927516) (lf 8265006138411358617658) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792886373586534460) (lf 12818677820) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893333) (lf 107214597963816) (lf 8560235107285029503032) (lf 10268893333)) (node (lf 138001260109979) (lf 981870486713892892) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258149) (lf 9150593980134220103758) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 666607515668217864) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 864793393975787578) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 12482723880) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 81368088805396) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 8117513223126915891208) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 6789167512429386874900) (lf 1106053)) (node (lf 10805780625) (lf 927848738507571264) (lf 10805780625) (lf 10805780625)) (node (lf 8634058123378647646346) (lf 1008919572671741992) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8657969261) (lf 105015306240036) (lf 8657969261) (lf 8657969261))) (node (node (lf 5033287691) (lf 3342701) (lf 1098979471933243428) (lf 5033287691)) (node (lf 59927477723173) (lf 9664036880) (lf 59927477723173) (lf 59927477723173)) (node (lf 47834326425623) (lf 12215287862) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 1004418177033715754) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 878297595049787416) (lf 8117396148228301717546) (lf 1220629)) (node (lf 101717107859607) (lf 8264961083723387158552) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053652125) (lf 1135019269169315904) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105583) (lf 909835982755938374) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 105564055535660) (lf 120953527566396) (lf 6107389979)) (node (lf 516155) (lf 113260167282716) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1004384089891045384) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 6272640657369000624136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 909808493555843092) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 16107044899) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998051014) (lf 119858847760428) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 122609640030244) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279621) (lf 3252619) (lf 990900775847247908) (lf 10537279621)) (node (lf 131403384971407) (lf 131951059927056) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843353) (lf 113263389343822) (lf 1843353) (lf 1843353)) (node (lf 2056315) (lf 122607492759602) (lf 2056315) (lf 2056315))) (node (node (lf 10537312389) (lf 878297595318222876) (lf 990885383758381098) (lf 10537312389)) (node (lf 66524816023593) (lf 123155503644696) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 138552290541646) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1044957722653294666) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478020867438799962132) (lf 136352529055788) (lf 1044950569519480914) (lf 10478020867438799962132)) (node (lf 1597507) (lf 95660598984744) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1004410478170505224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 765686710691774472) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 9003001981259928535060) (lf 4765048839)) (node (lf 819750800901554310) (lf 1080977171206242382) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512453668972421186) (lf 12885426220) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028083) (lf 860288695038050342) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 3408255) (lf 6789167522324991524902) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 8264843990133075312664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407790235) (lf 13691699254) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 107764957872188) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 1008913529384468508) (lf 945857082320977976) (lf 14429905047)) (node (lf 1116994424628740248) (lf 9298275989428408090648) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892547) (lf 963883583645859918) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 120953527591004) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 131953476264048) (lf 188431) (lf 188431)) (node (lf 13758931077) (lf 105565196386344) (lf 13758931077) (lf 13758931077)) (node (lf 16846250155) (lf 1099000913752653832) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 990866690986704904) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79790579942186610048679940) (lf 3260771) (lf 891806189405683748) (lf 79790579942186610048679940)) (node (lf 10920940896786378440712) (lf 83572547584016) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443400389) (lf 1008923970718318636) (lf 16443400389) (lf 16443400389)) (node (lf 8121147479) (lf 105014501408806) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 10939924496) (lf 990883183661121574) (lf 1204243)) (node (lf 101167217918100) (lf 864774695634173976) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709890977949) (lf 119859250413626) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754468946164) (lf 1004411581708681284) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 88520954912905) (lf 1335336) (lf 9003002001051137835064) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 837768497206870044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564549) (lf 8855446081551400173658) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 8117233999950018412552) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627507527822) (lf 112163273785402) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 1008911876090232872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 1004410478975811604) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 9003001974662858768392) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 9002776801278559600660) (lf 1597573)) (node (lf 15101075617) (lf 1080971125838446656) (lf 15101075617) (lf 15101075617)) (node (lf 14832738501) (lf 1080987063388209192) (lf 14832738501) (lf 14832738501)) (node (lf 140753663541480) (lf 12818284580) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171595) (lf 3408241) (lf 115454224334884) (lf 1171595)) (node (lf 61026049810471) (lf 1135006071808557072) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134471) (lf 1135009372759359546) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 1044957720505810986) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1243008891726479364) (lf 837759151089598488) (lf 891806189405831210) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 7084387477402337886232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 13826097230) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 990900776048754758) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 13691543596) (lf 891820485607211076) (lf 14698127515)) (node (lf 1564859) (lf 136349911810076) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 860278797419986952) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 7748380183268449107976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 81371108704276) (lf 4630814725)) (node (lf 30239321546759) (lf 16644595832) (lf 30239321546759) (lf 30239321546759)) (node (lf 8781650092016033906830) (lf 864791188308672556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 127550328922148) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771571773572) (lf 3449251) (lf 990902974870536228) (lf 85771571773572)) (node (lf 16174669969) (lf 1008918476381487120) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 1008919578309034062) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 122607895019576) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 837759151358033948) (lf 1044932977064640562) (lf 1237015)) (node (lf 106115288719541) (lf 927853683625541656) (lf 106115288719541) (lf 106115288719541)) (node (lf 942183) (lf 136353804124246) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 1098989367538212938) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361557) (lf 11678277678) (lf 1099005860212736104) (lf 10537361557)) (node (lf 680003) (lf 105557411594280) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 945860934235734024) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162407) (lf 7231952413996934955016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3293533) (lf 765703198936973348) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 1008926174237950042) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 1671212) (lf 14698602707) (lf 14698602707)) (node (lf 16443662517) (lf 882810541465698342) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 107212852977692) (lf 7453250308979743342630) (lf 11745222795)) (node (lf 133602945179827) (lf 98966247374872) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029609626) (lf 136351656640566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 122609103093820) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759301653) (lf 1116999920441557020) (lf 1098979471933276216) (lf 31337759301653)) (node (lf 33539064487979) (lf 927827290380107804) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 981902380201885782) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 127558314983528) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 13087719478) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 864791188308672552) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930605) (lf 860278798225293332) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309875) (lf 8117450172732132589576) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061028098951421958) (lf 3506535) (lf 93465736462372) (lf 9740061028098951421958)) (node (lf 32438747488267) (lf 9150269686876188377104) (lf 32438747488267) (lf 32438747488267)) (node (lf 2007261) (lf 1135030259721961516) (lf 2007261) (lf 2007261)) (node (lf 16712130803) (lf 1098969576328912934) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 927848735286345744) (lf 882796793678037030) (lf 5570453523)) (node (lf 134152566751380) (lf 1008889885857513496) (lf 134152566751380) (lf 134152566751380)) (node (lf 139103053766861) (lf 1080976073238118458) (lf 139103053766861) (lf 139103053766861)) (node (lf 140754468896988) (lf 945863680263340100) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10268876937) (lf 119857706909736) (lf 990899676335603772) (lf 10268876937)) (node (lf 35738222026781) (lf 1008905283047260188) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 9150666047623862812768) (lf 15638241477) (lf 15638241477)) (node (lf 3440907) (lf 747672307484622856) (lf 3440907) (lf 3440907))) (node (node (lf 4362346525) (lf 963877535123947578) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 1671208) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 1004418175557320724) (lf 16175194319) (lf 16175194319)) (node (lf 3408193) (lf 747678904554389524) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p33880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1420b43b5873a0ed2976c5ff23a5138629284e089bb149426e44db8a4a136a26fc52509bd472e1e291ca8a6b148c29a52d387864b4a967c349259d4a661169298a48f08bc92348238742208a2f3c22b0bcd4bae0b388670f3322fc3cc425b8b4e096a3d4c7a903b94ba601e83d2a5cf047c972d29107a54b8e07e83d0a5c3155433947c5917e1f1296fc7e7109321b442447e3917e1f8a96ec65125b70f4c40988b2a5b303ec1e852d7855e029c14552d58f2622ca969c0690b4e0fda06fc0e301be00c2968c557004e499a967c3a10d0a052c19052cb8a361d1c2984b11a5962c44572832b17c12c4619a8b10a59b1b1c28186f8a5972c8c664832f17e14b260ff837f032206ea3d2c8090f49334e1068cd2a58f085c0c552c58d920dd2961c59d0b814ace2fe85fb0ac92f7e1d0814b06392c3e0cc803095c7219c45ec8bf11792b865878bdf15c60cb45704bdf86720ccc5ef4b0f86760cc419b8b0e98a716742de4b2d80ba010c04343d1877200f408e929107a12bbe5968aee9713314c5c88b8906fa2dca669c51b0e8e14c492b91d098a74acc62e837f18a52fee023809086ef0e7c1bb4beb83be07a40c54b2d965a0cd41958bea965b2fec1978cd29637079c0fa818a95df2c6c577832916594b0695a820f03d2072295fc01f004e021a95ec023010d4aee38b86faa573017412e52b78b4a168439842d584520b5295ac20f03154ace1c1838919e14ac63648376a44717341138295244549363a5924ca55f1d3c1da4b1196220ca459152ad8b1601442da92ab80fa4aa6444877b90c21dea953c04302fe0232952c3230296054c04652a38786166c1f952a18456167412c529f873a08641da529d819a0aaa1bcc39f06f14a6e1cf86c906f14a662ec80af051918262b685b48c0b18243028564a52f15b41e847cd877a173c3e68285844e026c142481390c2204a3c9c8610f254a5630e861b0e6120fe2bc8223107e20e444d88c50f7222ac11b929386761942948c8150f2b1fec3ca528f8aa6155436a51d58b4e4752946c7230e3e094c15c443b8a46037421d528b873a1d6c10f83b4a5131d6c29a52878e9e1bea44fc8cb119a227a1d6c739072a08341c583aca50b1cec1d543cf877215cc1e752358ae200dc91a52838ae21b842f452818fb61e3a93fc0c90e921cc293ec3c30a52149c1fb527b8d4e1ac439840a9857202a40738414a4f3026c14147db918a1f6a8d4d1a904da099c83251a9a1da098c84550b1a16215e42ba91a8a16342bc2b890b0a4ef044c234430d87320c3293ac039079e01e4939c7751019494e1ca9252a4e300e41e7425b845601a415a825aa4df0c448ea4413814a104a936c19f0336104a935c52702a200c40cc81f6957b111c2208abca4d31ff43e8c8d50fa11e7e43286c3919a1e7a0ebc67903ad032636286c30ac9031606280190191499e115825aa4cb029420a51d584564752931c57d0d5616f2930c6c70a061bea92fc193099149762f8823d055547d629480e723e9496e0528416a4b31b2c23284dca4af2014435c86d10d549561cc832924a708341d741d7873208f42f882ab03ae0c3a928c6c1032e0d9a927c39f0da249362fd8730a49714941cf86d30e61492633186f8a48f190c08982e8a447151c91185e8a48b03ec08f5243866a0cbc66552418ade08da91fc59300ae0f9a91ec263247708d491cc07b246f1ed43bac8c70ee948d61119233852e08e2918c6c90e6148be3a586f4a45b03ac061522ba4261eda914c6c70de9489e42288d50f2d224613882348ecf203c30a876711221792912c76110150f2e1dc83caa44722344628870a4431b7c329521f8b96179290ec04101e6030a90dc223052208e21e9c3b907a514e63708538a43302fc0df81c303ed485e1e785e9242b203c909c8b71121484637086528ed31da4458865290471a3c0ab832082ef208c462880a82d705dc0b581f6a41f15dc01e83d2a41b03f408f520b8af208e2904c20103ba14c43d388d510c5481e1df862701fa1172902c11f24071ee43c8c89b0f21480602483d8a3ff050c33b81690d3e47f63cd886d118147ee1cc81410cf20c3c8fcc69f0fc2235445c51f78d8e1372048c0a3017d023e0488017011d1db635286af0e6117ae1e2876c8bcf167418b806504b914e62f585390bcd22b62e585e88edb176405784148ecb15ac3ba877b0eca1db445688890ca214fc2da51e981460ab41454105820a040c0fb47bfa3d21efa8fac60b087547ce294860b087d47c614a907a8dff41e414a909c8dfb1bf438986fea3bf019c01851cd845e0bcc8e640098012000c8ef51ef82960d040c551ed8a5210ea40fc861103d47ae15682c6902f231441147618ec2205a003c0070002163412451e9918a220a8f3c5cd0b9641e23e5c8c50f951fae40c88248ee31dc43f551e58ed220fa8f1c009000247862c583e4910b1d9444247dd8ed21f7240cc7651031477e2e583fe9057209c45b883c8f9b0ffc3e6876d1055477646287be82a305440aa8030a3b7054c0a78030a3b305240a38030a3af1b1c0cf84dca3ab01a412e51d38a4a101421d51d1872a0eb28e7c2ef020e0ba28e6c1070c720ba28e5c19b033e105a8e4c7190e2e0f0c1e2843ea38f15ac34b864a846b088c11a51c59a4a111c55751c380c201940fb43cd87720f328e0c20d0755) (ReplayFast.packedGroup 6 0xeba938c04324e200c29c2c38926e94e0e3cc8801075d4e062ec91eca6ff3f6c87d826321494df610f875b26194dee10e92f78e9a4bda99bc28b050e176499b5379a5321082285c50b0a694c7610a875726394dde10a850d26ad4dd68e881bd0f4620129b9d34b07a518f631e8690a4d702dc935535983224d629b8c199033600c29acc38726b14dbe0a08168a6db07dc18d82b8a537067494d536b833204a40e452cd8e2a1c7437d447ba59a11ec0e45369896e023a343c6870e614d9e31e8730a6cb17dc15453638b6a4d8644287b4a6bf06441bf81bca63f0e3498f535d8e4a0ae29adc19126b31afc1b453578eae14d29aac73b26a7474437688810ffd4d4613d83688f9f1d343e75315833e4c529a7c74d0a164bea9a6c23726971ef440a534983e2062a9a3c3ab268b1e6c0b45343a3b60c8a9a0c6d309c14cfe33e814509394cf636181bca677052c1905339808e030299bc1a909bd4cd637687a58f4a2342999c1970d820da2998c65d0de94cbe0a58322a65b1674994532b880a1082994c05d24cd4be63ab92f8a64f180430f53258b3a499a991c189011d4c860a18168a63f1cec8e8531d8a1214d298dc19f09bd4c662d383f4a62f064c27486bd09914c5620284dea62710148fa5311842a143429a530f843a4c362828534a6171014905c1a90da6137a467d20b119d1e763ce8854a5eb1d148e847cf8a1e4bd214cd1d105321f3c40153098e8e4742983c66d0de94c163cf81bca607037497653018afa170297fc19103794bf605280c69153201c45452fb843a14d297cc21d25ef141c29a52f5842a14d23cdc79b10094bce938808aa5e317dc15552ef8b3a4ae2952d1e510214a7635e84c6a52f14c4376928991022192942c80510d64b2a93cc8130f5549d643b8862a4e3016402d81f6a4bf1dac3d5525583ba21ea926c5ff0879492602080bf248b008404352418aee4b7291ec0b50061486e2ff861ea4331ce490bc4eb0a61482e4358530a413011c90c51fb8a3648228f4c3b9242d47861d092a4a3830ee493a40a9878a02a20ebc33103ad2bbe01b923c95c315c491048dd8af2484246dc33323f5236601c92968d8b1b1492647cd81361f3246bc39b253923565708aee91a7148c94448cd872a4a12465c3b924e1231e2e79278918b147492f48bf8776478245bc03b241522c62bc921a914b088c92048a38e8e495244dc03d248921b63a4924890c308b48f442d184520b421d7c395075d0aa61cd82a88507089c1414403877a100a1f0c3bb07c10f9e1dd83e6861f0e64187424b844a092a124c2250491091e1128246849b089412642ab87360aaa152c39b05490ffe1de83fe86170e6418542a787360a9a11bc223046d08ce11182328473088c11c42d984520b6216bc22905ad0b4e11482d290a70e548e043ab872a0eaa1d4c39507510e9e1ca83a6901300f41e6445b877e116a1f1c3bb07c50f961dd83e488af0efc22b4459877e1162264c51d09911e36404878c900f202440347f790121fda3f4c8090fd11f2640487c88f3b20243ce41dd90da0772080c86d02011e8e43687a28ff721b4429478990da1e223cdc86d0f3500563fd80148f7b1fec3de477d8ff61df23b5c8610ed5217e430885e906b218441a484190c221023b7c8a50edd226645288a28faf22943eb47cf914a1f3a3e3c8a50f8d21d645f88748eff22fc3bf4847917e211a440c8cd1195213e466884e8fdf23343f7487791aa21da3c0c8d50f01213646a884c908b235442247ed91aa1fb23f0c8d50fc121fe44d88b090bb226c42e47f991361fe242dc8b710b520c645b8830904f22dc41345f9918e17e2417c8c7105d1ebe46287ae8ebf23143af4839918a20e2388c8dd0e2121f646b871090f7236c388487991b21c4243bc8d30e2117e644c85f88b2b22042ca487590fa1652439c87f0b29151e43b854690e321d42a347b190e6151a3d7c8710a8d1eb643d85468f5721e42a341dd8f5e07723d3c7ad03b91e363d881dc8f171eac0ee47818f4e0772080c78d02011dfe3c58100813b1dfc04e476f8f02027200ac76f00291dae3b580148ec71d8c00a475f8ebe0052919c2230ae248ca1b3c39706cd0da61cb8368898f1474263449b8a3e126a24cc51f0931127628f849c87fb0ef41fe4401877a10021fdc3bd07f511761df845c8a63146c29852d7845a4b5a965c20d25954b161cf92c4a3ef14948fb52af873a4aba95dc71f25754ae611592b8a5630e7c958528d86964a7a937c5a724dd494e3a39252850b173c14240e381c64a32936c3c524d9104e1e28412a4ef190c93b525b878a496a907c3b9241d49461cb9250a4cb0f14932523f877648fa900c3c1240149662929258a3af140c8eb42b987460ae221fc529087d0a1e1168286851708b41454289845a0a221ecc3c107b1136629284d888330f1420c51cf845e473a21cc529087110de2948436887b14a421e431f87420c7a191c3a106450c961d0832486f70e7c1bd4375873e0dd21b9c39f06e50976115825c84b308ac12c425f8456097a146c22d05190b9611782e485d308bc1744469878e11a212bc22b04ad0fd61e183f4894f149c253431d87420c72190c3a106410bb611782ec85cf08bc17342eb845e0baa147c22d051d0fde1e183f687e70f0c1f943ef87860fba1f8c3c307e110561e28414882f)) (q (ReplayFast.packedGroup 6 0x5082a29c3a1073e4e84177803f289e5082a28c3a1073e4e8417794310c420b3c3288ea6a89f2f6c13082631b51513634b865085975134165479d8f3a05a2a26c03f17b60994a19d37311490b2e5ed8265059608cca05943285970b2c7388db285971ed444287bb0ef62f6c2c6826507460e740278037059548ae2c580510b6601ec22283e49c9f48ac2f24bdb8e5a1c6c5ed8e4ea897162ca24c6150b65511e03d9445a55216caa21c76107c937366d182931b99478e21283e48fd7109400487eb23c551062c585b2a87f1fac1ff51e981fa0472768c6df23d139de3728e769d4f0e8476891cd1d4d50f601f80391b313d3607e839f07424b7c17686391e9949ce01c83d324e601ea40fc81f0f5520763b4881ca8771f8c3c5543987460e74161543781fa50d60da811ea8673a1c1488ed6a8630e7c1d0942f820e0bb2a16c143270250ae8fe8166a7ef4fdc5e9542980a201f2a13c03b02ca09b491b54258ab619ca304c8850c11508e01f9420a83f0e7c1d083a3283e095aa10d373046d507e01182ed0aaa0962a02c39f07423c44a028eaca83b154c2c2926508460f92165c07b059616ca147c39f07461764057828ea83717343d74bdb9bbe2f6aa0cc01707b1505e3c9811ea823173c1ff540381fa189c22d5363a3ca2072956c56f26c6229272fc52101aa0772539ca73065a29d2707c0fb28051dae3b587ba9bbf0e841d192a097b72f6c6ef8e0f090a397a73ec6d70ca539de2ba8239245622b2736c0210181383e73b8e0f1cd315ec01f93730471396e40983d29caf162c1f04e538996496a66ac05f07e92f6e73492ad0f7221fc707803b0f761e4c08f8e6d17b6394c73e4bdb97b63354329838d1cb5394e7298e569cdb383c7298e6d0af615e472f84891cf9394e7348e0f00764ab43dd87931ca54ab6707803b255a383c11c8e77a822396a738c3a3073a5032729ce53023d393e1d1839d1ce12f6e7078bdb2816393c1498e7697b7383c9568bda9ca706d472d4bdb9ca639f47078bdb007608e43dd87931cd2047c72d81b51caf11fc7364e539c1e2f6c01d82390f7221fc3dd87931cd20e841ce8cd51cae30fa66ac62919aa394a734c0fd01f639a496f8e529caf1944707803b023a505c1998e56a82f383c01d83a1073a194408e869302b60d6296fc39f0742044e089864305d9367e2bf920099ab0e7c1d086210c4e0bb40898e6897b7377c96f8e53073e0e8408382ed0c42383c5ed82f31cfa15e41778e5b1cee1b8466a87690f71335673b8e0f1cfa15e472d9411246a08cc66a8d9ea82b484c2f452df9cb6504496f5413a426178aa08ce0f052e39daa07c7d70f4d4b7e1cf839d1896502c96f540d81e60b0aa05c39f07464fcaa04c62901f6502416a87df0fb61e4c4559293a5260472a04c32f0662501e08e92d50ca1335672d8e571cfa1c8c38d83a1073a39dc37b86e119aa0cbc0bf8b2ea80b18e41735403823a480c45254018b160f9e02883e6a7ff00ec9fec11d240608da304c58b0c114f3601f93cca7f7166c1fa53f990fe1942641c2390ca230be43f87b897b70e841d18bdb19060e7c6498c2f04f6393c9f9c0a3050d4b7e1af8e4ea55b15d473b4e718c3e0b12165c0eb0c1a0b2a5edc3a1073a4fe41a9815b064e383c9f9869303021acc0c484b31bbe39c46cf803b0ade09c49568bdb0cfa05149ec92df09394fe61ce8e5727ee12e49f953f7a7ee0ca41978b08a7ef2b7c1958bd6a7eb12e41a953f387420e7465983551cae0cb41988bd6a7e3017412b53ef872e1afc43b53eda7da2ac65588d31088a2ad2558c44708822ac29f6cab71a66110c6a553eb807e4fa61e5934b04694d9e3209366a7cf1afc37653e58eae4bea9f1c03704da15e491bc07d246e08da9f0c04f007201f49efd2730799477e0fb810d23bd4a260d486d309b9021639c92888107066c0cc8085010600c2285c74d0a154f760c886bf06cd087e10f88d2a7b71a3419253d98cfa051418753d7871e09ec9ad53d589d606f29e9c1430cee126a3d6c7bd0f594f46167864505fd4f3e2208afca79b15ec1e945c583220e1c2e25335870e4cd22e2c5c526b54f2e8ed803105ba0c829e4cd51088234d29e3c44117394f16100819309ce4c169828530a7870ccc0a08679061d4f062d7917896eb16bc46d4b6f96de31ec2738b7496df13942758b6ea77f055c25353bd89ca2b6a9ddc20702d14e0633b869a988b05040a18c44821b044408681f69aff0d2c0c54d71873e06740fb4d6f833a0de2565c28b0c064e02564cac91afe2b2c2218d7095932b2422384451add2b265648441158d4ee630580e708794cce1be827b26654ede2238d4ca76b0da49d991d0a613083413d837d0d82065c984836927671fbc3ff53b1841a4c229d7cd4d1572110c69a5391881a06a499b83788b8b4e440de45c38b8615242e253ad824e04cc01853ab808202fa9d4c04f04954e9e35e86eca74b0c7434482eaa747050c0ee53a1820e0b92944c53125121baa9cfc7e90e214e761e383c509b548f60ce81c8828f05240a380bd2479103620681a709bd4e6e011813ca72f10149cb538fa71e05a29ccc1a303ed4e5e3898717272b137c9c9c1eb23d91e963d281bca7231e8c3fa533583221afc99a81bca71f1e643c5538d808e02fa9c5c1eb09bd4e26442880ca70f08549ab5345a68a) (ReplayFast.packedGroup 6 0x3d7c20d8f090ae62a049718e02950314a429284130836029420c8f091ebe15cc2af872b0e32187c1e28a8102fe372c2918529275a012c9f680eb2381513e2928529287b02bc2ec8418886318e4175442f892e1254218842f24a92a0654094318902380c23f8f6308d63d1c07e847d1e12508601e920f281b363440a52d5804202fa5a0c4411681034e06880d30ebd2d5643f864a969f149c2929362969b149c292852907de0fc42a9802108312d2e13193e096874b543294a81a81a1c8438c86f51eaa148ca068f63169e2a045a68b549503148c2928ad50a5213945a58b430176110c5404b4f9eaa1494a068f63169e2d363718eec95ab2b54a108b4d09d62d3aa10c4e709d22d52a0bc13903915036243848308de380c7848f4701fa0f447af85751c814d9606a9364a80b19bc37a53c7a6c612429dec5250a52104a9d0c0bb27d94e263a283a8a6eb04242344c938c5203ec1e9880b102a20443ed879519254d8e1e39276a6c3017c1f846ef8e721bba9a9c6d303520de298cc73b0d7a4d4a96fc5cb048b15cc122462f8c5e1afc16b528180d24c62918d3c7172d2b5656a93bd15ad48463a59230a39b03ec314811d25020b5a7a6d3890b653c463a992fa9dfb0d741464ec18b7e17042ff927a9d7b16746d94ea7855a499a74cc55b051939c622184ee9cb718342df48418e3e13623efc8410fbd394e392861e9c931b1c26c4e39851638ce2a992669c2f176420b4df38ad2512c9b082349bb3061c0ba81f69ba7172c30a85e49b9b162c02883e49b7f11749b188be9b670c4412e4d958b1a4ea26c6c7950239362634793be8fbb00fc11c428582c61f742bd803f26e60a12649c87f05ae226c642c3870ca53156179869a8fbb058c03b8ead17b637cc3ee83051d8200ec62a8d8d050931567568df301f600ec3dd8793023a056c1d0839d06a60d6433582fe8fbb2f6c1d1839d0fba098ca068db28fbb00ec07d8c551e2211bc77e863105aa1f743dc8d8d046d31562bc8629046e0b543ed87b2989707fc9ba47a1837a1a7c45e87a097ab03fc318845c96d3397c43d428587460e7411b8239050a0b0a1c9c38118650bce40388c282c70e7c70f80771c2e388c0b182f32816384c1af83a119262f6c1d18c85047a2f52179ce17072637647388e1b05ea39242bb8e1f05e60d7c31482d70fb622ac32986e11c850e4e70b81e503da045c17f839308fe07223b7c41d1ca5178e3a0869b1186201c1d7442d8e820eba1c9ce1f2816384c1af83930cde0e7c1ce842d17160e2c5c1442d873e0e741c4838f19e50e4e1cf839d16d2312c337838d18a9014e112809500a600520b1cd9502c50b46260845c82c7385c0b18dd905a20bce07f84711c650b466ec82d105e6121c72442f397b60c1431482f285a350f4753827f82fe023a0b1ce1717b60c1407d803d0bc638cc7538163023a1e3c3ed82d50c5211bc7244163807a03ec5ed830502c6057c0b28d9900823a646c4804b00be38a45ed8593077208941c983d310161d848ee87db0ebe0f9412682d1032a1094216827f0ede1e9a2f1c03d01f62f6c182863105e70b5472d87de80ef01dc6df8e231ba6373472482f31bb2178c71c4ea797b603ac0798d99009e099c9394e399bb238e470f4e9982b605940448d989c7300f41e988150f2a047c0da847f1c7139c6a058e129b9b01dc721807725be38cc6df8e231ce250c46ec8dcd048e387a738ce430ab6515470985cd25be38cc3138e1f0dc20a5432988af24264a0a6e9d2df073e0e8417293a105ce03dc31c8e491c66388c6ec8e1f1ce2374c7214e718e461c6c37b4dd3807a0e7c1ce86e1048e327c65288b306fe505a6e6c8b31026483a6e4c16507a136fe03b8e231b2b15cc721407780ee15ec6c6c5751e1501de03b94389b0b006c01480c2985317342f248b18042030a122c3d3242a179203bc24500ee2f6c01f94208bc703dc7a642cb803600a4063424580ee091416585e32845193602792728bc72f6c13185e301e636522f1cbdb04c6178c07983a1073a36a46e98dc90d560bc41aa45e397b6098c01f92df050a08e40798d850c9a36fa142d40b17b6098c0798dcc80ef091416592df17b6363477e8df3007650e42f180770c9a08dc13182848c9b189c07e83bf17b608941c987b30f761ee441c879310fe116c22e920d023a1944329867702861af4274819303f61cd434f91ff1182013c3fd81dd0ebe025c264407781d600ec03b8bda8bc703ac167803b17b6501478882f11d8201de13082370f761dec03b828581e636ca03bc04f02ca01da140c5cd0bd20e1c14242478c4e4842122d2df17b60e7c1d091cd28624e84310855b05de22c477e8f111d823b5ca2a83bf04c23a1c14882330f661eec3dc87b70ef621fc9098e711b6600dc1228ed705223c441d1839d059218342f18f0a848b2f6c02791dd073e0e840758077048e09141958339187a0e04326424597b608941cf83a1073a30fc625824505021eba123cbdb07460e74123832b1851178e37085cd0bc522c61d0839f27420bbc1d1839d007e22c445a87bd046e5034a2748b187420e7c9d082ef2862156c31082cf28a65144a2a8ea70ca622c474286e309023a62458c69307420e744588ebd02fe2352458c03f26e622c2753c03f17b650847535455873e0e8c1445451807e2f6ca28942184c2))) (q (q (ReplayFast.packedGroup 6 0x2044459944d0fba120c1e98e02a89b14dc29f944ca8df00ec7a3546d8b1a162c2c281f50e4e0c84a338e9f28da3994a378035257236e2a37c58d0b1651b473281f50e4e0c842c292b928ce3a7c2c5858d1cb251b475880fb28d237260b2858b0b1a14dc29f8dc9023a380c3c98483116651343ee546d8b0a51ae293852907dd51a629385291b724b4c6d05467890e3d1c2c6858b1cb214dc29f87dd0d2e12147019463807e4b7272cc5270a523b149698e58a83709941388da0a46f194c01f92da9e8f149c2948f469da3028c1454e01890e35da596c04f246d05f60be80f3165935de70383df1bba15bc292852928ce35dc706941b1bfa513c20994651bca10746fb82931c0200fc768541b9bba088c6bb83df0ade519c74f8e0d28360ef443892130c2a1784a3186df1bee11f47004d77a8ce35daa29c5250a52514aa33c5cb0b9a37f4a278de49aef35dc2378dfe9aef37741ef872b0e3214946bb8df709123804a328dfd0982187c30a8d44a8cb1494294841b082535de2b7803f1aee37f4a278de505261d9e3b383d29aef088c2b78e9f077e00fc1e9880b0f5e18c46f4880f2426203444286151ba616cc1498de504de09941388ded1bc635dc6cb54638f56516640983caa837149c29286270c5237fc9b18de8a6eb1094699535b8b961eba7adc2270ad2506a779cf671eb61b947794d7b9e7a13047a54bb39af62eca95ec44318e94a162428e268c971b7c3254d818c4e1942577c04f15dd35ee6bd84e71b0148862128e409ec71634027826b049122462b788909ebf15bc11a4f558ada0f4a540c5270a5201440278a809e8f16342c58f379c224b4c7154f23841a1d1c94283ae9e13062425e4eb58c2a178274fc5270a5216342c58de325a637ea701c5270a5216342c58d919cc64b4c77b4d7780ba0c4415682569adb01740464a819cf64b4c79347dd8a4e14a474092d31e5518be293852526e913be29385290b1a162c73792d31e4113162bd87dc884f006c95e43df9ec63c2431784871c0600f423f8f55079a202c41c881708de3d1c07e842707be3cdc24ac4c1084a11742a283fa87bf3d8c784862f090e380c01e847f1eaa0f34213880d105e202c41c8815150248840a1846f1e8e03f41dc8d910a32513c74f8227092a13bc29f83df07ba117400a84c5012a1e341038203089513be24a8f631e121494a278e9f044e1cac38c861f0c5e11bc7a39221090e380c01e847f1eaa0f34408885d10162a040a180fd0772364429185190a524d6c6b684ef1ad607ec0d880d30f1935b629285290dbb35142208d2e892b3d8c78485251ebe15cca278e9f0b9a089c39587190c3e18bc2378f472442121c701803d08fe3d541e68427092a2034417881110ba202c41c80fd0772364428c85291e464d6c3d7862d0dba14b475a87110c2235b236ec5230a3214942768d770dba18443884f23892a14fc2c783dd08ba130c388852d0c2e1122213c62f08fe3d542378f471e46109c2608b4d1e6d109e29485271e464b4c73a8225102221744058839102e2a0491081431ec63c2431784871c0600f423f8f5508de3d1c07e83b91b22146422e85450c5a18ac24e884b10922d3479b83fb0802034c213809910f61e3429681fb09dd4d6e910862f08fe3d542378f471ec63c241dc84c108aa3cdca278e9f1ebe17342b987aea4433d8c784862f090e380c01e846f1e8e03f4395871924423cdc7af861f079e202c3b0883908b614fc9ad8b4d1e454d6e9ad83e0a77b22f443c535b8a46149c69d84411a7948867b18f090c5e121c701803d08fe3d542378f4701fa130422c91e510220f327b1c4830c5d3ad6215852d0e21390602b859307c92d0e3138b43241918be7b187210e3214943178f0908fa3d542368f471c82106c79b94591ebd3906292852908263cdc2608ba98a4a348a428c5250a5210942608ba88c5f3d8c317803d1c0611c47a386270aee12047aa83cb102221fc9108f5e8c5f3d8c2bb83d3102221fc317862710a21942571c73f0a622b8c34f4855883a4ef2428c5230a4e2a043fbc15b1dd9015602a875e8c5f39047b1857707a6204443f880b0fb620545408d910a4e14642928f47078e49dc75a805308e2380a029c6290f2a15dc1dc889b01f6194c32881fb032618bc16b82d509d2131c1c3814110a221543f187f70f1a4f0c029935a9c833d8c2bb83d3102221fc40a879510161f6c1dc8a811b22149c2928e411e8e0f1c93b8eb5045218a42358f5508e2380c44d80fb0ca207ec0d882d528c213ac32954618a46149c28c85250a5235cc6b5814527a6034ca2dc8470f1539067b1857707a6202c41c862708ba03f47018e4109023d52975c143040e1ce497585309c833d8c2bb83d3102221fc3138e411ebd50c619d91fe9ddb1a4c25e4e418aee4882540ca811c81000e2e5883d23ca209c408840100060f3a540d45b1e1250c47aa8a811e6e3d7c2b985cb007e0f3c40792131dda1b9414b85e8a8bf017c93e545d809e1d7aa2dc46d1e8e120c7b18a811e6e3d7c39087190a4a11f47aa94598dea130436f8d48a8af172c26083faa6c3149c2949360a8ab1da4408545181d60b0a540c5270a4a14a45408f4728a2380c08484690ab6514e0528418a8a3149c29283c515023d1c93b8eb501f614a42098f5f08363c246e5c57307a12a0629285290826) (ReplayFast.packedGroup 6 0x2d0a902c62905a93d6e29185251a862e642758d4885a303f416847658882318231bc5270a4a18dc2344495890612543b28f0e9e6f18e43394e038076481411b47658b56380424a84831c4e15bc1e887652896222c3de803b11491d96a2684951e6e11bc1e881e703de045c3b28e271c6e51942448e311c7a072472888508ecb045c24a846f001e0f440f381ef04e2380c3b28db71b6251942448dbd1b8e07240da88508ecb120c3b28ec29e6f09bc2418e269dfb4a4408f44958ada11bc24a944d007a0f4c40a87bd1dfa51c471b4efd892a513401e856d07a620543de800f08de380c0b08e369c073b243b28dc2892b16ac70084950ada003c2d5803d07a620543ca8efd1c8e09c41378e031d9d3c660ad8d6c9dfb15b401e83d3102a1ef411b8e469adb01046b64e678f5e171ca2944958b5612542438d77007a15b41e988150f7a1e5407e800f1c0611fc08f81611ca338f40da8e209c071d942438d7701fa3674701815b28dd380e3568d918a46362e29384bc8ecb01043b244958ada003c2d584951b1609bc1398d9d00820174079808702b605fc9718d769b17003c70e82711b56236602084ef80ba32fa24ac3d10ada16ac2438d77007a0f4c4068885289506c605182ad050d003e2d5800f1aee38442388e6b0ade088c1e883bb01a206c47408627090a398c27783d310161ebc77e8e7a836316ac700800f9cf606c473583d11b16398c277856d07a6202c24a8e6f08fe3a0431388d91cce1d841dd80d10b961ebc0078425117d23661e883bb01a2513c7288f5b1cf512561e88d8b1cc613bc2b683d3101620e440b81b11cd623646c884951ccd36466c58e6309de15b41e9880f2426514c73d85c70c2a17843728e5c9b1706c4735847d1cde0f446c594651ccd362e2928529084a130469741b1836211b473141b187a20eec2b684ef07a6204443f88150f2a202c3ed85270a4a0f1c93b8e550452114c46c8d8b0a3211ac2378e6f1d0218a40d848d98a4e149407e80fb1cd64d8c72a47dd8052006c05f44ef807e38421e8c4ef0a8106c644d92dd07a2194c16a81b10366014c27594608a83149c2948f3689df16ac2778d770a8211c4a3345418a8251a401b856f044603441df88d90fba189c6c88e651c061ebc3d981609c07171ca298e031e313646293852925a623643ee8627077e15bc11180d11cf63bf43d788831b213bf62e385cb28a6399a46cc3bf09de16ac6bb88d9091e190a46cc54128d209c42b780d10a4e14a446c880d110a364496994491e4d36462a0946904e215bc06894491cf5190e29385291b2113be93e80fd01f63bf4a33864309dd49f62a0946904e200dc2b782370f6a22149fe815b01a2148c2938eed0b691f9e18883548a834d8476e927d26c215042a980d128a638ac78c856f1e4e0a5c6e98897111e1ef444285b30fce00ec11c527da6c218547934efd8a4e149407b80fd08d2519a701c5cf10c23a3a3f3c5ab1aee3994137817d1cb11506a2f8e2b0fce13bc2a08e5904de15bc1118b4f28ce0efca2f80d10b563bf4747927d1dee519478c85cf1c0635dc24787dd0c4e1ebc3d98edd052208ca93ec7e709de150472c826f1e8f15bc01f94329dfb1f9c27785411cb209bc2b7945f1cca017411585ab1dfa35dc0218107014600c41e094231ded3bf6a2f944f1e321f9c27785411cb209bc2b7803b046e1eec4098e0307a63bda701c7e709de2d3ca3385411cb2517c70184830c4e1f72701c26f0ade00ec11b87b304462d3ca3383bf01a21ebc2e58f268fcf517c732805d03ea1c9c16787e7064209726e4c7db04521ebc16b85c71df91f9ea2f87e69b1f010465fc0f301151f9e0208e650ecb01742d6c0f30312021a2a0d45f28e513be29385291b9103462c5858d0b0a16ac3b280d11c0651ac732853728d213bc2428d768a6f06240228d6c89df00d42c5858d01a2380c23694670b1a162c0688e030b0a51ac76e85410fba14dc2a1847d09dd150e0da86e31685150606884831c050586138823681a34d3401e858b0b1a1d941938d8f0b1214dc29f85410a86161429385190a5216b43ee83d31016205441c87951e8e4b4c93e9361009651a43f38e55169e0bc4a3380fd08ba116c1e8811f0ebe064c0a1849d02c232fc068945a9e8f4d3401e85370eca162c2c685ad0fba0f4c40587db064e162429f85851cca3d1c95c94690fce3ac431c82f105d2008c12e47e7807a0f4c40588390fb603ec1e882d502ba0c3c3f3846f1092519c24e845a9e8f0c0c1888eb101f60b522d6d34d007a16b47a35475807a0f4c40587db01f60b549e183d09b1f149c2948d8f25a6362a2d6c5370a7e16b29a6c58b0b1a14dc29f85ab1aee3d1c243803f0fba16b696e83d30b5a4d32617cc2f046d51ce732805d1b6551be01d811ca8db203c74fd2130bc1372675892d31ca91d962c6858b1cb251b45a78e9f28d21d9401a946701fa3722a33c5270a5239ac9698f1c8ecb1d94a26c5ab1c011d962d5876528ce35da3b2c58d0b1639643ee86971d3e51a4139803502ca3724006876500f93a7e38c85230a4e1c9c2d5944d1d3e4dce35a84bc9d3f162ca338e9f28de163472c85370906380c9b9946f0a6e3d1ca38c26f046d32fe2918529197e11fc27384eea89b51b45a7858b26c23c74a338e9f28de03f42c68e590a6e056c08e87910f26)) (q (ReplayFast.packedGroup 6 0x4ae65cd92dd19f1339e95c8ce706722c5aac0c20503fe2b4a3f2cd0b0fca3432abfc95909ce298aabec745075d4fae2bd93eaaaf7110468f47e588823412153c30f0fca0a9a450c8a10c3155c644c8618970f55c45c3837d16e155e63a28618aaef199435a5575880a10e2ab9c7450c3222a497a557187120dfc628556f816602e48ed551fa58a547c9584ad7aaaa08140ff8ad6aadb118c25e44c78d7a064c27484c6a9cf1c7c0d094e706f5339e95c8ce6aad74f246a6436783a20d9aab4c4fb0de9559e2218d0485e70bcc34e424b80ae092a90bc735242d1f963eb87e4a7030bcc9c046e791021b9a9add35b0f6554e609692b4954b0b6ca9c8376954319e419683aa94e72a94539833906662a82552caad14fe0cac552556587d601aaab1d483084139b600b8e6ca6631c7c38b9330aa5f54bc59b48cf89d6233aa73c72d0e56042ca7346c1872e1b02ab0c3811709557e37b847f0df5557631c82e8aab7037421c43ab8e820eaaaacc0d900d548ee01b923aaaaf34346a88339167155561068201040e2b42aa9ccb5195e139465655518b3e0fbaaa7cb2903f62e3aaa6c7410e8a3542aa5c66d289955262b99272aa8f028404f81f6aa8b012405f554380c60fcaaa0c5d3051554fe05581f6aa4f4764a938030aa7b06fc0635251859e4942a9dc2db256254e60f48320aa6f005c01080c6aa6b14249f2450f8a1e4f92a99c02107e504fe09f83248d83146c360885a9973139465c53d589ce064c8fd479f89d61e7c9ea553190922012a97c441166554b633786f6aa5708bc192499b933a266c2b2529ba5362ef2a94c5970b7d549e092818a8d430d043505525828219e4a15552396ce0dfc618552186420c7c0a99266aa3f06941454c45988a47eaa8ec5110de91196232840509b104f6023813caa37067416d8376aa3308ac117831eaa2f174c76855158e3e1c5c37b54678c0e519aa89c01f005a031a4d4c50511a526461e383c3135236244c85511922624542b249b7936a26dc2b24701865a52b2350c2df26751a7635087010d39543e07481f695070804541550d814e0a2aa85c1e9094d23361c583391199233e46793e6aa07540c25e550981fa380aa83c46d094d54161c68b70aa07117c6c4542ba8561a6aa80c029004603a2a7fc2db104553f60ab83248ddf07ec39a84eb119e1bba0a2c145093553ee1a386b48f3f1e7c29854f980be10e2a7bc2db05fd53d61089470a9e713ac1c68852a3fb050419991fd295953c608b8490a91b07a41924775828252323b1c07b0eea1d8a97fc38325fd53be33b849c961f02842a8854f016e2c3a93ac05124ea51020acc10502b153b61b581f6a9d719e4199869ea9d319c41ea8582a9cf043c0fb54e581ba53928fed1fd02d1539605080a528e2530421c51778dca1b848bb4fe58afa15fc7f254e388be12f29fec5510a9e4ff2a70c4930979537e07e845aa9bb055c19154db807e08daa6cc037007e3eb2a09d4130f6d47e68fc93d8a9af0e34466484f909e1ffaa6ac4411791534e0c987a5274d534635985c2a99f1a4c2e153479662340c19c8d2897f312f423584a697d3343466e832b16712a4e3a09346951f2a4c5478a9188822a42576caed17f20cac5f454cd86a2023a9a3c205268d532e9be84bca993177c69554c783520deaa62c06924cd52e603294b89ec716347b187bf8f7e16ca1d5c3ab29870bcc34f54c180ce128c1fa54bf8032008404654bd8cf2050492a52d5802e4b52a5dc6df18e152e618b825ca96f00d47c354b586660cec5dd54b397762f341998adca553041409e52578a2214540624853a596495c4295275a55201ea360c6c124e952c60868468a95f04d418054ad8cf21a7a93cd279241d52ae02f92a2a953107493253bda77a1a7a450c8bd1141529e05180c2a94b31c4627838118b1528e31480fb05ad3d367a683d2a9432ff41c78b5aa93f03ec902549d80420a2a6d9c54d0a920c446d9802305d951f6104947c8c9715c432554498ad25122707c03b1c1d4f5610093d4a7231b4c9c840a9874602a242dc20110b54d36273934c82c315bc0b0549b81e64eaaa25c03b046d4ba62b692e8a4230e7c90853dd8ad2512a6e9c5691ba5397e1cd8e5e9aff08646bf53078a224c1a92ec39b24b94efe34793be912300dc4484d9584d6365298fc38727b94c560ff931e8a03140498a48d38436234a463c227118d22de11188b690a71d1c429524d81ba4932946c74f2519475e29291d69ceb003c73a5499807e0f4aa4bd497293228341bf8960a9330e041c6893ea92f27bc5108387128552562b688caa927012420d92fca92315f435492c2a91f165c2cc87309d4f1674753548989fa5222a46c6790619522e27b9386a913117ca434ab39a862acc2218d2ea90f067c26e548588321082a41c5d10831520603181f6a8ff111c693547d874e49a446b547b842203640fb54798b1a0922a3bc2ef039151ce9b382eaa8e314a406e81f6a8d708140b353bf88de4efa42dc4e70a6120f642d883ca8cf180c2b2546189ea10149cb853503be078c26f871f23d94e1610087472709517e05684cf082d516e051828ca89b1c5c38f86f4a73314949cc543384260ed29fed1d903154d360c9934ca6bf08040dd534d840206f296ec1ff26bd4ae6196832b16a549f639f9380a4ef10946ad4b438076) (q (ReplayFast.packedGroup 6 0x58e66938d1f1a4a58de3ab921a8213148428f8e4b0af658dc6ea81091e5201441f187611016232ab19c5210a3658ca084ce4b2c6e3754b158e7f00d20f0c11585210a3a4f3440588171072011c0848031012602941fe8f3e8213147428f80f7021211647a756378086392c290851b279a202c4068761105e112c075817f010e58d6290851f0096017c1f18f28ac674f3431a844aa703148428d9380ac632034417962f889258b630a8f64ac57098c96d56298af61936131864cac4f121478956258c620b52b11c5cb080158865578d250886347aa56c23d295a09d43e488c2ac3f0e843428730a863080c03a94309c2f02bc70b561580d25852b0ec5b90b6e1592b0dc1e30879470e00e802b0185097e8e1825eac332c2cb0bc075153958562d383f29907154c2a585c095a715e4641463f96ba01d4569463b8c7e18ec3985381a79a18d422452f196622abc03a8bfe8c6b20c440746338c6a18cc3984dbf84121d049c083ae8f3707f41c781bc88cb1b2c2324681a4b61b442ec83788c5b035497844c38e8e08341d78801117a19dc34f81430d020ce433b8747041a146c1ca84410c263c8c1d788010ffa1e64423887728d653bc9e9862d098603f40288dbe8d030ce43cd467f8d0219fc2b256138eaa0d34a1956118cee1a7ab07c34f0b8558361a4932e8f374eec3cd9252a9df050ca774723882210fa351c33924a512960158416810303742ff91ed249a14a410880bb010214a42ff87230e96187c3a58d9f0949020639485a30d46472c92d81f70102475a351c71d0e96152c30f85c10d461bda391c74b0d8a1cc4363925a894b1c8c14281c70df50206252806707e901fe040800100fd582e62b833718d558262d18730ac0f523c2dd560584560ae2b01ccb1153a58062228ca8abff4a6415c535da6ba0c92afec20923a157ee0a5818aabf30f141e08420abef018c21b55f58be221daaf9cc352be332841c58cb4abdf04bc0e455ed8116016402f843cabd70a54851406387ea018c8f6439398620e4c61d55e980be022aad4c3372b51530ea6183ae86cf0d2ca19430d90021ff43f187ed06ce0c32af3c6630d6956de33194dd8a2a1bf29dac71f0e26187a97ac5150fa719bc37e41d3822e4b220e6c5b90b6e03220e5c37d04f61d142f881cb055207340e993b483971f4c3e887ef0ffa0da40e592f4824312541ef411b8242001408d4b17866a0ca458b54c59a9e342c1c68b9a968715e45a142478ae2091a9b6c57b2b6d1dd6199877482c300dc0b046a18d121a828efc68f29b93b062d394c4885f14842174d158786477a671c5291d810a0614a828099bf0e8c9b64ccb8c1617fc1624c59866a316260acc1519be332c68a4cdf86520cdc6714ccb8662332a5f0cbe119be0cc419b8cc899bf337c1948d0eabcb352c6a284e71739578e39f8530a42b178490a83caabc31784417888eabbf006c011808cabbb165c2bf85bea5fb107497e55db8f8a2002ae3c10f035556fe02e95b4a5b715eca11504589020bfa809d007202609948224c138aee00f496d8654981f303c6094b53866e2d4a882d5c72b7e09c413191048b43168412c55cdab9a55f2aeccccf065e2ca2668ccd1065e2caaaebd0eb1f7a098c8444be197e2302c1968be0abab2fc4605833915c9574e849829322311d96634876518cd2fce2b7805124712f8e178832495cf2b9c5f9832b17c5305660a8bf3065a2f8aae8cbbf15ba0ce45e654d5aba24254a6a8f92aba35744a6a82611f4957467e5826321e130466088bcaa9ab09b4133906c982353545e24c0f9822110460755cf82861262addd5bb220e43441318ff8ab7756ec7c982651f4956ee13895ba98b73ef4875826b22b52e1e5c38c5aab9b22a4abc55cb97e22f041c48b5caa5f54bc59c55c989560fbaabdd57b1a4d504604d9410ab8f3e847c782651fe5571610d92aeab8709b413190f2ab83099c83755bfa19609ac83452c7a3b24b1a7d1cfa306b156f607e9420ab7741b413590d0ab73013c0289066987f0cdc1988c3ea0d70c047d1c31105fd122637b84890df53e668358f991f223dfc1348f829f333e6413782611f453e667cc8fc8a0d756e4139826704da41aaadcd5b920c209ac84955b984e2098c87755b78ae615b486851a78ade15d42bd91a6ab6b16849334f9984ca3e62ad9d0f10526435aacfc2632b3d56c63148652ab5f3ed41328f96ab5b189c32955abab563f647c282651f3556aead590a304d6418aad5c26304e243e20bbc17707fd5676131959cab5316bc17955a784e248e2ac5c37f2b1554b638f87172a595696301925b2ab5568e6048c010882301a5bac23d16e94386870826b04e2417a870d07d04c64382ad0c32d1629567e0279238ab3b013cacdc575247300dc91c8236ab3342bcacbd12b0522460aacac051009e4402920c03d24813dc601d8f70ab2715d411b55918ae642c2ac7d06b052643829a5cfdb233242948c18039292a4d2c0b04c5b98b62e3aac6cfa905263e0aaa7d1110526422aa8ec66f2a3933beac68b8d18ae0e0c6754ad795ae553a62dccef0706316aac6d58d07120dfc626558d96d60df45c2558b8322312a3b5c09b0ed556261998cccaa0f541c25e4cf78326064467b55878fe61f5c9b25585840a0ce4abe554faaaa553a179c74105e60ebaac1c67707554b7600e802b018d) (ReplayFast.packedGroup 6 0x6b4075829301223a72021c015009215fc7ae81090a3a146c12381ad00863d4c36f878309e2024c05288571e6a205cb1140438a3a146c0218eeb0dc2359427b8d688f07148428e851b0dbe13c442c882f245a112a123c015009215fc7ae85210a3a146c0638093014a3cd42e58403104a20bc3c2844a802b1e0c00a81091e1a38943e288ab111a091c77c85cb1db20a5c94142478a961dbc1238efe8f8b152c40b88392c5a3be43b787a088b3116466a47a188ae3bfa3c1c01502123c3478186df0a42147428d87831df21084b168829104a217441784f1089606b43c2c0eb01891e0e0528015021238943c18db51e063c3436f878524391e0e00a81091e063c3436f8e250f061e1678685210a3a146c37e8ed9052e31fc63a946118f51e0e08480151e06152c9328f0d107a3bfc36f8e250f0638944158f0c8f07152c2b385210a3e3bd49dc80511da20f8c744881b0b9a0a4ca0a459582123c0c2ca8f0c8eff148428e8ed128b647d49058d2e8e1f011c06145dd814a030a2cac5210a36185404ec449106621742d640158212159c00a809d0796202c6ea83e087fb382c0ed43e1901620343b0882f1cae076c7a48f25093e07640768421061f101408041db8a42146c30a844883b3147428f8d388203148428f8d2c81db147c690409d8212159c04e845723ca20441e5409d82120054290851b013a483c406882f089218542358f48813b159c290851b0796203441784490c2a3d242388e048087147428d85030f9e358a00ac1090a96010c3c1880b01da205c00a8dcf1b3658b401f83e11b761dbc6e0401589c62034417880b102e47742a585670a42146c01c8e6107fa58b42258449002a38d43b78e2e802b005403892da802b00e440a87bd2466138c3ca85670e1a07540e78705002a22dca1392db0bbe01d460987a10235005628f880b0ec214841f180eb102e58b401c88150efa00543bf93e300fa098c04e86290f0a1f143c380a501463a4a04ec7f10a3e1d8429083e30f7a48cc11187db0772159c387870d0e1207540ec809d098a0a4c2ee83690f5e0b4c2ca87e9061d027628f87610a420f8c3de88172c5a159c73083b9098a088c387870d03aa07640ed82930bba02743d7875f020221ca00ac0eb002a1dfe03a92da802b147c3b0852107c6088c2b380391cc21ef43be83b90e1e1c340ea81d927c601f41318875098a17743d786290efe005404987870f8b37e46f58de724de37823c3c1c727191e1640a87bd1cfd0b4e31482d287fb152c38785210a3a076c3828e452702392c30c83fd07f62274005809b0a7a1f4475082a910c239e413182488f07159c4658dcf1b3600fc1e740ed902221740768dcf0b5a3712076c0391022217440a87bd01da16b471d92331dcd03b628e851b1eae13b43718ef08087042445385670a42147c021804b00be0f2c40588110ec220e442e83e308ae16b478d8f1f08ea03b2021c5670086202c1e540439072115c07980ed008605fc04340ed914e205cb16854b01da38bc71a8ddb241e204442e85ad0ede38ea126c29b058d03b64539633270200fc9e688150f7a48cc408885d10fe1e548ee806d0ace1c3c28e81d5039e076c28d80ed0f0e1e0c3c287c50fc61f443618e7f05523b4c2ef92db1be2304c2768653037a14fc314811f02361dd4006833b049a09da769d3cd102a1ef445b8df09cff0a4c26248a780da1c3c0e781db0e0a3914b1993810c32229c3c4c78901d939861e992a508ad392e7ab8f3b0ede3d22705c6350795091e1238ed888af189c28e851f08ad37d602e8ea6907b147428f86270b5a20f422b45ad8a3a146c2d64dd58c4e147428f883908ad20ae2b385490a3a146c238849f1bea3354940803b1b6a3984131846b046e3c0c3dd86df10be13b21f0c51d0a3e189c1f083ce8b5b1b7c276445981e612b404443e1a54a115a084c5ad1da604247b08e7f04de392a084c4591e260f846ea8045021220ac7054e7f8212382c290851b1eca18542b48449106e1ef4a258e4a87c316b476984591e26042470585210a3639fc7b08f3f08921834725962f104215fc1f04f3f8b5a3b4c79f826d1c953cfe41b877d105a205c73f8f610b5a3b4c0848e0b02ca00d422c8f130a42147403e800b07fa367c20d8f3eac5f1ef401a826d2b263d92752c09f014a47b273fc5210a3658bc22c96311e2516b622c8f130b5a375473f8f611d4a58c641688171eca58b479f841b17fe09c4725562d8a4214742e583fa9d4b39fc7528f60ac4f01ec3be88369cff148428d8e7f103620c435984491e5318342e14e7f88b23c4c2bf851f0d664b0c2e08e7f0b3648fc79443e187c216fc2cd8f28905715fc41545adac4e20b43b0963508b23c4c02285ac9caf148428f8e56ac4f148428d844b01d64c8a752c51b0a4258ba22cc1091c1600f4290851b08b2159c1e98815101a1ef441784490c1a589c7b08f651c965344769944b04c209b473f84c51baa017475382931d49589e28d85210212382c01e84590ace58c41e94f4f84de512a22cc1091c1611647a7803d0a42146c1e6880b101a1d8441784490c1a589cb168f60ac4f147c28d83e11e52166c24f85bb096a34ea1f0c5210a3e0f842c285be88b300f41e692a508b120ae7b285210a3a0f6420d846d1e7e3d3c2e583fb1056116628e851f01fa1162084c1092c4d))))) (q (q (q (ReplayFast.packedGroup 6 0x312a16fc68906460c9416f835a987b013c2b69272985f096412b855329391c163aa8704984f145c37e4c17850e029ca9f4bad8aa6156c1759520924f142410f4925924e24940184b0d99660ce45864b35840a4e0a07fc0ff2c4905660ac81f695fb2bf46388381189d2bf61c5837d1a012ac62bd856f22c5229e2128176912b15642a885bc8b77154c2a585ba90b308b4b02483b8d0a0c8241ac2dd063920c62bf88298b3617023f5c2651c1d1e9603b8ead1dae1e941af940b1d0d1e963f58bdb073e0e8c3d28c27047a2ef23f5c3a1073e30f43d2ced71c460a5c785470d8b1a16ca2f4c39f07420bbc17245378d524c02270c5cd0bd1003e71e870d07be138429b8f05001e3c849b08dc711221edc90994651e66374c7ac400f8e1a003c1ef85371e0a519479984e11eb21fac6f9470d8e1a148c29487e91e421e946e3881b81e64fb23f4c5270a5204023d2c5371e0a519479984250e1a14a469985371e0a519479984250a4614a469885371e0a1e942bf870d09c2111c5778e6f0f8b16742df470d8e1a1e962ba8f588e1b183429b8f0528ca3ccc270870d0f4a371c01b82350f6e484c90f8f588f4b14dc782870d28ca3ccc29493611e421094600470d8e1a003e270800e8e1b14dc782860d28ca3ccc02484e11eb2172c2f2888d112a1d8440b88350e1a371c9b080f31e42022c212805d1c8239ba386c5371e0a519479984e10a4e14a4131826d1cde3b2c9698f21084a1134a0880eb00ea3a6c15692a105860d1457e47098b8e218229bc5371b8e15ec27088cb102a199e3de84c48a6f15ec01f84e10a6e003c9f4453781e614a42bd803f09c2148c29b8f33289e3a6c7ac83d3101e484c5588c288a6f14a4a5585371e4119662238c168a6f10949e6880b0ec2205c7208e6f0b3a01749339411055a3a6a0bbc177279914862bc8c2f2b5913de242842089c33ba414b8f58801f0f7c137827104ca3b2c6e3800f1cd214dc78244498c4e1172060c41b009203021fdc4eb04020212187c19f042a13dc0e441d98cce19642b2410984024c12080c59b07dd005608484a9002a04020d3c1a709c1075638686e8839f117c26d4109802a148428d8d3081db0c3c21e401583b203b42248015039e117c08441cf880a03b41fd4015839e03b428d851f0a3a35cc00a81d501da147c28d8d608e0b0d1ca1941d5880a11bc08441cf81da146c28f851d1ae613ec27e8d75175a073c1c78c76839f0054076851b0a3e14746b984fb09fa2eb46ba84e30c8a1c240ea81cf0e0a1e9437541d988fe0052076c4a903b2518407647a1867e4a2a3c1c1a90da60dda3bfc351253d1c36468880723a11b2e2be861e8b5b0c9c1da45958c0e0fa421e44e1834600c2252c5ff2a51115e2528564861f07c425341db886e10e438f938a8213136426d871f272502760d49340802b0c3c28e851b1a860c3c290851b1a6200540ed830f0b2a146c04e8437078628cc270409d802a076c2ca809d0212147428c87170e3e1cb42ff84ab08be581c26c8f351e8a11f422b8f0700063d722cac51f0a3634ec187c4a9061e13cc0ec430f89520c3a270c43723da127c1f481eb09c213c636586cf0ac90f862ff91ec83b70f8425481db07f5132e2bc86e32b590f8628d851f07c2076c6b043e187c20c3e04e870d039e1c1428f821f1a0e12d425b8d3f09962cd20edc4f1061e076a278c1db0952146c20285211a61076e0ed81d889970ce4a6144498a3614746a1440381ba10f21fec5771cc10f861f0851f0a360ff42798d3a87fb07641f0c3fd07c2107492d43fd89f212a41fdc51b1a490f860ed840b081e148428d84a91ab1076e28e851b0952350a04ec449013a100c08483e107fa132c77c81db105a20e43d0849f07f5132e30a88a6889f0ab4760444988fa027622783e10c2a0424290851b013a11b47a18457107620bc224409d87c2185408485210a360272227c10907c20ff42ca440382120f841fe86150a42146c2018ef510b2395a201c3e10c2a0424290851b08da13c4416844887fb15ac1fe43fb8a3a147c20e84cb1abd0f8608483fb0ad60f8478643fb82120fec41491e50f890fee227841f08363cec2018ea10a4214741fd85c70efd13c63b088391cae115c78d44599062206a227c44f002a4802227cf0d021215ac1f0c3e11cc200fc72243e18ad6113c27183e10795113e7a4846b1ead100e290851d0136173c2014043808a017c22c4015802a042402187830ace1fa423e8615114e13c42d680490a42146c71d8f31014a31ec3dd8835245a113a63dd2351dcd31d629e85e0914f148428d962d08922276417882489e31854290851d0a361b7c224882d106620bc41a881710ba223c444962d09e217840d6853d2892524c1388e2e8b5b1854290851b083e106c224882d1066205c42e962d0b5a3cc23c1c04302121e0c00a48758bfe20f63a8861e8f071fa430a857f0a92148428d8783083e106c224882d0ec2205c72b962d1b763c5c7988cd5107a127c7964873814a48723c1c6150f05216640d883108911fa67228567090a38143f48f4f02c23b346e78857831220ae079808e8fd31ecc41c87c588ae11b47a447838a42146cb1c4247808a57a2021c0150afe38fc7ae85670212148428e851b0092010c20f841b1ea63cd436f962d1052209440b885d105e2234278844b115a) (ReplayFast.packedGroup 6 0x362419f8aa513fd032e38a83270666057c06589bd154a26ea065c715073647ec06580d5239227ec55289e282d3257c49b895312b623341cd86bd2be9057608c89350232191400189150e720e1c0d788ff257e05740b488e712d203341cd91fa82d34afc0ae82070a62219c3cc88e1138e23b419d807502d123fe016855d04360ed4145899505e20dd2470c39b040e14c443388bd0c8a4afc0ae91fb0196033406a890911fe0cec34e8ead0b5e241a0aec3c102ba3f7c7348f8e872f14ac1cb939d12c6245432286b707f61c7c38985610a9e15742ab8935071a06bc50789b70e721914103853110ce22f44a4869b11c20cec1cd8968929319dc33c899091c3081c2988867117a0f0c1e2869b064e057c1da91fb03c610fc4d248cd87860f1c33b86791dd10e5e38f86b70e3a1ce428d83c3078a0f1c0c681e903d6129c21f839709d6243c4af8937129e2534103839b028619dc470439787861c7c1e281eb087e1c741e381e9094e077c0c687130d6e19141fd8397141e4b2c1c68867121e257c4a788bd067249f21cbc739076a0cfc4cc85610a9e15742ab89352a22269462241198c8a046439c852b0a360f0c1e283c709d62984487895f013a4e7426c8207128206340f481eb0e3a1adc38f8397087e129c4a6894f028619dc47089370a1a233419c8c5491c317dc5b44119805a1574470850d05163a74001c3c1078a0f1c1fd86b70d7a1ae426c8a6512a624a4377811922fe46248c7800308b923861e283c7041a0e2c965808510ca21bc35b86bd1102201c26c8f1f125116b6217864508fe0f041e28e930b5a10844a445ad822e1ce41e183c50b5a37bc9658531141e082c10388e101760b04aad8b3e9bdf3a4c39c802d0aba21944378881100e37bc1038f1f0a1a283c1458e79033a3c4c74e86ea9e3f0e2c4668f0714c937be74989290d7a1bac1c2838b1242283c52dc19d1cf116b6afc89a0885f11fc21781390b5a296c81d8e9309ca26b252dce930e721914016855d207613945328929040e296c19c850d141e271473c819d140609ec145901894b70f0c1e3942d2a4a1b9e52d8d8913cd16b674987390c8a00b42ae85ad070a0e2c2868a0f051639e40ce8a0312421af42728207203614c414a86e710c916b674985ac9293139452345ad878226b42728f20885f121c21743fb87f60214103890e885f1ce429583c3078a0f1c2d69037206a37bc81c903b09d62984487939d09b2081c0c681e903d61c7435b871f094e10fc4a7842f129916b6322852b07820f142d689631e3e10844a44f1f8782410c1c78f1e9e43410c78fce69201116b639c83c3078a0f1c04e939d09b2077c0f4871d0e26129c2d683870702243c4af894f141e050c1038677076a0c9ca1545ad8e72282c490894113fe19dc0a18207071a50ac2d68a0e9e370f0c1e284412ab628b278bc38d189d3c4e35f86bd14053c3609a834b05ed3c2e39d83a89e0f1af439d86ea9e0b0afc0454f0383de1cc277cc57b29b50c7e342831e9dd706741b94055812e01523d6c2230aea172c3d682389daf1ce49ea4a67806e15d47278234944708141794a1f8ae6232a50bc57b0469092e2c9824a93e71c7437b49a5934a03544c5499987320e6c4dd494587860f1474d450d9dae143415d8a23128a299c50f8ecd142e0f0c1e289990bbe461c212918c928b14344f98ed70576288c4a2838f1331299e15f850c92c7298453389629daf27cc016801f018e284e1e083c50a2210824f9c50d057602ec50948fb89fa3a4a286ced711f63bac2868ecd13e63bac016801f0a26030a769c31904b927ce4a682bd088a256a481c3c5078e27cc04e8a3091f706b4769450d805a007c77c8903017e143447d4eff8bbe4f9a77ec1df07693be676688ff057a11044834eeb805a007c7754ef5ab76441437295aa9dd757e40614a6d84264aba533ca6714d93ba649e8d89129d299e2738a6694c33ba427484eb14c13ba64ab84e512a53b5e50983c507823b5c2104ed985b60be276bc5131da700b400f80be9d9b182c1e183c501ce10fa765c1e903c20722756c3c3078a17fc21f4ea19d3a465c891829321413a7674e91f121993a761488297226d3a6e2ff84369d27067c9ce4e8981ce47ca743c2db107539fe81b903b098240e273cc213039139be1078d709cc30cec19b8b2e8c6b18d42264e57a01e43cc8e690e49c9753cc5ae4e4585b60d6a71fc5a30d1e335271ec34517bd38ee2208c009c6b1d24af34e33815a1062717c4d3092138960a083332775388eaa3950e9c170c6ca7642f585ea0d6a60fc54b2849306660c8443183d38168d3936d215e15a48564499828605a491384989bf31a0c34783569be70a2c14385d706ed035e06e80d7082937c631482d69bd715b42c68f4c9bcf03ec77e4b4788862d1a6f0c0dd07c1376e1988c94913f227c30c4dd5a5ca046a6e9cbc1152e01d457c4dcf8d1e53f26e3c2192bf5371634985b09b83175426684168cff16e433f4dbb815e17641454db58d0a58326cdc14128761dd26bac4e929a535862ff83eb08791dfe3aa877e9abf0cac9b74d3b8aaa15342e046878a4e1a1a69cd36705d9340631380fd280d068e0d1846709b531ee159926688770874052843b0e5a181ca724c77842207225a0c2ad1c6621823c6c39902821e3259fcb41167d313e39d819309d2)) (q (ReplayFast.packedGroup 6 0x22f40b387750d36045c9e8450d807a15dca0444af86ee0dcc217c5d71da110ae0e380a526710f166a78b9b09d2350a1e1d2811c7e4cba1e0c04501150dee00186cd0da25872164c93913aa139c4e941fd840207fc0fe8aaa837708bc11686d306f501ce07380dd058500b60ab868f17f1007e2bb83d28007000c25a8a35003e3c6c0dd401f947a00b44bc801f00e60b2400183c313be23e492682bf145a270406a85f7047a0aac3ea87d10fc61ff49ec88a3145e12bc51a4073941e0b0447c402d81d6000c0dd842e804f56cc830401f8006007c1a189cc803f28f42a7801f000600b41fd92d11d9a4afc013402da57e07c4756802792f2248c013807511f1009e16483c3078a3f047e184251459007e4ce854f0856007c013808d01d60b24016855d07820f1415f828b25a218ac4bc892329aa01cc8d483cf144e2034210882f09c63c8c228442b8006283c3aa850d08551ae61fd864983c20ed2315d58d1f95153e25c800285930b2400184b912450b2616483270a9e0e94315454f8a9e283a315c003141e17d63aa85ad84360ed22b0c7492aed155e3aa94328593000c2ab82c905860c9c016801f286602fa2abc50d0a9f0cd44bc42c98eaa1d44164442f896a28d2215c3b503c24b441fdc68506450f1e39c8530876f1aec35c87b0872f1924323927885f719e4196869a849316bc1d541d7840a55f20e9c507043d06ee47c8443088e28b44a28a3c8007000c5098a26835f1d3497d41958e7e216a0b4c5070df9057e2b5881d117d05760a1946a81970cec6594003939a000c25b8a43146a032c4bc8a3f0006057c0ae820b041a283c1b38759147a3c6c47c415f864e0cdc198850d141e4b441b38715265e277a0aec003095a28bc47d80030e7204d41e083c7146213942988867117a49f432284910a26289a065c947146a1ce4001820109d614c443388630fc61f44065838f071a143450792d104320d2c1da87150eb24cbc4b3850d147e270451e81d713bd032e0018135146a032c0af815d1461057e1e083c7092213e4a8940cb89d6080432280850d7e1af4481402f866e53ca001c0030196292c00180cb005e255c28995f881f31d64a1940cb805e251c28495f9144d00be0018a35035a00b400f80c70a0a57e2001c02f1486032c2758739040214c443187ed00060f141e380f902be143450781691386291c04e89f727ae26820b4c4eb0e72080429888630fda05a453289c5032a045c0d78a0327ae26b20d7c4eb0e7208042988867117a1f8c3cc81af13ce4f0c71294eb04d626020d7c33f05b60bea0cac4eb0e72080429888670f320f0c1e3819502ce4bac0a086e6832b0cec4c0416989d61ce4100853110ca1b0c1e083c3078a0f1c04e84f909224e7426c8117031a077c0f4871d0e2606ec253838713fe0ed419392ea82bf13ac39c82010a62219436183c1078a0f1ca798339149e299404e84f91416074c24840f989d61ce4100853110de201c07c9315141d057639c820103261e7a07cc1930e72080407c838f0f3d03e61d2850d09d61af439c819302d2057c2758739040214c4435851b074a143447580f902b905a62b0854f0aba155c4db415f840214c4437851b13160e6c06691fb0f1a050c4c8415d858226ca07cc98b073617c44a4887a805f290c06584eb0e72080429888650d86000c0178027005a007c49280f91252064c08c838f1229046639c82010f3d03e61e083c5078e027427c892109220e1c0c881170375032e001802f004e00b41e0801f078e032c48781390922144c49240cb80060f041e380cb12be04e42488513149d032e1038a430e72000c295851b07820f0c1e283c701961e5c3cc884510ce14c4271849102722334530809d273a13640ed894103d21c744a693ef094e10aca77894e8197290c00183c3078e032c6c4852b0979032e065833b066625ba065c2070e720f041e380f90922138c2988867117a032c7128119127903e608b813902ce050449e40cb840e1ce428d83b707820f1c3f180cb01f2057c0a086790eea53ac9e181670d3608a407d856b04d616340278117006a4834248878f09c647743ed87af0a6251e40ae88630bea4fba0afc3c1078e24f409c84910233144c4f040f98c56191c34d40cb8fc6081c06581670282277a065c2070e72146c1e083c7022e00d424884e30a62218c43780cb01f2047c3c787db023228c40cb89df02bb19e43ba8df10d3504661db83c5078e027427e894111be24f40ca945d2785032e42684e3006a0f141e3929d1462027427e8941119a24f49f7869f0eea1e349e182a30b0e03ec026826b0492047c3c987c08007000c23f95f914a1000e322842f0b5a11fc08c80030a1a032c49a83c5078e0e34a7984eb07f60ce435b86bd09b224a2065c3c5078e257c1c684eb07f61adc35e84d914c9000e21785ad08fe046439c86450a560f141e3839709b2258c0018a0f2aaa4b2c433886510de22f444088070196257c532838d1e0d032e065890f119a0ce434d40cb871a535c78383391251000e1e383c509b2046439c86450a36000c0ae87150eb2032c4978929121e245c49686bd10b60e1c1cd85f110c621dc33b867902be2472065c759078e0f1426c87390a3615842a7855d0aae081c298886302d20e1c0d789b7040e14c443388bd0e2a032c93e869b0cf2277c0afc3c3078e) (q (ReplayFast.packedGroup 6 0x6341ba86b7119a08ac62586ed126208f449a46ed8e764d54376820d040a23444aa890d100e12ec1d4832d12b924e64a884e512a924ae2748a5e923b0c24116894113ba2334375822b127a0c24164823d12e5233648586eb061208bc116838b071e2334775894292171bac184822f045a2884485837d07122474506490b9256242c37582c9045a262449c823d13da2504506827b1293245c4a3c0f31f5524e6375822b045a24f2495c2c906120a6ca2848e38e7657f498a88e29213120c7ee490585920a6c16146eb8dd60c24164829b12660b0c05d899e91ff00942ac83f4827f19d409f4845841e57ba3ffc22f045647441d493b1040a0c9c4c188ff12551bae4228309035a525c4dc8905045e265c4c989af0e764c5435f819109d620143ff87a311021bac9af490593720c2442281ad292e0b2414d822f132e264c39d93150d7e20143ff87a31102240c16193e509c64b24375c6eb022e191417f898c8a3f0b241cd822f045608f414e898f1b9e36d44d389130a3e4e8a481c2c905360b12422c9b9045e08b41b9819d12660c24422838d132d239e11e8964908b08bc1168373033a06ec18488e7132d0c26117822d12120b0449c8845061226e439b890506ea1adc48149059272242418489b90e6e211416089930d7e240e4c688fb8592259411e85f1073608ac42c88fb112a26d448985af0cf24f0c739939e8613211449c8909059208ac1168309128e177c4a28905047a240a4a3c309108a0b24115822d1312283411e827b21b224a6871829720bd0c264228939059208ac1168309131208f4494893c926b4364149906292530b244228909058224e41848989047a08b411589d901e6216449288952b76248e14a90e0861308bc11683750d6e3bac0dd8303059217c411587370bbe0c244918903a0da0a44871430985920e6c117822b1de243ec8a0823d061225fc498887709d223249d34845859224e42f8822f045608b442281bb1dd625044f2893b12da27b44c784e9071e1cdc2ef90fb214a099444f48459272242442289ed131e24a42ef8944908b0b2449c85f1073608bc1158dcf125a21144b289b91226264c4d387370d7e147c47e89b50cee21e445e85af0676584247ec22f045624d247bc5510456156411690d920e6099413091251206443a422c90905820b24115822d11ee2624506827b108a23f486c484591ee2834117884507060cfc17b813912c123de4848939045e177c4a2884511ee0e1419f82f7027224fa4a2c2c9045608b487d90a5224e03cc13d8fdb04c625c249cc90905820b24116898514de26c449c823d13d62504503827b070a23f6839891704c203cc47e4941845e08ac116837506e61c74a464939845e08ac1168939140e3bac4ac838f127b4364831829321f524e6164822b045a09ec1c290d8926f08f44f5489f913e4e9a49ac347063d24be1168fab1f0a0a4c7ed492d845e08ac71e492993da0e144ed4925845608b47bf82911f2d248e1648905071e08f449d4921845e00ac116801d1dd602fa48eceeb12c1245e115822d21b2098c8394915845608b4148829704c6438a484c5630aa2157c2ac899b14822424164822f005608ac116801d017e3bac4f8838504f64364839826312ed2426520801d0056243c48480be921f158c2a8855f0ab2266a484c22f045a3bac00e8025011627c4483c2c9045a0e1413d8faa920b08bc1168965071e0e144b88eeb126123f62a8855911fa3ef4481c3470b79240610c92ae91ff0ca45ef89e891fb08acad548fb845e3c3247bc387071e264a42cc22f069a2162437c98d13960e0c49c4845931a272c1c289d8859326fc164886f108a23dc22188e4908b211415f897d0882261247bc84512f921be164886f13050c1e1b2830706124952164c9bf05920afc47b89bf10de211451984431455228e3a5861e85930b2443789bf108a292452284411499216633582f885930b24451886f137e211447d8859120123ee43789bf108a111c2228a54914726fc164886f108a241452b844314d1216622088fc859321bc4df82bb059206ec42c88a314d202ec476ca1d0e8e29bc503895909d6562a451c9bf10de211445188ed134611044d748ed937e21bc42285df14b2110453548a3857623b405d88a291f343c48bc8265212923b611590a521f6098c475c0f31fb522a6abc88a92711216616484ff137e036c95d8858859326fc15d80bb137e228c47d89bf01b62164437884511d623e44768a5f12aa313c535952d059123ee43789bf108a285450e8441143523e6abf8a6891d721bc4758a6912b2298c0c99385136123ae43789bf108a1d1447588eda762201422087a312964d3452948eb94be23ac4aa486f937e289443780db10b21c5c98748eb8326312a473c933189e26aa451c8a311c2265c4a1838313dd2386470893306fe264a470c37d071224fa46fc22f045608b40f481eb26b923364cb8a21070a27ba437c9bf10de2892451c22f045a0dcc1ba81eb0e3e2162437c84510de28ac47b8445147121be115822d0c021d5c15c81e326192116073860b10b120763ac83b48fab3e0414b8fb68f63021c03a8f848f3f04e417f4797912a16bc85147758056007405f46e78e6e3bfa0ddc1a903751b4620293948d770cfca19469b8006073494a455d8e3a1c5477e83768a9f19e40a087990fc6) (ReplayFast.packedGroup 6 0x4b14183c36713950aae184822f045a06ec96288f3049a0aac18389da861304fc117822d03764b14193833914da27ba183c22f045a06ec962822b1b9e27f43a5813f13961aec4f78dbf0c8a1e7a155c15b045e08b40dd92c511e60b24012801d12e2021c03a823d124a264a153c2031b360d7c14f42a18286080c03a938e827f04fc0dd8775269e4b7214fc2c9045608b411e80751f2d0a7627187d283974ec493482aa827f072c15389af027e146c4998201045e08b40dd92c513260644164839b10de23841af8363132e4a3442c8913136a1cfc14e8327067e263c33c854f1b360a8443c429d837608bc184413f854e26bc28d8933040208bc11681bb258a264c0c881cb05920e6c11584c920c6420414f829d027e26c43a18307131e240c47e89650f2e26d209fc22f045a06ec962899321020d94164822b20c60a7414f8025003a147c4c7813f132e0b0449688e912ca1ec4489413f8a360b241cd822f04561d1c9d888050ffa077409f88768a3f239c16444c9854e26bc4998201045e08b40dd92c5132606440e5822b0eea132487383650a3e17b487b851125b917b60dd84e309ce1b9c4d5451f92660b244cb93b1100a1ff43fd87d10c5a268c06e89031bc20fe428f89ab25da267a28fc4e71189132616484c9045e08ac6e789a70a3e26c43a18903125a23f44b28913136a0984131826523fd147e160899712ca4ec41308265100a147cac189b48993239c4c7424d849a0b22153c1cb045e08b40dd92c5059200ac00e827b140a0a9c2648293017e08bc11681bb258a2512264c2a7045e08b40dd92c5059209ec49f802b003a02fc96e85ed276227bc16084c88bdb08bc11681bb258a20143d1934d14021b1c27f86fb0e964e5c503844113f11326117822d03764b14503822b20c60b244b8823d13b623f43cb8a08854f08bc11681bb258a0b2413d893f005600741c4886f052227bc42c8a090e7e02fc117822d03764b1442c8a09059257141608971064e0cfc50385af295a276a0e5c4c9039606ec164822f04560a9c16089af12ca23a406687890fb20aa415287030bda08f44c78dcf125a23f445189a7122626d42d594308f13259416088e90f360b24066893304021e223cdc22f045a06ec96285630aa2157c2ac891700ea21bc9469510854f072c15389648dcf1b1c94342a78992072c117822d03764b14164829b04560b1c4d8821b0be24abc153886f21b223dc11e898e854f0c9c0dd82c9251a216419f8913136a0a9c4c744c9839608bc11681bb258a0b2414d822b132e26bc4b282c3058a23843a390d90ffe08f43fe898f0fa2373c9b288ff249a268a0e5c22f045a06ec96281cb140a13244f788e10eea08b411781bb258a1bb44b844c98056007405f822f045a06ec96282c90582086c50392af0e8625c4264886f251a216419f891f14122dd44ed44c9859208ac11690d9047a1b9a0e5c1cb07061dd4164829b09920b14376897313064ec498487fd12fe1f449b2897d26064b72376c22d129113260e583830eea06ec160821b255e1324373c22d20e608ac86c85510ab21b9c47b86eb84ca272489288590b791b9e4b6833f12d51326116838304564364164823d12ed072e3ba822f045a06ec96282c912aa072c4ac85f109920df44378943251a2164ae2833f121a2574193893112760a9e11e81410cf20a9a264c2c903960a6c115822d21b20b14498823d11ee24ea184c66f05f1072e117822d03764b14164855104561564160894311c24ec49848e8521b241cc3fe89510fa21b1c498936504c209944a5910f19c644920ddc2c905360c2416181cb09c606ec37582c90dce4f94264827b13e1132637584c9037623344858309045a449c2ef8a0712b228749ac93b326291b9e26481cb0376242c375830905921e6c3eb827b0dce1bb23ebc93f09d628123cdc94309d6286a373c90b0992072c468879b0376233437386ea8f37132496e46ed899206ec466890b0dd60c2411691270bbe23b453446e785921cec3ff87fd0fa21fb49b2930313f24f5c4a544c985921324184829b0dd9132637384c923851b9e0dd89f0839706ec18482c90536072c37389f50ddb02ec16146e783960b24184829b0586132637588cd059209ec48580f30176241c48b897a839706ec466890b0dd60b24015801d039624fc13d80bf01e6241c48b8930839706ec466890b0dd60c24164822d039627bc13d819127ae448c3fa87f30fda1e8c3eb88c90f361b9c47a8a1d099224720e5c1cb119a242c37582c9262a1ff43e887ed27ae1bb4471829325ba13e485048e38056007405f86eb037623344a244c9803a1322376c1bb119a0b24116912326ca27e489381bb12161bac015801d0bbe281c05f84c9a5fa37820e5c3090dd6242c46681bb0dda0b244a18951127e1af413d9333032e072c3fa87f30fda25643fd87d70ffa13249b288e307f237844a546ed8376242c18486ed1432280439d958a8ddb06ec466890b0dd60c2416486bd03261bb44f7827b27ae1fd43f987ed0f461fec3eb88c90f36132437388f507f228746f0891da6ca2852376c193119a242c39d8c4a83772334485822f045a06ec1b98941033a247437689e5189e24ea376c921045e08b41ba871306e606740dd890b0dda138c97d88d1927213ac49546ed845e08b41b9819d0dd60b2448e890b0e76)))) (q (q (ReplayFast.packedGroup 6 0x1b7c75a493d8a4e149475b93631e9524c65708f3d08da0b447a547eb8076099411b87b910fe148c29387eb0c52056c77686508ed3138c2488b4f284608dc78a8f0f1d5e1ee436f86290ed10d961ef890b1cea24e413283651aee508c2428eda86cb35dc2718931090a24f478a8f6729320a5c40a87bd06c924f6a118f0f04670a5c11987b90f6e21fc90986530a8a4a0a317c6210c4e18bc71b493b8dc6388249cce4d07be2454271872b0e421c6429185250a521bd430f8e4727da1b7c30a80bb176524de5a78e18926b0f145ae84eb181919263248ba092674fd41aa49318dc63bca497c46900525212496c23b283609ac6ce492b9d661094758491fa8a6108248bc57728c5072e06a85f70395245648a85231976138c0f381ef123e505c48b491992323772494cb0d194524962728d22922b24545d484e51a55248609c8e78923f1c8438c9404923b03cc458c0411162022a48dc021011524660c08e1c922f148c2928913922635a46b184e91749244e4898ba709ca2e8a48ac7210e32138c37d491389ce13ac6b248f391e632f2488c1b51dc5243e027805107a1243600b88b0921715ac2b78e4c920f189c3148f01169e3aba482c4cd1c5d22a619b85af11511926ab08b8c828b19f40a2455d867e157455283210e261922481c7550c9220ea334c6650e9248a232dc6690cb6159247fc1651a0123f62bd923691f715dc36f9455079d23de9a982ec91eb15f43558f3691e732e465d48f196fe13a466148ef88be0fd23a9c753262123b613d958727ad1d6e3ad931091d3019ca4048e78cc61d241b3474f8e9e5012472c7130e3e0dec30f48e384764adc2ce812091c3014492f4503a2164204149914088f7084c3a7819f23ae140c23d48d381ca00c2468c5110df9233e05880b70d75233627e819f1089232676091f52c2923162228a90912b15fc024841b07b1104e20d926508261b3c05280492926030c93684fd18ee11e4a43486f8002003408e481f903e0f9242cc0fd08b920d62ac85510b811ffe2ac859d0b3601ac01847f38b720dec27881aa8fb30284a9e409da51252a404e467f8e4a1c5c35a459f8b3e5822001c0030cfd076600181d889e3000c27841a78006069a3ebc00324d51f560019370839b000c0e647b180064d0a3cfc0032c391e6e00192c68f2f000cab7478b8006549a3c4c00328cd020e00180828eeb000c9e5470380064eb2302c0030c09051e00181468e03000c93846ed80064aca375c00324fd032600180c88dcf000c8ed46bb800647620a8c00302a100c600180308acb000c2b245ed90fe1e4494945e9880a0a822b1c4f511a5157e81682652005153e2b991c08a3f139c9c2451daa5a187a28dd0e12b5e3e0228bd52d11451326417844c88cb07b4781424d8402093222bc38b1e150d9e363956886cb00fc50b436386863a1a184c0e51ac10c1e1a28dc6859315bc7a740c1814a0302155c14f10690aa627c8464854f041c2f440df80060a6c16480de80a71474029429f873252f2126c739119d090ead2840283770ce4549413f84e22fca043c1fb242d00ae3a08700803b0b2414d8025045608b400e81bb027e00ac14f82430e96243c13d90d9049a1bb448b823d058624bc1b18086849b25ec164829f121e09ec116802b20e606ec09f85170dfa120c96d911c8487240c12680eb053e00ac164822b045a0aa4153827b21b241cc11e824312d6216444a91250ade48e44a342a785520a9c14f802b059208bc115822d12ca08f486c90e706ca263442c88fb0e7a26d2154c1bb027e1d3c14f82c905521aec155827b13190aae09f81bb0e9e0aa435d802b11ee25aa154c29f00560b242a8822b0ab208b44c7896d04f643643759072854f0a7c01582c9045608b44d8898504f6436447b8936853f0a9c14f824c854f08bc11681bb258a264c14f88f30056009400e8971054e021c48f8075125d0a9e117822d03764b1409f82a70e960c1a153c905053f04fc05d822f045a06ec96289f4805704fc117822d03764b1414f82a9017600ac1be89f4805700ac14f813f01762842015c003053e04fc05d82a903761f3c117822d258a0b242b185510056157c115855905821d3c4fa921d24c209ec22b89cf2a5a21641508895181e0a9c870892503761d3c09f82c9130a08f44eb86bb13d50aa64cf813f01760a7a153ca4908822912150c0dd23d90a7e48282ab037609343a5813f05920094115822d003a0a7c47288e904f623bc1b386bb010e23c411e905f122a249214fc1bb027e29b4193824d0e96498415582c90736033414f896512fe09ec28e819712d60d9c35d8859122225b44c38203028207743c587d905521c0c2a7429f827e06ec126874b24c229b415582c9045608b414f82a1047a0a9c13d8928854f26d44d5851d032e0a9c1b3898c854f0b24066839b004a007404382a712250a8616480cd064e0e6c117822b061226ac4c7851d032e373c49689a70542244a184c30906c70d9c49689c886130b2413d8025045a007404383090d76246c03a87d486130b240668327073608bc115835713a624646e7851d032e080c03a89d102864e3a14fc13f0556009400e877f10b21c1404389c9131a0b2413d829f12310aae117822d03764b141558a09120a21644e542ab845e08b40dd92c50556247c48281bb049a1d2c09f822f045a) (ReplayFast.packedGroup 6 0x24c0d6949a929b483c40587db01f6253248fc1f500261c9c5a7832125de37b47068de91bc615dc182891f2932377248fc6290a4e149440588110fb621fc902865101ee1a4c69d84688f1f252c0fa801309c61e442488b4f03ce062c48f878f1c1a37a431488fb1c0d1e3e5a780130f1e3b547548629129f23ec767478f969e148c29385250f1e03dc07d84691b4e3aec31081650aee483c6ea8811035a21fc73e8ad48f1f253c3c787db129a375c7b381651b951e3e3c7880b023a483c0b28dd6929f369c75d816528412536314949f0aee483ca10881106664fe24a5c1f500261c9c271879109222d3c1908ec31bee3c5475780fb0c5225344a78db702ca04743c988b31295253e31480fb00263b0c9778e63060a48143ed88ab12972b8478747918f22252c4a6cdf70076389a4a5c03d007e377248fc91f007a00e46cb491f9bee00d46db4791923e389c48f8df708de3c0407e80131d861aa42918527097a056ca3794910f22398c3dc8261127f564c78744e18526138248fc4e303ce07bc0e4891f127e37747288b7a927f1aa423780130af65264a1188150f2a24fc6f682612922378a49fc0131222032c76494371d7d2446a37811b01fa2442497ce3723d2377248fc66f09c6079c0f781c91281238e3f48e2b0fd23bdc2bd942300261fa476284e303ea149c393852504c209b47328db929224bbc02e8321254e4f1a3bcc03d281a2022397d3631e390d966eb86df1ba101f63258e468027004c1b2807d122a138c39587210e32148c294861f0dea4e844a044958796204443f88150f2a18a444d8653035a1b5c4a04365802601f448a84e30a4e149429486b3127e4b0c69d8c830afe24bc248407d84761cbc390871911c614dc09040138a46149c009807d0d5a3c2203ec07d1b3a384400985230a4e121c241846f0d5a12f46ee8e271c6e056c01e80fd06ca0f7c49693e086cb389c1dc8e111b3a013c112891509c6149429483cd10161d7c6418093290901f6009807d07be1fa424a891f090e120c23783651bee398c77b8db71e02056c01d80fd04c650a43bc879128dd247e03e862f07bd1256009807d07be1aac48a83c907be138c641891e80fb004c241856f0026125413280d10a46149c35684bd02b6062403e83cb27c2203444285b30c2a374203ec5230a4e004c35684bd0312056c4a5803b0ade125413280d11b6e013c03e877d111616cc30a8f0e929716ac7008012928b3b6c78782970dca22b4270894492930f2c01e8de6928f00f408f9291079925062918525078a3d6c27384e5174124de61b8c3909ca30ea317c18906cb148c29386b30979004e1b2893700261fa47954013926e004c1b2862f12821fa42428dfa9287588c008844892831fa477b462f926e0d9431786df0fd23c9a317c62f0af25264408887f079224dc1b284e31282250c49f849092872d3c3f48eb0928315e4ad849378c5e004c1b284e30fd624dc4a08579127e37dc2489499169e250c3148de8928b3beca278e8a928715e4a2a494186ca004c706893f8a46149c3598181097924de2718ef30c5e004c3f589370af6245401f83d310160eec11184e30dbe39ec703859308e23d2c3138e67084124de78a89318dbe3c3a3f5c7eb090a381a3f5c7190e42138c37a8525090a11b470686df1a9237fc2608769a8ca37f2317c01306ca39347088e471bba15c43178225047e1da471887eb077a1eac40983cb25091da67268e470dbe18bc2b8944f1c2a1da45a68e2a8ed30eec2c992231c41004e1b28915002639347088e470ae2089411f890b0ed238c45a68e2b0776164c3d58813241e106c71347699c9a242c1128e470fd61da2485c6270c5224dc71b47eb8b261fa47154769877a08fc72685710f5e22ac570423f8b961734718944f1c29004e00985750af23d9a009c03b06ca004c7408f67047e1da43dd959304c6215c6eb476990260f4c2368f14847f148c2938f510d6612f407e815b0312375c13193fe8027045c1b284e30a46149c009845301fa189c24886b3097a056ca37878f0f2620e445982d115c2519479e40138076004c7358e7b169e39543148ae1116a1ef49198e5c802700ec08b836509c6148c2938525002612443b486b3097a098c69d815b031211a46db80f72841004e01d87190e42138c37a83650fd6098c48586df00262b8432a85450c4218a434985c30c1a178444b87bd24663b8c2938525169e11a46d38023036703cc1e040138dbe098c19388ab116622bc3c99213047e004c2a285e10c1a5342009c7e9122a0f5411181b30026106c24c85cb0f5e17842c28e5a8933149c2928940836700ec11185270a4a14a408f946f035a06cc0ad8499126224fc2c987af0b8e172c20c89419d664d8c797493fa93636e2498c093297e1d7c02b8db8847f00ec45a87bd04720a4c459879311561f6c36f8263044603ec314949f023e51bc120823f036612643af80931261126629383bb09322972498c5250a521ebc6e485c70b96106474a47eb807608dc3dc87b710fe484c3f586df121711b47a547eb8ca619542a286290d2624f479485e086cb2454271872b0e421c641ef8e75121624e41328365022e00ec37a87690836187c3f589150836148c2948f4108da4fb47a880bb09823d6a3f5c03b04ca08dc3d987b90f6e20e443f92130fd624c42a28627127a)) (q (ReplayFast.packedGroup 6 0x42650f88150f7a131414b880d105e172c009800f0a5210940bb844d0896026430b85df021214445d5481b9b3a36e401f842507a605dc405880d01361d844178da5244211346d0860d0b7621823c7c3df1c0a18543c787691b3a4f3496d880d125a20bca34842508991e3e6db8e27121e569a393c0eb0026003c23e872b0e3214a4393881b07be1e3c30f8e050c2a36dc71392772b3e190a40dc72701d6004c007847d03ce148c29487e9103636dc7138ef70aea1094acf8cb71ab2398c7918d13067e0aec950481b83ce1acc3f485ab0e4e03ac29185270a5215cc40d8d9d1b7200fc21283d325b6355c6ac8d5d101619dc39f869f0ec2230c91087c904ed206e50f88150f7a1e4471587eb898a0a5c76e47918026148c293852900a210943c8854e8e4f03ac00981e70a46149c29487270f1e16ac3f486b31ba2391c5408f270af610948e087919aae35646ae82070cee2b8a3c7c52907be1da46ce92db125a51a42128d1e8ed315b40689495121e202c939876104e224b48f185408e4f004c007847d1e1d1bd62a685bc8cd73b8c5a78eaa8c1300dc9564305883e367a0fac41f2401079e0f381f5060a045c0c58013001e11fc3044651806e098c59646378aee4b62304ced50026003c291852708d6120425e8ec91bda11f4349862724823b0a2dacb4f1d051256009847d001d0d965a78eba860b02346f6423380520a3208fc017273502360098481001d01f6009847f001d004e0098487023d004e03e815b0a46023439380130e3208cc35a8d8a846701f40468d77046605941ef80d1024209a4241830506660d949b084951c4e00ec9564495811a0f7c2b692e9284620343048e2a86cb02341ef8db71e8e3672182c4e303ce07bc0e480130e4e07d4046812104760c8c03e815b0a46149c29284bd0cd6198c24a8c988467047c0468d77002611bc76480fd002602341ef82331d864ba440a8795007a50d475f411f80fa056c08f423380fa056c04680130e32148c2938727060901f604682331c020234119812107be01f4132856f28964ffc3dd80f70f2618dc48842338466023439587190a4614a430f881a8467023439380130e321ad411983df1b56375c34b8cb31b2204d458d430589064dca03ec07d011a389c241893880fb0c1401e808d07be15b403e83ca860b02341ef856d07a6204443f83650242121c18243658026387404683df0e32148c39385250d6a393434b890b1a8e353427291c6860b004c70e808d07be15b41e9880d110a20543ca80d104d216d434b8e4d08de24ba03ec0131c3a2034442808d07be15b40688d7700fa09a42da86970f1d01f60098e1d102221fc04683df0242393434b890b00f908ce04682331aee0c141ef80130a46149c25e848506ca3b0c48c9495007209c45a588150ca239621b2c08d046635dc29183050a4e12f409a8485090e0d92328c77d28510d9604683df04e632cc34b8f1525b63932182c08d00261c6439384870d6908ce0f381f500da004c08b818b011a138c29181ef0e4e14941198e3503922b52119c1e703ea01b4009818b1b21047e04680130e32148c293872726e50236119811f090a0c141b2883f011a19443b4408d823e0234a328dbc8ca3004c0b294651d8d0d96182808d023e1214241801306ca194436f8ed502ca3832328ce0702ca3b3a182c11f09061c6439084e30dea08cc0f381f5090a004c046818b08da245429185250a522b5405d841b0ca20c1436f8d7b1565194608f848503ce07d4009808d03162cf2119c1e703ea047c2428013011a062c236848309c61c8438c8dff1d92370c0b282330dea2cf2119c11f08da120c7a886df1e95023608f846d011a38dc0468651107e1e42046c915023e0f5c1ea808d0fd608cc32888428467004c08f846d09063b247a88e6b1e9615e413086df04663b8a3f5c11f09061faa046c05d258612e40464843907e047c24187190e42138c37a884328ca3d02421cb43035a250241fc11f09061c6439084e30dea14942608d488f23047ca328e308ca30c1436f8e47023e121448a801308360c1431386df1c0e3b3c79e80fd00760b44421883f1b190c1608f89150836120c3f485230a4a14a47958f41098210945598d6b017613ac428411f8a46047c3c8817f0a4e12f43498487060a3c542388f010c4e389c2bc8651115e484c4a24791823e121c1828f1508e23c040098ec31b6e389c498803704da148224ac8f109d613945be4305860a047c24a878f1216148c0bf8527097a1a4c03e857728b222ca3c7c4871c991256182811f090e3934182811f08e215dc71b8d9d1196204443f893b2b590c162bd9423060a047c130826d092a18860bf882a892b121c24a857b2932204443f84711b860d94ad644959bae3a0402e92a6860b047c24380131daa11c47648627060a36ac01c894e860b121c0098ed508e23b2431385230a4e05fc25e8693122e387208fc8e30026138c3c88491169e252c3c7891f023e3b5475485770929047e48f803d03ea004c3938b4f06424bbc08f8ebb1d020c1431083d30af63932310c0fb0a4e149440588150fb61e5416a811d0c42056caef8468823f07d40098727169e0c8497783bb0a4e14942bb920f102221fc4a68e5500ae047c07b84690aaa18842a686510d26170208fc94d1caa089490788150f2a202c01e875f023e) (q (ReplayFast.packedGroup 6 0x205c91094111bc637d46f2400f8212003c2b98e46801f014c009800f00aa12046bb40558a5201c4a5580990212015402e8e2b1c620f2c212880b102e50445a08e1480ab14a403894ab1c2238ac04c81091c620f2c912922080a7026409080fd0212014c294807101a252ac01e83b90026003c29185270a4a01f47a08d931e5610941e68947101634bc6968d1f1a6228a424b851100aa3b5c69b41218a5201c406894ab021200f4009800f049a0f3c4058761013204842398f1d1e5e4884a488e6a82430264084803d049a0f3c40580531e823d440908364849b014c009800f1ece11cc7a5412181f6014c294807101a252ac79584250ec21f6c40b9221047e3a0409082d4847f151429f83de82430c0c977405380a604242bb85230a4e189c97187f72481014e090893d021215dc01e83d3102221fc40a879510161f6c06885ab047e01c403685230a4e1494314863701f61434902889b05ae49043298399190a07ec39a805323fe09346b94121821215dc01e83d31016205c294807101a252ac1bb8121044e17341e880990a4e149424c94111256109439743d1821215dc01e83d3102221fc40587db01a216ac11f83b90c5218dc07d92052482194c3d787350482236a090c1090aee00f41e9881110fe20543ca880b0fb6004c09086290c6e03ec44d82d70ca607ec2e2412186ee04242bb803d07a6203c90980d10242513c24c85cb07a2178460983e38c1a533a1efc3ff00160f921e8c3770dc219aa1bbc1090aee00f41e9881110fe20543ca880b107203442d5823f00e201b407e8627241a56b497185ed29be49040fd86db23fd04862da8e9681a30264084803d07be3d544068885102221fc40a8795101620e42b680d100e201b4009800f06ee3cf430a85b107a204847a0869708d63cbc07e8627241a1124ad692e329be07ec98b81430f390f461ef8377047e0994718437787be08fc038837707a209949b08e2a86ef042401e83df1eaa20543ca880b0ec203440389221084a39d41f28f1910dd08fe11f8809021108fe11f837687bb0ce4261437786ee01f4726423f86ee11541f18e47047e0ddc48581090aee202c1dc85270a523004601897507ba1eba22ad36100e10f8e7158377a5b60422169c4550cf6126a084c49500e24d8477b80991df61094169807d1e1e042431780f3011e05fc18041098e561c6429483df0c3e0422169c2d300e24d8477b842501323bea169c5291951079e2c987ae82131854699407180e212546db810903ce01f46eb85791ba20f4c40a87bd246636c2084c07103ce004c007803f021101c603e807103ce09b4009800f090211f496d8df71e2a059403881e704da4b6c009800f0af24f8c328800d121e01449ff83df0c861fa42458dfa83df189c47e41e78026003c0f384811bb9079e6ce80710026003c0b2807d1c9a11f42358e272b7a38da0bbcc3310a630e2084c47d1b6d01c603880991b7a38c4009800f08fa026477d857b00720f4c79e88150f7a131414b8ede8133004c42a800e80e3004c007847d00e20f7c06880991b3a389c01c87690ada0f4c405880d0ec222140848445084a16cc4968540821336740688dcd0a8224b4a248e46813303442b78099007e0f4c96d880b04e224b4a0d8761102e51a421283e52822012c5a08da4813303446db827102c21ed444294491e1d01c6009800f08fa079c3f480711b6e389c77b8037084a042473180991e1e172c2ba82390f66205ca0883ff1d16024c0f74109806e098c91088210f7a24fa04ccf0f0526026474540718fd2079c0388d9d1b7215ec01f842507a6202c3b08817244250446d08da50133028c0f7407183ce026401c810906ee4f3496d881504c601d43de84c500e2172c14b8293279a20543ca87e90026003c76e842502ee0044049878705a607bc08e8de285a704746f241ef8e4207bc16940718fd23c9c0f3809902120ddc9e6880b102e1d8496d807104c610941f294110a7a05dc049872103de39ec1698ea286ef1fa47158e47084a1c840f785cb143e202c3b08817244250441ff8e111c2a024c169c2ad25420a1c188837682131acc3f485ab0026148c2938529021238ac028842515862b1456386770e7e1a7c72388c10a9e21ac103853082131acc2d58013001e58a49e6880b101a205c41782d307c61e44289810887c74f3440a87bd0fd21faa169c7e905a6109479342d3a8221134751860d23d639ea04cc013001e11f407580991ba23c3c7238a8100721da42bd83d307be202c40a8811101a1fa4240876110721e543de887f105e3c9c23f846b1c0e13142128f671e960f94226862701fa56b4906845d0b1e1cdc1c7889e81331c9c009800f017603ac23e81e70f1e1fa435980991b6e389c77b857500a21094acf8e6305a620b43ed881728223a2c1568481254211fc6fb830306223c54a4f8eae85a7167421285750446172c1de85250a521134225860d0c2e18442dd926310c23c54745890705261f3440f8b6d18e61644360409983ce004c007847d01d61c9c3c786b30fd216ac2e580b3017614642b9881b143e202c4068761102e20bc1698d871c560144212922124e6153c1ff83e3089609d40a182070132025c3e387a685a7287c40a87bd10161f6c3f48013001e58a426282930212399474782ad08fe4a841438f2b06060c441ae82d31d61) (ReplayFast.packedGroup 6 0xa5c4e880f313aa447407590d913af013c131954893ab27447d549d3895a0fba4e8cc83057e3b424e7c5d50da926de11684730bae27224d8c22d0b6e26c41f786830f0d26ce4d989b717060e145c949cd80724f7c03c49cb836620c439349c98742159434483772a4120de2a790ab21520026212844d105a20dc40b877d001201e24e3c425129d27162eb80ae93872d4c59449c1995e334c65049bf8d4a1d44116940b0f0e148c2eb945a8947003c251809887e30fbc1f88549283126f61968cb3066e376a4ddc1570d1e0b6c19249b98b321a424dbc37d07162e2a4dacafd19da0e1468b49b387120e3c1c18cf293630a2414385532a6526b64d68d11070a33aa4d7c74b0ded26b61c5837d19f926ae24a837705fd229e04d85cf114d269ea22807e89ef120427b425f97d657ec12f49a583ca07cc0c549a38b3a18ec4a8469f8e7a1a7a4d0c0b901661e6a4cfc5770af6564486a499d8afa1254339425f8b3a097a3ecc0470fb104ae09580308faf02c43eb499b822612424ccc10b104d265e36994c6932b12640634409881247b22e2c7550b89264e00783f4932318ec12b498f816e25424c6cbf1181a392c60345618d0a0d0c2b0498b8e9211ca4c4c3412675261e090825c930b02bc090868904b9260e18c80ae930308841ac8317013125fe8468425211d25f606882d68d0f1a1c345856492cf333c4b38d1a92df154c4b7497ba77250f2346c59307e51a2634686890ac925e67da82931f2125d60d384de92e70a342ad82ec92e31754057496f8ab61a424b6c73d0e7e352a4b5c691015d25a61bb91ce92cf0ccc5944965871e2cba362c1e303e21b140c54665803a03243324963807215b493a49619d3e221a170c2e10229257e0b7817b01312576332871d0ac1256e0518df292b3028405f49578b4a3b4a4aac23b17b60264373825e8ccb19944a9c7490ded254612e87d50dce02624a7c573129b18d4465494b89564a024a3c1eb03c6072248ac945122a2e324a2c38b07122e824a1c1c5038202624a0c761102e08fc3d7409d8146176494c809d083124fe7d1835a927b2e741c48d0c927752841c4838b16c924e621289319b9a116622c844c925f18d4a4a44c9901a1094264492d8cbe0c02495c6bb0a4d247e542838f1575246601a8542922f4274212909a922b0e3c68844a389460fc2488c56d1e99243e0c181710931242e0c181710131241e027858d288d05ce0b98185013123f624c80c291e31f5404c48e981ea03bc04c48e380b253e246dc1eb03e20452460c4f10fed21c64388a96916713c426c48af9a320cac672487190e2318244fc6ab0b820d6c1ac859917c5226e35985c327ca12f2438c44318cd21be2bc944a90ab1214236902890a315d42bc905c90871b7c290483f896a4fb238cc6790e31209e1bb82e890434cbc6da85990b8106ce23e81b28fe7008c01280210b6e1fca40fc7cd07bd206e26b87f69013186ca9441b381e606ca3fbc5d5083106ce047818903651e465538cf5088633e2245c371051906ce022808f030a06cc13bd439091506ce24185f71a7606cc2bf85c10b3209dc0478c830f22186c30e84b7004211943fb86fd0f391fde36b86d5033e4eaa13bc08f030a06cc02e80450afe17dc2e0859923c21e4430d861d096e016c02c85ab00da0e7c29383d10892122c3fb879d06e20ae413b47f7a53e023a3e6c4d7083117de25c808e84ef1b5c2fb87a70f9a1fa413b8a8d0fd7110c60047e99546110c66c4277865208f413b47cd9536110c64647a7aace2aa22fbd4c5180e2ad466d8d31191e342c11e85f7065251f23cecabb1a6e110c6a747918e5e023a1f1c3bb0c520f8a3c7c6c703551e1e1cf837b015d192e31382d087c715c436f88710f5e484c45585e107c6192a2a3c5710b960ef4260862710e2151c41391e512851db66598c3b16ce30cc61c802f17711da605980308e6332c46548441195d1cbe25c85c28e5713ac2728b98834b06940d080308e4f15fc25280450d35115622a95368e43053c08a4719847a0cc48fc470183c64d22375c3a102960262362c1250262037a360c21701b6026213bc2772bb6494a34dc4032bd919ee6048a8d180e100c71d466b868254e22aec2db0ab9194e22f84f92511194606f82b88c870ab46dd463b80ca018404c463383d649b48e58603087918be2208a7a8bdb226c948801e8bd702ac04c45c58d0a53ea2dacc5f0b3f5324693432d97a632cc1968bd6801f003c4744593801e167a2a0c00f0d3514fe00792a88a53003c7114527801e39ba292c00f1c15056600781588a47003c3b64519801e3762286c00f182d130e0078d388937003ca394499801e551a24bc00f0c751256007863284bf003c12f448b801e4bca239c00f2c3d05ae007816a88ab003ca3d4449801e523a1efc00f25290f46007921086ef003c9b34365801e35c2086c00f02190b5e007870085ab003c66f424d801e48220fbc00f0d89048600792b68213003c93d4105801e1baa06bc00f249d03460078104815f003c3984099801e07da046c00f0c7652c203ed1f5159501c621280512c4e113202ac00f11d20fca029c00f253236ec2ec80af045a012420d925b2926529c2f580d7251206a41088d152771004e29e83fe801f0264007808d021215ec02980710a5235dc6fe94ab1bf65264212880b0ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc7db400381ea186c07784c90f4a03cc00482bf0ea21834075801d114e01246cf80bb01661fcc4e5807113d2098c5e8827b17de1e1c1bd80028fe716dc3a887f2914f13243d280f30c1a03ac4a68291114d2536896912b1f6e44c42bd894c8fe74a8499289550fe611ca3d2c009057e028caa089be8007176c00144c980120afc26489eb112a0a4c6dd80f329b20a5c30680eb0f4a108c88e86358c6a0f3a4f5c4c9001226c62db8de12b911e963a8861b136252ac7608297052603ac7d5959d21b113262648895052603cc07582bf1b7627ac5ed8da313ae1e924f5c009249a132405285b90b6e186c4eec01d0f9b230429144c9852603cc14b80090b721d4430680eb057e186c07a89dd099208ac95093250d0a11cc00b863b0f0e1fcc9f980bb07b21f324eecbdb28163a3402a8e908993186c14980f3249a0a5c004860d01d627744df810d099215d4149959f21b5277630d829301e6002430680eb007e26fc1e7880d105e11344ee959d21ba109486f49dd9f6210947d7453d93ba3f8a16cc2d90522276cb14918285b344ac11fd62921c5004621283031c86113441687610fb6205c1f2823f282214f483f83ff27e61494008835d05b242124f4d10122062276212844d113a5042453c8a72305277e7f48fe313be3fb24e8c2911fb52536212894c93973e947f480551fd920d619d83351721207e7c29099122e253a3e6c0eb1f56447488f89c722411f1e14a89e109ef42744f4909a87c70f8c82f44c98826436488f805522410f8e83c805520ed092e0798f7e821b0a4c14b8faa80ab48842128458805f13241e740098c1a20d44e882bf00aa01246cf88310afe272c20d85c1258616641608009005e41fc83690bb13d2430a017c02f016603ac038810d0f8e556401880f704963ce488188e904c606845e8827b17dd092e01b82232b2a0ef404d875f0ee620b403d844d04c61094880410d8f622f84878916b13d245b2038c03721c644b4898826300e100be4ec8fa51fd227a47f64009906a01542bf82c10b821664961830527ca20c49268d9f083602cc05d89cb0092274430680eb005e479c12587cd0f8e556401881a3103e089c0048bdb1c5a13dc714400981ea03bc0d195b90b32161430680eb07be23a408681a1021e4a3c192835906aa056c33780092166420c86283e3217d002600490b7217a151c85a481f9c2641dc83c88e9084a06846828d35172e34c46978cef0e824f123e6c7b117c241c4830908d09ee423a3e3c0b30d761e5c1ac424b9f123e047bf84f71f1500be1498575049600dcace90dd21be172c21280711a0a34d45cb87cd005e34c2125cfaf1f663ec42e58079884a2e5c3e684eb1a61015615f8c830c1a03ac125816300aa4cb496192a11d824c942b3924d0096008403282c100f242bc7c990bb11d225343e18425212a430c18c881e8f8749cc32691c080f32744160824b13ca274415f8055264a012c96185670476092c2d5860d01d601e419389eb129e55244658275101a1f0c3e3882f0fa2200c228862d24a632224f5c2bf265a23aa03cc05513a20afc992804b1d824934961857d265a092c641860d01d601e4aa4854f13c6193619d83351a1d01e67c48f811f2a56342e6864d1f1e52a47c584251a0a300419b8d3480ab092c0b180eb00f242bc83680f3058203d47c9804f13d6166c2e085670afa27b44f783ef00aa42944f8815b238127c61ac835b1b9e0b6c67789ad03821bf24f7c0f31f2618340758423129927b68368f93009e535493949eb849601e4160906d13a241fc15f8c83249a42ec4f490c324ca0294a54841901764e4467790a493d3173c27b40798496274403c89e5a0ea0a5484c47cdabc2113203cc0f50582058c6418d3b0c1a03ac2b989e50b36279c4a780391196108c4058815101e4a8c1f78055102e1df4909804b004201e40ad89e906b20d6c6e7868f05b60f7c3e691e70bc21b5c4d686d520e6427425f809b2c4527a68ef8be113c5279e07988ea93cb15cc16080f3106a320c30680eb249a23ac4a788cb2b7255248e0880b101a203c0ad8761105e484c228852b13ca0d644f089e70b9a0a542f089e90afa227c48b879724c927a648b90a70dbe52a485049e7a0ee538491f49e593c2099c4f1d071052a42224f0d05f052a418a475cf81052a3e12326c5730dbe485227bc09b084a50fc910424b93a20afc641860d01d613dc475824b04764b0c9508ec1264a2f6c2b3924d0096008403288e90c9a0c641ef87cd2b2e229e4538291225a44c44efc42513bb18d49e648a7a24e461c453918c8c9b03ac3269165132f09b491c464d81d649cc136827da2360a448ae424b91d613dc4e8824b2b2e166c2e0856713a203ac32689da849703ac4e884f711d600dc11182bf190634ec926959513ba467c89590ff0776098c5e8807b180209f413d8773084a1d7c5f791dd234203dc12580a508320c0c47b899693bb15ec4ed826324e5276e871829121f523ae4e884f713b20a4447549d981e63eda27bc9d105260a5c27b911c93ab09b4acd44f793b208ec5ed89d1057e4c9495081530c1a320c14980f3052e53644ea8ec1249a008447482c100964b0c2be857501d6253c1e7954923822034136815b105e114429589db06320d6c1ef87cd20d613dc3ec49dba226109425e91151b12117c20c49d98526) (ReplayFast.packedGroup 6 0x42eca8b82d88013000c07980550022187c15f95170bf6493430680eb0012132411f868307c60cb4453423f81d641fc4ec832d2271002600180f300aa004430f82bf2a2e17ec926860d01d63814004823f00a2104c196858b215e525444e91c110162034861815b0ec22214a5494010b624f94226c4931dd9104ea8b8e0500120f8e40f90d0847f545c7028683001303ac83f89d9001244e202ac0030022187c15f95170f8e000c07980110c3e0afca8b924d0c1a03ac22680eb0c1a000c07980110c3e0afca8b83e3058249342fd80552b6a008439680f50c7615a42c5810d065a104ca54926529064f9405d81a919de4264a4a880d110a371411f441392720cb437f43e38c1a000c15f80110c3e03cca8b80eb12f20f8c3e64055aa2e03ac22680552a2e03ac209832d08b209ac4b189e488b303ac19689e08827545c0864055aa2e03ac4bc958f0826132422c829300aa44ba22cc4592181132620d92648827545cac7897901d606860d082930f99068683e89d7225100be01f858d04ca2442008d24d00060b0415f860d0e661c5438d874b0ea21d5c079802f0022068485d8fe9235e03d407780eb006e15bc138853d2202132416c93f306ca24ec8c341a180223fa48d7916b04e620dc7f491af01ea03bc07580370ade14f488081a105b344b4148918683433b449f985530a490046075801103420b64416832d20fe104c453c89d218520de5f88c07181a083414cc38b05310b6607582d901d620b419690af12c656ec26488e90f864292416d0d12272207e148919885b3381440f90d1212a0b64857481f80a200244cb91788d0727447c941a1802201e67c989d11f6d004607a80ef01d608b40518dbb1da24fcc2a9807900a21a0c40f8049046223a41b281a10062556412c882d065a0044861482d922a466240fd3f304f2058cadd84c906ca24549a546839da2154c9f982790a4a56ec0b1432d8ade002203cd3f31da2154c6dd80a3045a03d407780eb1f26277c7fc804900f208c41b289151fb501e61168fcb0a4a1a0c137832c805f000c07987570ea21d2c38d87130e2a493416082bf0c1a01e4017402d805a12f2017c02f0f8f1f1c1498297223d1f1e83b8295213501e63068003057e0b0492687150e261c6c3a587510eae03cc01780eb00f21136209810d07c6116437f43e3852615d41f140798c1a000c15f82c1249a1c4c3a587510eae03cc38a871b005e01e408680eb1c0a113422c86ff014a1f1c3e687c3047f014411f90988f9b57ac83e47c7803a03ac4748379099208c44d69063006614f485144c983d20c5c264444d85260f8e14b80092249043608688ea80f300bc075807907c6113422c84130dfd116644e8425126241f2226c02f01d601e41f1801d00a203ac07a80791c0a113447484590f8724540ce89ac88b342243e19098889b03ac02881e9089a553c849894f12c6232c4bf8f99101601944c892670ec21e5ca0e444d889a2f821f1c3e31f0911360a581570979092e0a58797268d01e6149857500f2014400489d5223101e6149862b1f6a09bc0b1402f81ea03bc075822d01463b449f985530f8e00bc03c90b91f1215a41258365122a426a125d4b90462419c019853c80f309e414b8fd1230a09c40b1402fa7e636ec051822d01ea03bc075802f00f20144125804904620d942268931122a245a226c9152145092e9f98dbb01d620dc0ad835b06b2546c48a881e80f303ac7c88f8b0496162c2128b41089a012ca21882c805f3b442e393f31b76028c11680f501de03ac2ba8297005e1164024823106ca031c20f8009231601e48ca4009806e002222cc2971b7609e40b182712302271c8c5402f852e4fcc6dd80a3045a03ac01780491fb208c447481a11fa600c4212804b08b222fa118c6e70d760d62017c2971b7609e40b182311fa600bc7e747c79da2154c9f982790a4a1e967cc81628f1700dc29e416398022f445f88c0702c63032292c2590a4a5482196c8d5065a1e2c35d95588d0708b4a9085250f6114f6135890689930d6410b899087c726b46b7891486f72ba460d833917e90b661398962847f232c2a7880b02b61d84a70940082c74d9493483ac801309c493a40038c36002400182c1003a08fc44a816305b2148c47281cd135a429216cc003047e22540b18009057e36ec052801d058216e42db860d01d6279c29188c111ca073421189ad129e426211fc0091362000c00485b90b6e493411f8e430c36007416c80a50f990b66001823f2176186c004860d01d6430c44e89bf20fd08fe30d800300120b6444a8163047d0b6630d800300120afc30680eb01de03d400e82d90092367c05d80b30fe626fc3e383e2849703ac7c48f8b00aa092a16cc0090ea2007407982c100060afc30680eb02c60b641bd88e5039a26b440f437b88e6042495095b9106e056c588908f211a015483042d981ea03bc079924d057e18340758f871f123e2c21280550c6a347c7bf8033017602cc3f94071806a23fa001c0eb0c1a002426482bf00063b041bd889501e601c4211853d1b760b62038c01d1b76029444a8ec10b7216dc1f788c10d0601c41ef82911ddd0dee00489b10007132400482bf0b7216dc3a880eb249a1e94079861b0006029444a801d118211cc950807105223bbc004861b000608fe2db80a5249a16e44ee4071a256)) (q (ReplayFast.packedGroup 6 0x7415f863508e61df495093250d0a2724011878713122eb23bec90704da099c831447381e61f342db85b90c361d4402a801d057e183407590891f7a098c87592a11d8211cc4db924d22a61df4887889d22a918d6079805500060b0415f860d01d6253431a49079f0a09847cd4635a11245447de915d007e18d413189068f9b1f3425c8938929b315c19a8af892730154160800318ae3e6457c833512711f363a88055057e1f343b9489b913624ee49d90a304da3f6249dc26f04e63e1244dd15b211209c47de47738ee64224831826921451dce3b9826f04c243e202ac89b00aa0d040018c3480ab253416083551276186c44d80f3057e000c4aa818102ea253c1ef8979249a12dc02a49799a76085c2cd85c10a6e0bfc4bc8023001e0dbc1764979842e4a8c6f094711d4a135c587836f2b8d253e69d800305820afc2cc8691094212c44a7493b929a0c9c16082bf000624ec07995aa9137253419382c1057e000c44d893b84763b0492689789137253449d8c831a760b041ac83a106b6000c44d83df12fe4f9428384f308fe1204a7b86d492ff0d6c1ac83a1064e12f44bf8dcf1062127c17782f10f16124244dc599062a1a3c29b90451135265e7b7901104c640121d4c74107512626242848320d525fe6418d3b097a540c016868f02ae1f4c1ef80110da925e66358c57185631843a0862d24d20ea24a6c2c1057e000c4a6834909761acc0c4894f1d8256aa4aacbdb1b5e098c70f494fa49a01524a6c6b31275015662b8c2b1882319c02a8c6092770c9c07995ab12730b0415f800304763b049268c61120f2be462b8907185524c66198c3b29e62d9a491c61f0bf617f40ec4917847e4cba475c003057e23ac5db483797b620dc13382611b31241e102862d24d20e9a47fc67f0c3d23ae11d8ec10c5a49345e248e58f2e0c8a460cc3f18ba0ca462448a79f3a09847c3483797b636a41318e1a905b46a47df481f897a1a3ca8347cdab7e187a3e3c7c718ba0cd458147c7866e0cec57b47c3a82608e232dc7510c3e17ec2fe865b0cfd1efeaa587be8f8308ec12c812197b604823c5c4e30f151efe99886ec8f5b373c7608d8881af154c2ad869101ad1e960ce88e88f17315c7918c66877b0ef43d6472b8c3e486ca4146a78ea2186c3538786892f02bc24b8905139d19363268b23066e2cea29ec56b0a790f161e2872b1742139c6a4477da4ce00844604777981a301c2758b5c8ee743ac132915a8e67069c26d472da1423f5c13891948e432de41c58b808e370e0c5bc46ff85b60dca1fbcea507ed1a2e606838b17e11a0e1b7810f05d918ae8a98fbd211204fc8ad45b186fa0e245bb45a987421b9c0188099021e0c922a7cfc722e609c484845258e724a5a264c8cf11d112365758bf706562f9a244c2db1311058e0b18cb288b34c3c25e41cb8d1616a20ddd0ed211609948b141a184d209bc832416386760cdc584407f828606ea02ac23d0395009e1cf809880130b7439040038006009c3a8861f0bfa486cae48008804f009c0ad8003049603cc15f80091d820b0430680eb003a015402481a100fe56ec0b1893b01621aec3e188e882c756ec8528fdb233243ec2b7845880ff009c0ad800301e60afc0048ec10c1a03ac0b183e3021a0bd42b4807e85eb1f3414b87cd052644920d0c74b0c3e1c7c2444055803a009c0ad800301ea03bc07982bf00123b0430680eb1c0a015405880b70d760d949f982f507c604340d0807f84d6116202ac0031c0a009c0ad80f3057e002476082c10c1a03ac02a807f091a56ec49d8fdb2332116487d448d80aa01fc0018e05004e056c07982bf00123b04160860d01d6058c1f1810d091a248cad5448d927611643e689d7230111662c689a680ff000c702802702b6092c079823f057e002476082c10c1a03ac36b874b03ee187c768871f2a5a1bec37b83550606123403f82f5ab7620b4196858d134e01e203fc3e3021a013c17a807f0ee61ddc8ee921318ea4ea202ac0031c0a009c0ad80ef01e60afc0048ec1058218340758f9908b2015449d84c907c6043403f877d2b3e20544659098899320b419690a50f163f6a22cc74b0c3e1c7caaf441388fe1bda17ac54f21c2404c149803520ca14f4856424b8e361cb430f4163804e000c07780f3047e0afc0048ec1058209e4a0580a31da24fcc565855303ee035c3ab824b11d2058c3e195aa8497019c0a683f680ab3b442a980a31596274a013c0030582009c1ac830300aa03cc15f80091d821834075824b2b7601e4416832d009e16346ca87c123ba1dec3d9888300f605842d980350ad6402c17a90d4865b276c836424b8582009c1ac830300aa0afc0048ec10c1a092c196856907c609ac2c687bf1b290f8e4f08293052e4362196c24b0006015415f80091d8203acac7959d0f99092e02a80f30219009e02a800301e608fc15f80091d820b0430680eb07c6092c3159095065a009a1f1c003057e0024760823f05820f8c125c01d11aa092c19143e3800603cc15f80091d82015430680eb0c56574c2b480270a7a00dc4f1432da2f215bc3c542d9a21e4224149915c80ab000c15f8ed1047e4fcc06b8757281607dc2a980ef01462b2c13c80f501e6002476082c107e6019c02a83590f4908fe38a8e5280ab1434008c3231c8a0c92004c003057e004430f80550012) (q (ReplayFast.packedGroup 6 0x2bb4220898893c7028c35149e18a924b824e3ccb3138e32cc5e9833315bd277ea5a832f1891277601e92e686eb042c1ba49db852639a24ecc32f19d1275e210843d1c65271e19d89c693a713ec3ae49d1978231ac2d78c6885cf30cc57983351771043eaae8639004f043c085802705cd273e6598bd90b5e32c23a4c971082d17462e885d5021216ea35ac7490d69269e5938b2b08822ca24cdc99b279925c62e889708cff19fc4d344dd88fa105c23684dc8cff2af456084431ab507660ec867e906f2f6441b8ca082c7058c56f8bd7067232ca4e5c38f07123292317ca7d0c5e29e24e3c331160d270e37b8c56936f2bec62c8bc29363154c2a585be8d47175c351828c934f2afc6ac84451acd266e9128e40933355ec69246f58aaa1bd24c4cae917ca0cac5fa497fa4622e6a462c38d19d51e963d28ae68cb32a3c60c8a8f118a19624bcc7890879259e38f843c8f0f2ffc69485af1a4d193632695d48e830814ad446cda51e0482147c7510f0d014e14780528c1309c430445b18b62548a0f9c1f3133117b601e85ec89c315d427042fb8e820bea171c6cd05c5080610092188e4f1c9c0d946c187461b02335c14b0cd5240e1a3890291eb0bc447a442b883a10aa341c6410d05048611d812092bb1694057495584d63d8a3bad5190ee9253e19d8aac929b006492249398f163172498c0e901311f1e3e395d09237006448d47a5a4861e9241bc33516151f7e5ea87df01fd1ffe41b87fe920f0ce45ad48eb8aa6008493348c1866e0cd45a4483793860cd419d8d1a8fff2fdc610833915d51ec6a8c87b08f9b339c4b344638b32166c25e8151094e118c3ff4375821e0262171c2e306e91e96592832916251d1e2758d2a8ddb266c17f46a386da0bfa343c55b0bae26e4057454186fe33f228ecb7b19420e3465a45178e961bec23f89ae8a1f1a1c05744c9912a10742484361926230e2179cb6b18da319ca798c56858318042d042bf8c76499a06cc0b1016e00c2040c4bd00ab11c46c440118f9a2bda001c003058201540088bbf01b202042648bcf06c20bcc5dc408180060b040088bbf00aa2b7415f8bcf06c200440018bb900060b040088bbf057e2f3c2878bc90e8e081406c83a1003a02041d786a3064e2f344ae86850a8102060088003057e2f3c2878bc905822efc10280d9100a1ff443587d111d602040a18bc723be0d0c28b8bcc857f036400182c100222efc15f8055071a0e045dc8b59177a067416d84ae81b30044001805505822efc06c84c9179e241c1b044c9803a0e341c08b59177a0e7c0ce84c881b3004400180d90a3a4be45e7451d80060b040088bbf00aa0e34a9a8b5881b300440018bbb15ba05041608bbf0656081402a8bc924a620143fe87d101b202041b0cb5906fe2ef436486ed1771020600182bf00222edc02a8081178a4d9472f827906c24a6a06cc00300222f245dd8add05822efc1958055179e0e345dc851d16b1004600884b701b119960ff83ae8a2f0a74af142f3829603cc33540d98582000c62b805500060b0433285170b5618743d2812d01b230e444e82f28f4b145c30e85ab0cca015400182c1057e320c06c889d18ce0bcc460833717120b6ca8f42f3841a3c8c27182f28ddb19bc4d745178cca000c06c8517025a1bb461c45178a2e036602a80030dee1994008800301b204b446689371e4630e2096c337196503663328011042e0154001801d05820afc079812d119e47bc4608837185a31fc06c83810f4a314241bcf2309c648f441b478b96e60e3464046658972004600182c118ae004497c805500061bdca9a80118582000c62b80110c3a16ac02a8003003a0b0449c8665120e2b5c4a682f309c63c8c3c58b870c8a1b244d742f38df61bf4364864505e62e224a6c1cd0d5226ba332c7c7066a16e42db866515e524e602a8003120e1bda41bc0bb15f91e2e7918aff144631f228ec51d1e45004600182c118ae004497c800300aa1bdca9a80118582000c00887c70f160b044838ad7000620dc02a478b98ce1bb63c58f228023004402a8003003a0b04376890715ae20de3e683351272494c402886b18da48645b546ed8ea208fc35a86570cc21bb430f478b89c61d2c451871f0df5147602a84e3106d0046160800318ae1474254878b058214741ad805500060afc4838517064e00447918939aa0a31fa008c3590022540c1e2401186b2055c3478ec1002233ba483c003113b02ec62f451d85821e2c1ad80550006227428e95350ded14763ab851c913b1e2c25e4837842202ec09c923d15f91fce0a193448f171e2c00184b518cd1f36582838d159d1e2e160800318ae000c160852b064e1ab43c58055057e3c8c62f80bb0dfa33bc9c883c48def31b41c68b6a8c6b4ed437b40d987422f6c11e8c4680ab000c5e082c100060364b05805488e73e1412fce691f9d015602a80f30c6a1f3441b8217057e000c3068fbd22ba4224239826321d6121412f47cd81e6015444d463581e6036402a82c1057e000c30687c71f7a18d48ae84730afe422413192c321d511ce7de9151007215cc1e7880f242630a490f84728c6b03cc49c4473a21e36ec8aa40d980aa007415f87510f9a186c0798635042e20dc239877d25424c9412f8685259e005c010802301b21e1c24d812d0fe518d607987cd0b6e16e430d875100aa) (ReplayFast.packedGroup 6 0x62c8f7814d0d0e26fa0fcce9f0f6d07964e18965025a07944e18c830c36078c4b282c30572516c4ef8077041e000c048803300364b5469d81f90c3a16ac3b682e906da477c9978449135e19d41fa843d10e23284af883ab275d1db61ae817b041e077c958876d140328040ad8e5717b2098caf8908893bf187430d8537133a16641e849c38c36259403b861d03c60b0c15c817b190607944dfd45b06020bdc1b689be92cb207403b494f932610f4b104923825e051c0c5416f82de245624c938c8937041c24d46b9922a1ae456849158712259247fc61f0bf617f40ec468b93be52ca1c0c9ad18ae31341c08c6c8c9f1a2c5e04451922a270a03bc07708a2193a475c6df14bd114603b8451105f292c9be82c288a3114425a8076905b253c518445180ee193c416845117b120b603b88ff0eae141421093770006186c282853503c623aa228c45100ee193e001931d0189114647f892302c601dc41694d50eae141429a81e50a56000c3278a1f079e205440687bd105e11447c18a0109891146306845100ea2c2a491c077263a248c00180c4937f112429b492380ee14143ab853503c6108447f80030c3623ae052938d058623ac18082b9277211bc04e48ffa51601da126c75113d501de12680770ea223fc12680770ea20074491456d9f320b0c4df829b0ad926fe5378bb88f3f45dc8be86e322e9075639d81d48d730e2c56d465b86da293a18fc01d0cb50b565b58387189905de3a8801d051e126a080c155145101de12686a50c361d4400e82c5015e1ae41618077063e0fec1bb81e903c207c43cf85d705a901de35c824d0b7200742db861b0ea21a9416280af09e204141478077020205dc4df827c82ef0e4c49b81768d7309343a886b900ee0e8c52843c784160f1a528c24d0ea21ae45284a538b9a295a528c24d0c3601dc4df8a3f84fa30d203bc24d0c361d44352801d051e1aa403b4a338902108203bc07714a528865108bc894530394ab249c5a8162714a2d49c78006486cb1045958b9a0912126c24d0b2a3e6425e91df11aa1d64144c00305111e9e3d38d0a8b2b16541268003097a477c4e388d50fd6187430d800328660ed4475961a8b2b093464184bd23be235415e8ed11452277a144d21b0fd509361268f9917824ed4306851704fa30340518a150c3e1d641618bf105360e2c2b6424d94a20b0c25e8c83049a2f0413e82af147e2f62126ca510586186c001824d146609f4438424d94a20b0c25e91df058a320c30e861b0006028ca2d82af147e09346c280c52c42209c0ce91f50f061a02126c4bd05124ee48fa85952982127c20e8537049a1242144c8711402585c1444a3fa8b6028c0018a65147e58843299484947f007418485950a6e28fa528cc83057a3b44528827d17812946a6a882d14a2173413e80030c1a374c531824494f710440184a7196be0e3c60e456da2b645442b68a7094df29bc5ee4a7996c20e3c61149b5936a529253bc129037e003c0184a75a2b63ef48a890eb007237aa233c467290d29c68ad8fbd12aa43aa537c38b17ad29ae238846f0602491a03bc65f05f201dc1bb4a6989d235e2532c48108fe0c02327c1e303c21204327824c945328a4a6a4a63807e3e0a510c44317890b66aa7916484fb09f451082d894c3422496d915094bf15cca3683ce94bb458c7df82712115296695585b28cbb1974336856494af15d47278238929f295c19a894e94af29d419b8a7e94ab23045934a5385f250bc180412d825a2f62080ca1327ed018e031810094a341c486b82631f510fde8ea825102ae0fdc3734a4f8bae1b52526cc090bbe303215fc121057d292e3ab9326903b086440e4a49849e0b0a523c22d008e028ca0586bb0499264e2cd8992948b10f4438412d825a3282305c12d186512762c4849c81cf182c74480e72bfd290e57f93cf1601290621e80e526491da605c8768947f028c095830093bf277c581833115e928f62248564947315fc6294a358c1628ce07382b8946329c454a833915151fae54687eb180d23ae96a859b25461704752857d271a0c02144ca77166e110c5994287855a28ac161855d051223ac1434a2f85720b0a516c64f271901e6086807894570ab46174691815e164c3484a2987c6099c08647798bea0b0a006c00d0ef1289ea9092a09447288c7c782611f41288e136826720d1288614a829720e1287e01c803d1ed928762fa82c6943710dc8fa85a084fb09f484a4a1986ea0bb2434c1ab001d1bbe1b581aa8da3028c06346558bbe353a327c0a5084114ee32a853b0c9d04ee27c86d0825704ec0954525857a3b02043c5df040e1cfc2758087071e1bbc29288690d2e1c1cab84a178146285615895409427284c5848329160d284e19a832f19292846ae19096941f09847b54a0d8c764c92505d32500462eb2504c4411629281e0018a9c81972f640658b0a858b0e741624a059772032c5794a038b3616fa500cf831f7a0a5c7e543a3992e2c2c1978bd885d70dd417542c587460b0e16282c293ff4a648fa49fdaae61c2c1d549fb9a56340c1c68b9493f3343c2d78d0c93ef469473490ca93eb34947918d0293df27bc1fa44f7a0e613dc83149f18af246fa162c003058927be947859293db385c8fa49eb80064c9c16149e98872100c301945e85e7245417949e78c5e111c5a34989891a)))) (q (q (ReplayFast.packedGroup 6 0x52410b80030b8622cc9578bd9186a2dec65a838f113522ce25c85c3030226f46508c3516f60e244e54719897212dc00e8149042e000c142871913422fac45992af057616d4467899129a922ce2e188b305851c6649984b9096e12b400182bb139e32cc5ec8c87192e32ac4b68718919f2ffc4bb89a0916726645ff93b923aa3e6228fccaf194232b461a851f16f51e2e05c899886db4ee44cc42d585aa0db45d0838517090b5616a8c6c8e430b140b946ed84c243f2367c0030b85153694082b9146a554226ac57728a907b624889bf09aa1bb20a4c149016202ec05b812f03da085c90080f327f90526079814883170e8437583750d9d05364b78c068293085c0f6818b029a05240f88003292612dc2428a45003a26844cc418b890a062a171c78b07160e245da41ed81e607b2117c2c5013107b6171812f042e02ec390822f119e11f4900854d01de149c0e481ed03320bac1a082ec8e430b8c05d812f0906085c0ad847d096e367c900854b0392233417f86fd033a23cca2d8a771d3a30d2377d5370e651b76162899485c7060417146cf81561bba360c1090b850d869449299051a1b3c26c42e385c606240ba84b708fa120c10b800329a21b741b0839d01de524c24c86fd0e6201f42a0851b0e4244121b0c2e30dba000ca68846d031205d425b847d064e24cc00e848305861b0405080492926031c37e83d506c256ac39688b307891b761718bd8832b065436e42e38006583c1a0834b08da06240ba84b708fa0c9c24182ff14fa0b8cad586fd05e50b8ea0f801d042e0b0c51582b501b61b041ba868301420124a49803109b2031c2ed825303560f54171856494fb1bf44c649f1846e564c4f849e981ba27a2531cb6f14c529de39690a1227a40ec707919492df30142738b5c8337066c8e5896f0e9129d692583150f0529be149911c945b28b4062451bab76146c14a95aa934b269484c482798fe4af454c4115803a00c408a80be873f0e7c4134635818a011c31a49ed93da1242534d5a1164d297e30095b484ab09543ba495d84b21684947895c93473dbc81e82712009137e38f84de91b72c5caec448b89163fcc1378f8e915f0ae446d8650822b1f5408a445588aa243240dca5f115d072e30381ca88cf13f423342b78ba60ada056c0ad1035118e2ac8462931f08444c749518456268a4a2c22b12a1227e2be889e872f0ee41cb46698b36572227fc4ff0cd11bde4a286f694c731fc63c84e916e1298650a81e4918b23145d88bb509ca2eba52fc3392b11296619d8ad49397226c530472198762d9c2758c3886c30d844e5872094ab04dc0948030918b231427584e71af927b60e48199033e11a24e5c9cb06c107960f280ae8e3727b451a45b18b62326c38d8c32856f0adca86450f8e2a143a528c20b150507be84481ef22ad293e2d788a0948b47b421c860707e926be4d78cb0878301741e04a1ba3aa286a2a0d1f51d821502519c8d30f1247b2459c8b309b609540d34a31a2fe4b6c8504111822200c2517c8d308790e7e1cf82e4881300c446984088c7b168c31e4993897a538c4c94a298f2a046a498c1c314ed01ae0358030918b29a46c146ed8dda482c4df467f807200f47b44649a3ea19fa2a0c439086e0394ada44658c760c5c498436f86260c541b7846501310e1e3248541118a0d741c38648871b34346a9838d1739287e7fd82632211280613882651f4d277e6a98d4f088234da43dca8d1812111c603462f8c5e2d142228b508be317c443d48d381c2234a4e1d1c51a4d0156760805520d526fe9e382fe83970fa40e549af953a111c65748a18e7a228434f49a584c643d2320c6411add0dbe04c836f05d5264ea8584da8d9b1b349334965aa6253ba2a0c5411a21257e0cf84da929f507c12c89910d060482491cf9521a609ac8374729a13a5044839450f8e3a1c94394850e804f009c17448c1a772475451a48698b5e468a3c7c12f25691a2619b8ad88c17182c5dc41c584762f6c0e281c10c7614a233ac8c11a320cec52a4635838623f2294c1c5038214a22b6c25902421b2411d8bdb04b2095c4c881210042008c3c7448b84da09cc865436d87060e3c67e42338156122a0f2c5d706da08cc261407783ca12e403b424b8e9618d20f2c24b03ca29b434441e5849601dc097807704964b044b280770496083c0e395fb03ca00744de8675182907964b281e50c1a29942b6476d9736110c5cb46c5809e163452c468985861d2c0f293268c9f27bc010802310d1092e03b864f03ca092c023800312b24e34343c09f12bd193e327807703ca08fc997881d17c1193e0f28077103a2fac30693b50d0e33bc1bc80a3142a3e64451864e8d0f316c53a45eb807a00e47b7406b8d7601aa1d5c689265d079603b84b703c907ce35d92b4814f029c2f541e583e6000c0628077025e000c03b861b03ca07cc0c58beb0e0226940a6894e83e7079403b801d124601dc0f281f30c36000c1d580030d0d0eae0c58beb0e0226940a68993148907ce03b81e5003a248c1d580770c36259400181f30d0e1c045174687a71a029451941f383ca259430e861b00ee000ca058bfb0122062cafd8033029a07cc343945b06ba277c69d89bd13720f4450043ab80ee00741d58675828e54e21d5c1e512ca186c03b83ab05861b1415c43ab8006187430d940b17f6) (ReplayFast.packedGroup 6 0x5bc00e811121d2015c8a6858d04ca15bc75c86150b66220c3b091dd000e0a6c0be8089228e48841f291490846029420d80c10e0618cc0e1897c82fb046c843803b02fe408208dc11121d2015c8a6858d210e09942b7914f0c2a16cc44587bd02363d7a0bdc057229a18548a7416f81e6421c075811121d2015c8a6856f2b3e3eea02bc11121d205bc7dd908704c6015c8a293eb228605c614b914e80af121402b416f8c42015a091c0f32bd1015e02b817102463eec0b791450afe166c41888090956018a0b8c1231f7605bc44a914482df0444874962b210d048e02b811581e60104af44057822243a48a39087229e015c7dd826325b6451408a87b30f761d844099221229205bc6cf4115a10e453c2ba944b2041015e8108123229e015c89d80032645015e8438575022243a48a3805700760984a2587bb1026509c7dd87270229048e091914502e2534417e8bd882e30444874908704c61c9c7dd4123a29e421c496811b852e450a088c1230222215c7dd411182360ab48869087022245348a7829302e205ec51c892d228905ee0b8811b022245342ce914f210e00dc156910d0b9a0a4c3068245228a15fc2e0417182224534359812382360ab488688d91f76421c89d826d024505be8438037083604520b5c17b02dd048e843914305f20a445dc411182360ab488690870246421c0888fbb04e22f0208ac3cf2289044608d82b31d7205ac04cc05d045601046b680f302fa05c40c1890f022a044404c416b85f2046c156910d210e44ec1378bb902470a448a1411b823635b47dd81c5229a421c0b087b5110a1eec3bd87b30ec209c401b856f1d8248ac8a3411b838a45340ad8083024640840b581ad02363eec9f882c3058e0d1440e411ba10e046c0b0416b8106450c0e2914d210e3ae4062816b1f7605843dd87b71026484ca4a91450092107c048914f2296443437284e082d7020c99493ab27e21694487933a8247020c8a181c5229a421c75c8047024625649c68bfb014a027c886914905222dac140816b1f750a0684382910ade22443d987b70f96484c140914e8247048c023822b1d72083c0df863b0d0e00c2091c08302461f720b7c08302dd07162ce8259038a0b0c19f82f8838b421c8a7932500ca167412c8933038a28e42dd914510c24434149892d9cd2421a0e2d14f264a019401180171d8208ac8438eb9000624b416192d5042607149c38a0d22961bf48a1819f052e24da499c83b068e0b0a496c61b145d022602f8088801b00344e6490f921e2532479c2470e4d046e901811a8de71c544f946f18de61bc424a8a3c88cb11944c848df80064b0c467c08f00ed14fe2bf87c486df0e7404180470a7d009e1b78026916711fc10f45e3840a19dc19c85e290a7352c7918d0c8f5719c4057408181020d5a3cdc38326a11e2e2bc857b22cd0d9e3378366845b08b435d80df851a0a2c06f8526848318c407f82410f551d8e6938aaf088a347a3aecc69152e111c633408b8036008c04547198696023a381c05901d10c6618c82588d4734c406a8c8e8ce3175c145465b8afe0f62327c95b033a4fca31ec41f0df916a60518aca8aa7342c1c48b9a85c70b8c68e838f1721153e633885318ad15366868b9d1a8a3c5c6a941ed83da46ea29ec311004d0fc625483f081e30c4c07880988a3f088c2c585468a3300d429e450f8106000c52144a786ee196c057448b877601443b14413844a151a205c59307e90e866a385af1a890db6137826d1fc10dae2ac85510b7d0c964ff88c085e715a430a896127b90b2e4cf90b0850b08ac0348030842f445c848829322e907b686582932269062e35485c282e7122c2a740ab81560dd41b5897282930ad44c140f181560dac74c82ea813b143c253408382920b14078809d02e600740414149813a02c405b812f029200743cd414981de052404e812f050a12e425b80bb095a000c0ba85191286067c0c58341069626fc161866f0eba066c8fa89988317027405d8ca6813b03cc04e4135aa5616a2093c7150e3a104c966409d8972000c2e1801d03da085c04e81270266052c1d084990e0604d400184b703160d140d38069076a1c5c5178730834f0d1499787150769062e09a82c3049e2f640c08f98813b07b40a583a1060e23a416188df03da085c8f7814b096e12b418383a1000623a4161809d034e4a049dc878b031a062a0d3c09d03da0c1c161814b074223a40778217096e12b424c8003034e0db41fa854d0aa64f6c1b5828c834f07b40a58217060e47bc25b809d074223a40c680b90317069c28f409d83da0c1c161814b01de085c8f784b72bf60c9c2568149049e54dcaac854d013a1474ad5898c813b14440a586fd259a10842378325013a10140c541ed81e607b2129c66311a107b600e8003095a12dc38c813503da26843808beb2a6e0b2c532892d05ee0bb453592890d0229144cc41ed82ea085c0a48719026a0a1424c834b0006583c19384b9096e12b400e815b01de0b0c474863d277207b423f82f10cbe19c433782f3131a56ac53b83c52732266405c84210062102c129856483db0b0c14282ff03da1a0c32782f30eba2634ad58121056a0ddc4b5464f8a22266231ec54d142a18f423f846f0cbe19bc1b0875d0c9e0dc4348463d85fe07b435183750c7a0dac05789d303551c6638c81810972)) (q (ReplayFast.packedGroup 6 0x1a8c041800301e654bc05d897f01aa1cc4ad5851b071e10bca8e89de81ab25fc0fd8015132215b40c689df01aa0e3c08c862c8d470cfc372462d8d46336c647839924ba0504a0740d59a66324466e839b01aa08f40a0940f0c59167e145800311161d92145c28b18bd0f964cc87cf17290a2e001828b07ca167a145c5630576086c1ce828b01421e82145c28b0ac60aec10d839d0f43000c07988e90f425344add47a1862e2642145c9070ac60aec00180f32a6e1e841458e39136256ea3d0c9072a6e03cc2b182bb00062664a68851b04ae1e8465349078766000c0e092fb133123ce1c7811891170ecc987482593ca0a5c5374563904a086c041800315ca30245ff88510176142c2b18b5d149a303460281fb071e1cdc6ba48518006568a412c3b3000630449878bc290330cec9e043a18742301237dc0b1037e1b9c47444ef808a13ba064c0c90df51f5e43f88dc800b001411c445981061162153c2a712d105ae162816a834f08640d3479f8106291a392c671266d046e392811a81130114044472380c231ea070c0e10e450836106852b15ae020c52843f784560fda3b3c1eb13ad1c9e115898e8e0b282c9504703808e24c2376c2110fad1ae6162891480c7166c03140118d720042372ccaf19521cc42218a068d9b029c14546a78e7a1cdc6aa468789524d8a1a9c08306a518d63be95d68c67110466645b3ab8a0b0a261c9251a5511c623e821e87cb4dec4cc43778c2a299a1afc6ed2159091e28989468003417431a905d0002413c2e58247208e0ddc2b9876706be416a1bbc247208e00fc806435f848e411c2d98f7d06ee4032000d00d0c663df482e8247208e0d7c82d80010d990dde9f5800184c609b480a800120610d7e82e8247208e09c423893eb0526190c80f424786be15fc123837706be091c1f2904f084a0c1482e905708da414ca2b88251032488426143e588360f92262c4bb0b85130e29f901487cb367c1af43779406412a1afc35f1efa011482d905d0c2a0ddc65f904f048e017c471937520950dde82d905d0c2a091c20d8d2686bf416c1bb835f201a0f9482e435fa0b6403412382711795091e80682471efa130c823803920ba0f3c40a87bd0ae60d7c1f282348987403400184c3203e0124a53905d06be106c82785cb048e3df430683e514cd130e1af905d0b9a091c7be860d201a0a4c533435f848e3df41af903104da40321afc35f20b6091c7be8001202a098c806435f848e3df4138900c848f000c2d9905b201a130c02f805d209640541af8265048d130e2618003098a091c82344c589860104806803f0b66416c3068911005e161480a8f052651130e2d9905b201a09bc42b903086bf403482385b320b615bc306835f0d0e51021afc5b320b64034001826f264640c2000c5b31efa08ac00082ad098a407c306905d0b9a403401b83e506be091426190470d4e03fe2bf92c280034174820859d04b20c4400083030b663df480680370aea0a5c11c87b30f761f6c40980ff079e414c2369046898b417480688510b663df401b87c50afe411c37288150f7a410414b84c489870ab480f82b51c12130c806904105fe0a44618435f8b3a38241ae8703056a0d7c261c3111d7a36cc01184c30d621874629470384b20c441afc00106be4102372c3d3208d1b361f293ea8c67417431985b320b618548068265005e411c07982478b66416c806856f044622c4123904b0776162c20d905d209e172c9ee84251282220a343c88910264f3231ac3e52019037e06f92d48b67403407993230b1a411c2d9863391b240522d9d03104c24b6a2c6c0f311e511c680a826b0b1a4174a24888b0f7a22441f2c29720810dde30a905c847708ec5ed8e6d00c201944a142d787ea10f20e1c4f309790566354899c8027205c3b08051084a004c1f24081890a12045168377058a070c0df801d02b202d452a863b008e24c4240936b05ae04bc09c848508e216cc03b842101021d44359921b0c3e1c7ca4394828b670ddc09c89ae86ef0b140e181bf003a056405a8a550c76011c498848126d60b5c2428471096a087c98887cf270e1c4c38b9487145e0ddc2dd948486ef04e4af995ab17b1056602380c3014a1204162863503e205649c383e12c4105660ac84a9138505662438047058a18d40f894a7121a12040e1812f027206fc0ac85b3138612d41ad83768b671c1410f84bc89c31a5c042439384e609b417a90d086fb1d6415e86cc86ef5374494828304fa31c2199c90716c50cc61988af117da0ccc6124331866227645ab433186760cc458e4105a59a4aec0824319859a0b0c30082b885071e7c8af91590dbe4572140c281194a30ec1be8c9e85031b5c1c983850716326a0f7c2af0585071621b82b7087106860d081ba8307060c7c19093211630f4830418395624fac7df8aef21d905fe041835a82fb07bc8af402786ee009a0bdc615212505c60b88335067633c20b8cb21066e2c7a0b7c0830006269a025c00b00960a0c14d926682431c7438a81210631046e38a8315073d044648685290189015e2e192c300ed00ce01a800784e21482000d08700ae453408890e904ca16340008fbb0ade450c003860d0b66222c3de81711121001e02b914d00023eec843811121d215bc0bd8955053605bc1634001a29e421c08d803b204200fc8a280010066) (q (ReplayFast.packedGroup 6 0x16e0208d8f1236022c047805b01be038a2eec38b0f4d16f63468e6c866315f4224856485d7166c29b429593721a0c057410b81e600740418327017602dc058810b052a1b9c3d883fb0e2a50cc9a342958176020c3d2810b0efa0c9c7cc80bb0106000cae285ad0bea0aec19887130b761a2c76894d5070a35bc2ef8cfe82170c9c05880b7017603bc1088003021616742f885dd033a1f6414a83010afa1aa42de42958106000c19387270b5a17d415d87150dea0bac14a47279492284a085c327016e03bc00e82110106226c39387d501b2126c08580d1029e0bdc1d147278176084400181ad0a1a01a40ce819f0382090c1f2810718be087c4d6470b8106000c668808300060cd41948b188e074ed491746fb8e3e37048f641098212320a21ac70b0d3d0d7e00792a284df22944f841bb886a1c820d0c1bb03420d7a134c26904c209bc8834269a1a209a483642c5858a1bea378c2c512151bb61628a188d9b0b14a7a4159858a0562360c2c5121d044616281108d630b143784465858a119204cc2c50131102e162840a81e30b1407840ab858a02aa0a4c2c50291066e162819a8d570b1436046a3858a29820f2c2c503c91a5e162895c8d230b143814529858a14a2346c2c51285199616288fc857f0b1415f463f858a27ba31dc2c50d210bae16282ea8c6f0b143a44375858a0dd2316c2c50dd9174616285d08c530b144b8460f858a26aa251c2c50945125e16284968bf30b144c045f1858a25422eec2c50e4d1696162868c8b270b144c34523858a2642286c2c50c7511561628454894f0b144a2449b858a23a2046c2c50119003e162800e89330b142c94495858a1432227c2c509311126162849488630b14a724401858a4e621efc2c508910d9616283de83ef0b140fb4109858a0422068c2c501a102be16280ae85e70b144c242b7858a1d2c3638448854f02ec5ff426b831a47dc67b4027858a10c4a80802684cb08146af42558b4a09520e2d31d020d06264fc8bf082370b1429141079332000cb1040a7814e285c16286b105de042424d86c9058a0bbc083811b054e126c53a84a6814f0bbc083811b038a029c177818907660d52053c2c5062603c405392d7055e0adc30e85ba838b0ec40bc835a82ef0b1430d81768313473c153861b0de90416162820f11e10256022812280f74ee46dd81c4807317fc9dc8a4080170b1400e903f04d600e48199005001640f42bf807b0b3a02540fa88d920763dbc9618541020a12d43ce87eb0dbe09b400086ab2045025601c9033009209ac044407b807240cc024826b00f6022620d85dc80f740dc005903d007240cc2c68997009215fc802826b207e07d403d82932032028c0488a151d96251c8f68089263a1faa044d3ed107e08542dd836480f700e4819800b207a15fc0fa903b207e16347b79005006e265c2ba82350f6e484c45686df00a7120c000400b812a40ec80280891ede00dc2d589a3207e15d401c903304d61854024818911220a4c80c8053012240dc0d685cb04ca220c4448887102e1dec42f92130bc21b7c0008477207239fca2b8401001639c403d4265a00a02247b78189112216ac4d1903f052640640518a15007240cc04a8053009209ac048894723da18542ba93dd0e1a40d4b0a9010831316ac04489a3207e401430a85750f6e1ed490988850c1e4f74386844e812b025401c841f2065022601c9033012a107c8028039206609ac1328095207e00e4819903b083640dc2e585f100021b7c37e804504d60074179903500be022423681891cfe1ccc1808cc48be300e4241903284cb09941e09010812b00e481985ab207e1854241847d000240ec36f8094807300e47b788d9202240149e688150f7a00e47b788572046098477c402f8c2a00ba01cd005007201b44d192da807300e4036903f0ae60f3c40792130be2183430d861d25b609b44cb90230bf24064307c293185117e61628ea7055a008409087aa8be34b6c13694d1204517ae2bf8a0284d703cc135800301d640fc7b785eb0afe53443e290232022013c4ea90048bd7000c81f903d0c2a268c604426ba06609ac81f80f31ede000c07590052c5240443e2854b10c2276c80c426ba06603ac81f903d0c2a03cc7b785eb125e09ac21190112c2a40d44d18962889f404481a844f203116ce2d982c68bdb30d4650838916f5172616286cc8abf17fc0318e9a89ab0cec52743fd8bd21014420439b873617c215bc2c5056e1eaa164c2c90f7221fc34b86df0a750e6659a946a86d3206c5348b488547000c467429f9bbe283214ac59d144d092e2af900e84531d1433241dd83ba0a5c148901c83bb402c14a900083231d4499340fb904a5662069c57719250136314803511f6013477383fd08d63b82026c5710c5200d426a920f24821b6c36c880b009a203204acd2b0496349a026c5ed0c6e07ec3ed94a30322527c31480fb045200f41dc80d306d217343d7804d0c5a161c14f404d809a02543af40d38cf20e640a080fb045200f41dc87f10fea1fbc3f188bd03ba21f4a3a94eb01a6161c30785c9054617e21b2c36528b509ae1358dea8c5b1e3446194ea8b3f07fc216456d859a020c41544d589aa007a2b1c63f15090e76371905485174a646dd878312f5079e1dd81e681ab0ecc145930f0b3e0a2c2b183b30576086c001839d29a2) (ReplayFast.packedGroup 6 0x14dc17e8a3e820708542e18065264a167424286af2982040c0f0822b2772011c24080310a6a02942108106842b000c0404161807e19fa063c03d007652da060c3df0b8102a620b8dc109a60d840544093849645c2019c03311620002034c2e50c820ba2019c0f30003001c23e920108da152c000803312be521c05284150e3e100c0444043a20a52e40b94033a402152c92d80070906121423e80010dfa01a402489471d9610e401980030b6900ce3328215020d00060038001018a524caad826e8003524c900855108da11f402486ef00921b4403492010ace11b423e84850906367c003804300023fbc0608ff702c23e3a000c6d10086024c019800120a2412421b9009209a189c1df858b1122088c9ad403380861b44168803322660ddc8d8409383da317a019c0fd006a010c04980332359024e1388223018e024c3c2848a85a300d486390cf219642fc83d91e7216e0efc07e86270b16026c11388e082c300ec31381611fe63fac7d982930b7a0ef20b0c62715c222ac45a88390f7a0b442a388b6818300047b48f771eea3de428f8f7280d348042a5846d08fa12142418d9f0092001c03481e903e20304368839d02c248042a58007014a10544b384dc82c3136c02191ab219a46d482a91bb1fea46cc89b83bb00a2088c01d80fd0ed605821ced44d23ee496c062843f04df4dec083424ba05e11348be40c188fa12147658069a402159c236847d090a120c6cf8069035a1bf40608543236a46e486491b71fe21b8c1388c0c80d3012403480c48183148c8ce40439a462e542748d2a800f120c1f9846d090a1294024847d2402159c2a8845b07e2010c2a181ad000e030424183f308da1214252804908fa48042b3845b00861524a608543035a01a607a86dc800f001c8de8001233a06d42c040078a46001c1258069201606d4866424b9ef606d47fa40698a46001c31386fd006e01a413785210f660e741c7883901fa092c9ff4069ab7609c403491bb0e66244a2a1c581000e148e85291991fb609c429140078a8641648058f7b073a00dc00345438a86433448c8f928a8703f401d8e030a8646ec1388ff48b033ff486a91bf000209c4a844523a32e148c00543f187e248042a484a907ea0394010854b08fa012424280c7042a0c3c29a925b0b01116e1f9846d219212948db80431fe209c45ff4033877e088c313864b00163f5c8c4872d232a3b9407e81610b9600cc3d987b90f5e1b6c36c883910fe161c2c4845b0e92211c9ff94ef1b01192e14b88dd116a1ef491a88b71eed173e01d82971ced092e569815b04950fce1f9847d09061bf42da45818e2e47b21f9c003240215442a4804907e515a61498a5287e724346c2808907e6234c1f04043a402152402144a58afe166c32d85c1002e12ac9fd42e385c624e221bd01b20120a4c82a408980920222031c8950afe129421b8063095620c2291d0a5030a464a1cec00b0dc20e72238c7dd01221942182c4850ad21acc2bf85c30b821664291846d0afe17042cc8597112a20c421b85c30ad21b3c961830500920d942c0834b08e20cfc1d8899310e20bfc37e8683039216fe1e28ea08b030b0c18c8651115e07ac0f1864a8ad3121418045479fda0a4c7d8452393c60d9221bc4a5086d13be291819f0d2d11368ba81852129092e226845a80a71e04812824b00a6225481340538f02409442a8781204a014c277902b0f024094125857f0c4e367c81785cb0ae21b7c2a385bf0c1a17842e088930d262d522a3c24b0f0240942c2859d0a8e089480744ef8f0211f4812424ba00640b481785690c2a1e0481287830a96160400085cf0836107c813902b0b961b7c2f0888f110a092c430901706ee13bc7b6424ba05a40bc2b48615201e092c38645cfa00640bc2e7902d0f0240943c18581000240bc30a847d18de40ac38194ba8f071e0481292010f02409420f902b205a400c81787831eda09c401b848308da000442190288f071e04812841b01e623646c7808f0496238c25b87ea8f0340bc8019023052e39a22e7c2972045151e20f841b2056151c81343778b9e09c41498376894f169c03484a681a3011c068828486d3110c1b447279cc22bc419c8bfc891b236c2464673ab6e19ca382c1c1016e02c4373849a8ce714543e9832714da058a2bcc017004229243d844cf84224dac00e80d8899b4cf439341cd839a046a265c6130de90afe2a084cd099e0afa002c5790c4e132c26088ab116a20e43de800508b9198661a8cb50bbe32c232bc81d011d192ea3b87dc84b3096438289c88b7b162c7f3415587e6550c0aa85bc83f315d443786df03f1102600e8408852b00dc7b842779072192a0c2c03b10de1eec3c987b31072148490384e92419016e3548d3b0afa016c339848310ae237c29b84ad030a524441085fd0006121c17b861d052a09da302d28f06c9016e24188570afa1aa446f85371906000c3a583df1202016c1614277808209da1f1c0a32755043e33086570c0a262a078c2f101e2043a027c0eb01f601e4939804f065b0f8c19641839f32060a31dc4a10c751db63b68a848737120c03b4015802a0e6a3bdc01527791d7e00a93ee8e93005443c4727802a1ea2388c0150f011be600a87108deb005443b460b8d921be22f8c50d04b90b9e17384b90c15038e8ba861522e5037e43880030ec9))))) (q (q (q (ReplayFast.packedGroup 6 0x4df4062431da5160c3e109819f02a6072217ec117061d0afe98a884f262d071e27c932a82f347d45e2416d810605e40b686b8837f016c1804153810204e40e381bf0176133c22a815300020d4a154c32d2c5603ea14acc8325862f841d5864c849318e43764241a74a4cba112c55b137218a210ac5790ee9079e2ff840883b708940f341d181e649220e7c03f052906ee07986c0836f000438c40ab83d602aa0d1c0012999066e112824080cf019c1fb415d866e09220a7c19f0335051613488f8827715f435840ab83be02aa09bca7306d21f32095c2db063904a6202854081531bb417f4015803a4fb420281db002a1524054871f0a02136496a88ee815310148e995f703d6073a00ac40503460aa451983d70841003e007800709c600542028025a72e0aa42f483fd03b6068c38f845f0816005c0128a3307aa108200ac003000e14ac4ef84eb017625fa007c6c709c6001c337922f0a560054041952d0bd254bc0dc87e50a5e003c349876501760ce44bf9253071220143d18083097a538c3298e4904d6106ca7881b6802b1b1c00e93ed272e0aa409d93070f11003ea9685e909fe55aa003c1d1000e020c00a86c7042a0384681800f06564d1c65380a919ad003e00380030a56138c0e88015001e2e540708d031a4e085408382291002211c653952d0cde100c1ed8129022e0bf4229845f2b9e3482094c1d10a56041c003801509c6003c10a8003172a03846818ca72a5a0a8420884030cde349c11488010f3200740ae8d2108be0fac019812b0921038600095c481b305ec84a40a9aa5a262a00ac00f0e8e2e52007c52b020e001c007840309c607440cf871f08ce007462f86cd01b2054ca43845329121c5c0418cd71a4205144258807002a34ac1d68d03000250ca00ac47b0ce6494c681400f89c614ac08381d1000e037400a852d144a003a00ad1ed0e3e4c6a007c0031a4e08440cf800f07b6041c3668411081e10cc07080d925023484233814f0d6e335c054933f0cfa322c424801481c30374316400783a214ac08384e31386001c36385ff272a48bc207801d0cba0adc15f40078a56041c4e185ff003a0744296852f09c634ac2758b95033e001c690812901c20f6c09b821306c104de1938d03075e20043cc8847267e335c09b8341194d04de1938b3125e24c82070c107003a270c2ff843d01c2039452a89468253041c00e89c3000e17fc0198129026e03b40dd4137820e00744e18007006604a42ff81370377251c21e41378a9200740038033033e4a041f68077026e068c0dd8426826f067c92c804114f628ca094c5ff025204dc4698a2f07c203b41f6841114a903b666a928100ed001e0cf85ff0612117ca4484db0e3a1c4c20880ed14aa0fa427886cb000e24121b0c1c91d4a1c3a0e8c4c31a46139c5ca92f5194d06e636384fb0e9d059e43388650f321b0c0b381d103710cc6b0c8bd88637097c7c242fd80661242162d25105fd0afe3df88a28387041c20189c28367028caa241358c360cc2080cd4f1e463442077d3252b6a187a06ac6850f61013e4e18e9b2c4100060008bc104360ecc15d80d501de087c21d81c30006013c2e180dd026a020c415801d03660d5c3828100838704842a082bf083a18da080c43b01ba0074ad581010df654dc25480830386102c12141b381aa03bc21d821f0006013c2e180dd026a020c415801d05760ecc10d833f053e56ac08086fb0952070c28482432a6e102a080c43b01ba02ec05c84590a16107408082a10062539c16a40ef809e020c41580d501ba007415d800101de06cc14f8357097a317c08080b3025503be000804f0106000c4e885c31056035406e801d0576086c61a833f053e12f462f8101017602cc05c803102a20dd420082ff090611fc3378a6313ed013e1a68c350003000415d80d501ba16a2000c0f30006534415d80d501ba03bc14f851b0576035406e80ef053e000415082c52926013a162c0bb0066013a000c2a70576035406e80ef053e0ecc0278001083e3a8497d92bb0eed013e702804e853f3b042d0843c81df03cc07741b3867e007410d8047058a0dba09ac2bb0b520352077c3470006170c19f82bb01aa03bc10f8bd90a363b0414f8541083a27a2077c0d5057603bc1a380030b86086c1a2833f0366146c25e81571bf20404227813501722ffa0d9cec10365009e15e83b1068a0d1c19f8759000612f432e93bf08de0fa401387ac853f0ecc1d88317089e126c232829f24360b1a0d9c345062e0d1c19f83b30456207c25e8d89277e11840d980d501de160c4bc41b3995e2a744d78443243632a204ac85701e617dc079936901e6023c04a82fd01e60f0423e84830dfa06cc9f6823f265e1e745f0828285fb03cc04a928b011e20749f64095812a0f5401942e5860226ba04ac04507b2025434d87170bfe0b9425b930f011d0b962c68045197e017417280f310f50ba64718cbe85cb215c3b942d1890a002a02dc05b031509be2cd94c084bf1df4136832711360b44172826f04bd0b9603c82ad085e545c430811b0b750b46136877d064e226c137800304be01e41568ea7058603e496a426f9b3e52447ee83050836107c31e8fd30a823f6c7eb86df19821094b0a8fd084974edc6a84223841a07f45c7421581062cc2081c9e70c5d01962ce806504ba0c6c2f381031d4e) (ReplayFast.packedGroup 6 0x95625b808f8006023a0e0c341005904c602080a3003a0abc41586f1125607049bc412d803a25d498d92d48257000c32b4125813e1c82076c41f006503961df88350665031e91980c70f7215143eb405b8dae0e94634838f01ca2adc04189a9167212d42da81fb00b635d2072c1ad01d60caa02dc6a700b61cd468783531aa1016e68883531aa500e600d95568053193419384b10106006c2e1801717e2016c7cc8d0525024ee2011c64d01060b3400dc64d003a0c9c00b801b052a0b0c25b85490afe000c3d393b9095a03b200dc003002e19345f0812d0d420074193823f265e0b0c52582510f4e47d4681840729d2159200bcbe1064e0a443268083003a04b414f8039275e17fc694801b002e008c18480e52bda28bc1f09281080e0eac1ea80768037020c9d785ff0256006c014808b024a0aac16e82550e02208c16b412b81064ebc2ff81e7026212b4095843d00821c02095d28107ea168c997403985221934041829f17c204b41938337180e1fac5ff84ad00720f0c9408077265e20c411f403980722fbc9dc8e9b17a210146029309178100e60a5848929fe04ac11f928100710a7e125833710f50a4625b864c85171e742ee887084f712a46a0427991362f6213ac01d075901869dc8060818f0a5c37080c684d709847d34257800e334a11ec13512a508ce28e819d050107de32a8c6683eb1aac119835e83bb028c0ee41e5883600ca0eeca17058619c41d980ae83b70c441d883b3129d05de3ac8a150c3d047e1d48801117a0bea065c6b3019617d415e928b023e009c17240cb8eaa1acc1da81e1023e009c06583fb10761a142ce92670046076c180817683b71acc50e40cb8efe1acc41585f501964a8403b82c6836b073c11c418bab82284209dcfe51cd23e5208fc11f069a17d4040411f8d661dfc2ab811f251604ec065818b057a26ba0c5c2c7264a0a8a09dc6b30be9032e35980ca82070ac40f240cb8afe1dfc2fa80270b1a1214065830100a60cc40fa80271f9a3ef42ab8fc70dc606d437e8b808183030432c403b807615a2063c5750f8502760ee800a80b734342228aa880af031c803402780b615f4354848300ae14dc04e80271906170c23f810311ea0bac14584208207165c2cc83d128b50306081833b1591009e013846f090e120c23f805b013a1aa42be82eb0a6e170c02b92c311ea03049be84b726ae078444f40c18842029406080bd048e0f5c23140c19906165c09d82d5018104ee944876706e5030609d87771461009e23f809d09061084052805b013a1aa42be8c830b86202402b802701820b0a09dc00b26fe031c0c58473134a39a41e6857320e6420409d9062831701e407d832d0a060aa41e6857320e604ee84f909b1016173431881da813b0274001818a813b031429b86a9190611fc09d81f724ca11bc4af809d13c21f3c083409d8afa14dc2ac82eb0d52320c23f84871d9611bc04e866f047a12f498e85c2847b166429386050b8504ee23f813a83ef14dc2ac855508fe0bac2be89790277121c4a34133a59a07da013c3b100d2007428585170a221f4c46886c9004e0d5a060c01d039a320c3a5857d026604ec17580c1056e10849dc87f681530cfc05441598a660562112c3752642014439d83952c2253bc2f186770ad651042c58647110622143b087af076e22fc2f986f884430afc26384c1263105661d88220829f1fa466d41358b621b2428e40cb864e121418084b906620c9c1d180cb106e30d45ec85c50aae0c6c2bf8b7b10120e3c1c1811b196a1b2464e41338c3a04d2082c6b3009e01e206bcc01151a111460440cd85661bac2f8406baaa62702034c181003301ac0348019057a1d641a2821901064c8c0ba84830b5618340ad8e050c3e17ec16085c9065a146c03c80fb02c21b12035c34b17b20d441a58cb300d2006432282bd068a0c9c0418a9d192e321c33c80cd047a01ac34c88b91176230c3e887e111021f2446b82a5061609d43838279052209ec14982cf193a1ba49628cb480d70d2c1a88cb30e7e12dc6574069869630d2030c25700c20a7a00cc34b00320af43ac834506a20864041932302ea113c33280bf048e020c22780bf0cca0074082892b0d1a008c24a8c3517b200744958c2709de01ac28d84ad106234ec4f6401981064c8c00c404f9da2545c641861e80330d141a5835104320c9c0418133095a12dc00c817517b21d6400d8017057a095c06b804f073e02f402486e5038e187c2d58d3b27f626e42af8469087a0d9420e849103d61adc3228159095e32cc34e88b90fda30d45bd8c9d190e09ac3cd404f8c3617fc28d8870803312dc09984ad068a1d641a880190106031423f8845128e053c1f081068033020c06288cd096e012410c8133095a0af41a28017003600643ac834b06a205d406b80691dd6013c4f685150a5218fc74d8417044a1caa027c5550ab60fd492d804e81af125406b85c887af04bc00e8845128e0664035424b84962ae21e3d5ab052e56ea1e0c0f307c50efe568868915990ef607984c5011d0eee397882a875b1d4447f4289981212d407c86b30ea20a221cec15317f50dde27283c686eb08144b2842c837706ec9d542338bae08ca1b7c3870dfe1472132cd51067234320a0c339028200ac17d826527861464a35436982a648f21b0ca1f12450d4e49380030657)) (q (ReplayFast.packedGroup 6 0x1384009408580de35fc658407f802a352c59c8207001e351427286bd00de084c02d8ab7196204e491e8cfb06ee0e1443180850fda1914162406f859a343400a8d4b001e01bcaf28c69127a334a037c0151a96003c6a280bb020e090c05b80b118d201bc0cc819d050a33ec38d9309192101be00a801d017602c4007810704861a4463b805b802a016c6a9806f01062ce40678d0d00fe144c0dd838b18d1033e0378015001e351400080cf031a064c0cb8b9d19f6144ca1981070d021c5c15040cf802a016c63480cf0a26349a067cd53173a0e3c093406f802a270c0078d450a262e740c980151a96016c6a988f318d1016e2888515173a138c00a8d4b08fe270c02d80e11a19016e04183a519a63c8c1bf832717d232c467d86f32a7500560a08d530a0e05046a9874d25f62adc25a8d5100b62e7400a8d0d028212dc01c859f100222f442387990ffa2ce40ff800f1a8a064caa68395095234f40a185e306ea4c8416996110e2201bc067815e82830054686805b00fe12dc59c405b80b62adc05d8d2680b712d46a880151a1a12dc59c80390f9e354c51b8a3b02f208142168801117a211c3cc8807264201d41124015924e003c6a28b9d00b6074c6a9400f801e00546a9874d06ce32c200ac141001e12a469e84f3002a12d40dc831d1a1906e659c8d510e6a050c19c82fd073100560a08b39002a01fc6864141896e003a00ac141001f003c00a8d4a801f2adc0dc8d0d0402354c9bd800e837306e46a98235028208d40dc8237031a06a416a8126846f06e411a823909f2354c11e8d33173a0aec64880b318d21c94476823719f508f620284df0bd108e66a98b9d1a9613ac39c8083167207ec15d810701ba16d42d4933526a633ea11bc6d306f108d60dc80010106007405d819f09fa087c49085b51a96041c00386cd016e02c48ba86e70745080655b8083167201fc108819f09fa505c65841bb84ae352a007cd4b09f61b1c0dc8d0d10da005c429800f196106e60dc8cb0802b03aca3f84f9002905065ce805b1a8a13cc10f407f840a1cec36b83a5071a4744402886b173a06ec5ce8f17074a1b5c2a682050e760e348e887fd0fda200445e87e3108e1e644038a37147612a42798d3d096a3544132807f044a4f4c03a845302824a243ef931f19f506ee1008d4a82f312a469e40559d824efc02a4103820623020b7c00301be25fc0b7838f0712277cae287e482df03cc001889b2b4504c6041848d000626240b7870b065e18ca095d16522f243c461e8fca824f352c5ce81191aa5036e00180d1896a170a05fcc470882310a04dc4ed25fd019e76080db04b603d402380d100ce113a04ac127064101c60418b3100062ffc6938d290e82340a028c23d0a39012e003852b038e003c3724037890a002c019841b213a107c85090a5012a3e1424190a70ae2012c009857f08da427c01b85c101fe16142099062809700cc20f90a1090a002c24190a7214a1b7c2b8841b213a172c30a85e108da223413b909e806f009c85386930d6601c48444013a332012c01b8013012a46048518255017d012e02580372146004c04a91810af609540dd856d23320b1c31081ad04260bd4157800b046e466c0788949227d012e01b80130082025412a919905ea028ca53809102ee016409882c2806f428c00980951cd24602009d199006e56ac028801304aa012402582f5058e0b3404494a7036647d43ad8658809701440f280372b56004c6048255009611140bc82c680970954544403780a2428c2ba80131fb200dc12a809b181247ac89282f50b9a08d43d987cb102e012c91d84452822462c20d8bfe8137428c09580510aea004c7ec803704aa47ac89282390f661f2c40b824104aa504404d424183ca462c463842505363b048c24051a14615d47ec918111960a5440a812b0ccd012e028804b0b4e4612009d0a31fb200dc30691990aea004c8c088cb052a203c09595ab2426091461485c710c24492009d19904aa004c2e5809a802709548cc827f0026183414f812b048202248fa8a4b0fd50a7e8518fd9006e295a13fd1990c1a428c7ec80370ad24492120c2550c9e06ca009d19904aa004c09582f5142e028c044861f02ee1d5c16191f50fd5004e12a8013013702248c54013a14646642ba860d1fb2172c90f8a67111a226cad5824124de44948c2809b002508de005827f241e20543de8577007a428c734812b046d09fe13f885722b509fe1938095230209548518e69233202fe05f82f484ab09fc04a829f025656ac12a803304fd095613f841b2316150412a8c60853f09fc16890a304fe11f4241919523360614236919084ff09fc8c0806d21460a540958e68852b4b6c851427f81e63f6212ac423084a58548c2413d810604f2120c311145508b62868b408257226cad5919905ea0486156812103b902fe02c92db23d61dca02cc00300b217fc02095ec80b3000c02c825510e1023e6638cc108862a7a045c28d0631016646c8059011e245c09580590266095404589bd10ea1b92045c1330256016418f802280b3000c045891b0266023c00e804104fe23646c780bf0d76207402c8527037e090425c89bc8267000c020808f003a246c48e8d8f0d7602fc40e827d00b2149c346822d0e4204cc14a8483012a52bc1194295a6f209f2116c003011608b2148c4f50819) (q (ReplayFast.packedGroup 6 0x9f2032c06500cf008c01d8bff0176138c01386fd0eed019627180f30c6a00ec001853f0076000c2e180230ef20ad4033811b00ca252c24d93b9038602b4210406792960aec15a80288077008c0338c070046019c0018c09010a2d7404380830e86568c01d808f278a301425594e309f20ff2047c067178202145ae838f2b965714606403b80ce000c60489770046568c0428087016602e404180eb097a00ec33d82a10bd24a0420e814d01aa038c2fa8b10810f019c5ff4085854e019e0798f9900ce008c04280dd010d02160338211016e02c42538084810f02ec08340858422008c00180bb020e070c38b83b51995019e0118003010a025c0338c69010e4754030850f065e02fa043c08700ce025c115808501e6020c04782bb05ce158449d838706c61e5c4db408f8ef2021e033808501e6020c3e3868b140a57142ae82d51275019e07980851276025c11580850046000c03385f5010e1a14047851d026a1ad408785b2811f15844d9836303d20784116836e810f020c24691d500c201c6038813080cf025c11580850046019c008821b05760ed47608717080605ba033c0832b8a058c03388d501ca1e5c1c1809505b605c2008c0230106000c3e382e30ffe555c0728011010e1c9a042c09301e6036404780851cd22972042c093010a023c3bc8023292647d406f408f811e03641389179052e004a042c085012f03cc7cc40938006003a047c0f31f9218547e5408581e6008c04184bd010a475476084a10576226c67784512a7617b2042c0f3010a297404784030e2e16b4665408f8106008c25e84930006003c07980df2a5e55ac2d78fc922d2424c9e686e510160a1c3b0911907ce0a4c2c8858f09a902160418023097a000c007846d010a3624515806101be54bcab585af2232424c1498818810b524c46440298106000c01484032a5d01c619a832901062824385406781064d1a014c00301d619ec20183350fc9008e07984b5010a000c07585c30052019c9a780bb095226a49408023012d019e459864500e100a625a821d010600a4033928b02c64bdc00185b52be64572033d28b00520c0425a80030b8602140418067090206bc32685b5011d00a625a80030b8603cc04280eb269e02ec049830100ce26a41618029012f1144315409381764d3c25a89a90006170c079851d04f1023e07980eb22f23f2c84a813f22d5022633a837a810b0224042928b17fe020c05c80b3096a4c3c46a87150f610226042800301b63024044848308da121423e80530126038c30a817b22f606148b7408981e6036c042800326f603ac0c18a4d01e603ac095408581e6000c0688f98807f3e64013803f1f9a09ac7ca403fab86062a01dc6030c0e0762017d1df07f612f200fcf851b5a00bc2d5803b1f9e00fc7ed8085004e3f740448fd7003e1b7c408887f15c214ec2a286230c4a23ac30b86110ef50226271802f00763f3c7ed80851f7a009c7ee857b007e36b4044841d1fa6172c734810d01c20f3c7cd880b102a204c3ed881710721e54047800b014e277408e81fb012e050ca0180ce814f03f40674097814e063c04b84cc814f172cb1183ff032610a4266408f8af60ee40538fb908ea4b6c0cd8fd4811300ec7e78e69005e00ec7e7803f1fb6009c7ee857b0112177c1e7881110fe56b4067408980763f3c7ed80851f7a00bc047810d142e00fc0448fd301ee03d4150927703ea3f4207bc0c5058e1424324408f9fb600bc01d8fcf007e02147de80891fa61834001861b011e03dc08680c51da247d4284810681ef183401f92de811f3f6c08485d71f5601e42ca4089804e3f747ed80890b8e17442ec860d00f20912044d25b0ede12fc7ea8627079e202c27e883908ba2f5442c80f71f72002c177813d0855021612f803b25b63f3a01dc02f00923f6c01d810d0146009c7ee8305010a529c0d98089083e18f47eb84850dbe251c03e8a9f011e330498e8445001d02160198003005e3f6c01383050c7a198201dc02f004e3f740198575083e106c7eb8fd30dbe049c456402f807600bc09b823f010a04e40098fdb0c2a15bc02494a7036602241ce841f035a3f4c0058fd70b960504ad582ad03b905060fc8fdd08ee54247ea4137810a04e4009803b005e3f6c30a8c690092529c044839d01c2107c7e9800b2b563f5c2e581f9121102160098fdb0c2a226c604803b005e08fc7de81391fb601240518a170366022423e8177107a4e1c7eb82c303de021415691f50f3e1ec409b413980263f6c30a800318d2000c0098fdb0c2a04e407095ab181104e6001889b181100be7ed8fcf007e004c01783cf1f3620543de813901c2226cac941399f9e00fc009802f1f36185401d8709048900ee0098fab00763f3c01f8fdb00f218542ca403b9fb63eac00986150272121c01d800a8273004c7d5810d0c2a3f742b785cd0bca049e44b87bd116e0b42070c1210219033e2358fd4810b004c005825f05924b6c7ee84831f9d01fe00e81cc80b7016c001925680b74aec02d86fc80df0d5c034835480b7009c4514015829601643c7400f80b6003c3e98cb0801f31a40378b9d1aa60e3c00a8d4b0e72003c9e28d4480df349c0378d5325ea32c2037c0151a96007405d8ab7041631a4037805b001e351435e84e500fe04bc0a38a5b19f60e140428cb12c260d2c6a89159037e) (ReplayFast.packedGroup 6 0x36600e88d281ab000443d40d180021f72067c01d028d031600e865c8187000448640bf80021faa05dc00125e102e600092d4816f000441640b38002246a058c0010bf102b60008958814f0074147409b800247aa04bc001294d025600081fc812700046e94091803a13c2047c01d0fa902160008d84810700049f6407d80020242038c01d0dcd019e00080c280cb0004062405180020b32025c001058d00ee00080e88063000454e4029803a00c2012c0011511008e0008aa6802300742b2400d80022aea003c001152d000e54380018126001c0128505001a0004003802501763c4400180111aaa0c9c5d08d110452200445e8745181a16bcb08827a800700a400384b5004a00341938023007655f440287fb000631ac6a380bb0bbe0e2c1108b9e800700341938023004a00ecabe8801117a1ff41ca8029000e12a439b800318ca318c35e86770996584201dc08301765602001c38b0bbe003419389fd001a0c9c1c59389100e177c1ca8029000e12d439b861300061af40ea86950df1000e00183a0804700a400380250a0a12d400680010006315c68480bb0bbe2e342e184e9004500a60038025095212d40068001064e000ca3080290076343c6838d050cee17bc0c488a08077009400380bb001a000400884510052518425484b50e6e0c9c04180eb2b024e2440088030f32211c44c803b167634d46358d3f02864c842f782992af2182409f849c80770034012800701760004008845100525184254803b1a5a17bc4548c02807700341938025000e02ec000801108a24e2440088bd0ffa020cac0801d01724c3c3898291096a1cdc33b869f02ba184c3af823117de06a424d4029804a02ec00384a9096a00440068001064e020c30a85df18ae1bdc6318c6b2b02560a012c007001a0c9c04180250e8a00a430a8b31096a075c6948801117a12a4b088d208053001c01284b5001a34a419380831662075c40088bd040a00a421a95cc805312d40018786804b00340008d02804706248dd4011a6f6001e0068001064e020c0018007020e54bc3f282050e8a55f4402886b0022110401189df01762e5c0128d2d10b60f7469788e72ad5009608380030046277c05d8b97001a00043f2832709564f24791819509c6117c72494930095008e001800d00021f940838327017653cc5cb4011800e037c0038011020e14443e98cae8023001c69885ef001a0c9c00180010fca020ca9782052afa200c44c874503ee1864001800d00021f944ef838b010654bc10280f30532007c1388c06800f00740068001064e008c00880bb000d00460118743001a00040148d03171a004427380251a11004600680011a06315c0418b23171a2b5c193853110ce218c4328167108e2134361811719424bfc675803b0806556c008952d07f2342498b81008077003400080b30172020c59183db0076341c0a883eb0ed2069424f82e0807753bc99f8d0f06863322014c023001a00041938029000f001c4fa4029801a008c19380291e46009620284e3004900a6006832700463c8c1e28023001a0c9c79184e3000200a425587d302fd00a604182530979008e0068001064e020c6928b371a1602ec059820503ae319c5cd8553100a1ff43d187ed0046350c78b81931a9e06f414e8cae8047108c075844b10662174633800d0002349405d8b9b1a16020c59b820501ba12fc202931300fa323c01184e3261633e49eb809a80474d4c95c401181ba55d2006c05101e600ec0018011004603ac006853f0bd6577433d847d14450036028803b0006170c0118083001a54bc428833501961f92006c02300a2000c01d85c3001a17d4665894b00510036028803b0006170c352836b001a2ffc47280cb01062c42006c05101e6004400684811445003602880f3001a0194133826d1ffd01965078f68801b03cc01f803b004e0b2c02880030b861a4c008800d114e483c408887f1b0201941308f8f08d63e32032cfa108d63e7a006c0eb02ca00348d440518076000c2e180230bea01440328067010a277a033c06700a200ec00185c30bea01c2042cccb080501c6228889d071602ec681406780a200ec00185c30bea0044011807080cb014401d80030b8617d4008802300ce0194038d15d001e153c2ef810080cf014401d80030b8617d4008802700460a0c08040658076000c13785c30bea008c03380bb00ca041a033ca650a39019606e868c80a300ec00185c30bea1abc35280270dae1bf4a8a89530d8e1b2402885eb0b3611ac0328cef035a084461383e5086218dc150406582fa4542028c03b004e000c2e189530d9254542fa80110046020c0e18403184e25fc06f87e5011e2b5c1d38cd3100a33e43d192fe8023019401d802709c61bf40088023010a019c0018051012a5312028c0110046041c032803b004e138c37e8011004602140338097017202cc05386a50bea014410a8070814f1b3c01d40978046000c6048c1114f211045384067800602ec0858c0e80230214008810b00cd0046008803b0006025606585c2802300ec013806509c61bf4042801100a20e1c16186a50d5e0be476c8102810b00ec00185c3010a01942fa803b09c6009c37e8450811f17d4677408580ca17d401d86af0d4a138c01380bb010a1bf44da4087a8b6174c4e24085816202ec3058283197a31c417c82db0d46)))) (q (q (ReplayFast.packedGroup 6 0xd6c25e802d00aa3bd2008c01500124ed4005805b00ca00444e387510eb20d641ad951b0702004e05d801e80234ed43ab96370b4a1264a9b8103270d00264178013276a0024005801500221d6415e81db0a4a486c30f80ef0f82240ca81802d0042558a008c0150026002400582c300360644128835b097a0204a74893f08fe4efc32f84212c2a101c0084013802a4ed411f800b002602fc2ff921b107a1d641ac835b097a53a40ab81cb05be0044203809123ea0772009c0150016016c00985ff24363a9441e875906b20d6c25e83091b9e26ecad582dd070e02f4014401380b6037c00980a30a35004e06f95ab0a3605dc09b40098016005402d8049005e002401280370066107c20d80b5003600d401482c3049e004a01bd37700650096019823f002a0af40ee87590c3e486c9da802f0426054c024800b00b6107c05a9377128e3b2c01b80250582129c40f4025804a146c05f4025804a3bd40984037857a1d64306834705121f0477a851b026100260a981990012084c042841f03910026126819902a60d641ad82dd001211dc17f403581b20f82017c04900ca01f49da841f2926005400580e3017202b409680d1013e079c01789eb01ca1d443ab80b0805f02e49da801500b61d641d8821f0c3e113c2fe8379029e00bc49a851b14c500be0218ea10049006e1268358802702fc77a811a80170054005801b02720192005c4b7002a01a402d801900160c9c4c6400b80b6005400c93b5005e002c024841f292604b41e2872c8017005400c80b9025e016c0ad801b069e00bc1a08e052696007c00995ab001609c4090806104ba41cc01b81110236161411385cd072e4b8c853846f213d00be02d801500d20064228401d84e2004a00dc01500320054034805b0a3a0054034801d0302006c0058bd90026007cad582710fce42948538037007a420200ec01500d2016c3a88349097620f490d82c100321474085401b803a016c00d89e1002a061c23f84b7095a025400a806900b614745ec8caf058602e4ad583f50e46033421e818d0236046409e401d802a01a438b89ea80371ab400ac015003600bc01380810d4a00d401c8301014e16e43a8801d057a013201cc02f0036009c03b8063015d00d630d802f84ea005200dc4b5002b006c98e801b007e005401a82c3007201240f2803323ea02d40448071005e0ab40294039806a0b0c03b82ad003600fc00a860d0072014e002827d012500fe00d8053007e1e3c067803300ee01840834053a63a006a01fc053006a235400282c30126020413e803f0601014e01a88d5024e001201fc2ad073500d607c801b807e0b0c00d8081012e01dc15680351496009c1808a3e806b00fc161809700ee0ab4040801b00ca016c076841d006a0f1409480b6806b014c00280350c1a458410b91750b2a445a076d1f5016f09f406f4097807e0b0c30080d10172019402d804903ca025c08481e701fe292c9da80bf025a0f140b9403f8036019406880b900b61d6415e835301de01dc024810d012e079c08d80bf01be00fca6a86df042d006e03280d10172006c3ac82bd06a603bc03b804903ce120c05f8f99015f0c143724089816e1ffc2218088812f107c032407ba6ee02e2022c0af008a001403d82d9012e0ef407e4097a2ca01ec88885cd05b2422c013878b22ce18342f288970f7a22dc310805280f7009c3108041012e0f04091805900f601443ad83010e6102be022800522c602bc09991650c2a003a057c005008a02ba06dcc6918c2111400340af91b206845e04045800a079441584b700b201141748082800b045c7e680af1f7e3f2c0768fc301b63f1c00f8f830b9e0a5c029800508f23f1208bcfcb01da3f0c06d8fc7003e045c02985cf1f05045e057848f1f7d03b605781e51f7d036e05780ed1f7d02be7e583c91f0602bc14b801e815f3e0c7348fbe8123180c2ed406ba6ae170a026c5b70b721d4430d804d015e0a04048806a80ff094c08b807f01b5045e3319515009901fe3318168809b01fc451403d807a013200bc3a5002d034e0c38116807b00f40694061a3aa0182097c12f02d90566097816a82ab19a4418401d8b3a00720a8c63b015d009651080248207040c1f7414f80b60df207bc12f01ed04e61a5811f80a2006604a85130031042ead580be803305d425b8107012a04bc00c80730d19025602d84b7025e006404a820f06d20d3c1a08327070204bc16183250222037c07a811b023a04e422b86790d7e0c3416782ff0c8a047a04ac12f003202541198844812b04bc422819f003201aa001c095041a000c085414d82b620aa0a5c8c1010500de01b9098828f18347fa8f8f0ad23eca0a1cb3d00eb303403a800c80070824001408b8292164a02bc161039e015a000c001011505060009256827f00041ce413d80021db209cc0010f2104de000828a826b0004b01412d800204b2098c001104d04ae000824a81830004060412780020cc208ec001029d046e000879c822f00040ac40d78002035a088c001275d043e000891e821b00040d9410b8002088a084c00108e1040e0008154803b007412c4101803a0bca07ec0010eb903de00e81f281eb00043d340c9803a0322079c0010ec503ae000856281d3000411d408180020202072c0010631038e000954481c3000408840dd800226ba06dc0011385) (ReplayFast.packedGroup 6 0x349a583850046111467a4035805a007c005803514361ab41ab803d896e009201ac01f005a006c1d8801d05660ecc15a8449006200cc090809900f2002c1278345062e0524227822f017600d405e808e806b002406881ab09a21082018c2f10a7900b600d80090362007c00d8081005218e446c80270066381400483a501f609f404e807902ca232c40a8771145206b406882ed06060e4c19e402985ee005a00fc01b003a020400482b50566004602183b30762000a005c00b014a004402e949b008235b400e820f019e023c159822e8023004432180788023007415982b500360024005841d043e0204321801104fa0ecc1d880030892012418b814904a208bc2ea84d7005a1b52001c003002d004600f827300360044005401f803e002c052801b003a107410f82b30c8600c40f6808100520094202840711824ee41838251129603144628a59126900c619380bd0426129c00b80f72772584c01e4029864e0204021401f864e020401380428017190c00d801d056a0acc00f83b3014a01940618957001600c431b401f803a0acc00d801f0c8609f443980650102002400b80790426027417b8165049219ac598401f814a019406181e5003e00842c1802900360ecc4ab801d0c5218dc15a8101006337041874029814a019c0238042803f005c0329613003500260408001803a00040ce8a5b0a2600248fa84fd0d0100260008a5b0a2600d2000c01f00ca00049898009009e00c48fa841d043e0f1401b910500523a8200fc065000247d4008c41d043e00aa000c03b002202e4b0a92a300123e641d883b30b4a007c28d8000803f01441b884a28023002401893b9007600040068005001e0044087838f088a2e5a008c01f004a12d4010801080a30abc00e40438602005a018c6c902824a1a00bc017001d00b628888d10cda032200bc031005a58046539461195a005c9be8ca0802f013400280171e2e2dea00bc0170ea6329a00bccb3096e1d141ca804d1616329c0218017000a5614a3088010ffa32b445e86bd00a6184c37a867700a1014e659961100a312a4655404f81960082026c507043e006a019c01b0066107c10f8025083647d400e400d800a177c0074005809a353c00284b7167900160028c0d0676355402684b51a9d001603a8005009e32d4007834d0d4e0034101800f069a0cfc6068d5519c216bc8fe404f80ea0034101804d1a9e013c007400580ea0534002404f9a221d143f9827a809b0034223800e8097185400740018002036a024c0010295003e000800e8087000409a403f800204aa01ec001018100ee00080d6807300046344037800203f201ac00101e500be00089d0805b000406e402b80020352014c001013500960008082804300042e1401d8002012a00dc00100a1006600083ba802b56ec3708013924628041b04011803a4292000c0010166526c000882b00320162004c1d12936028409240038c1e02a2000c0150012009c359800100c6367c182815508da01bc6c4800306b612dc372400380d2532a000c009002a1acc30e800100d20af40278003067e049c03c8c348007004400480150d6600041d88069000634ec040802700de02a4012851306d1004600480810c3a005401380010d660af402780690036320c69d805b00ca034405c92a301de004403782ff11ee4df405f811b01be0414196802d04c652a409e838f09ed004619f937d0dc9000600d8009002a1acc040802700b600040838011096e0d6c1ac82ff05b60e1c009401180360714000c003001200543598c830102009c0088019016a0d6c1ac893f29ee0002008c01b001200543598c830102009c008818701a60d6c1ac842105fe029420c8315120a0d92008c0030036002404080150d66009c008835b06b20bfc18982db05ba0c54227822f03560d9426884d70841004600480150d6616ac02d84b70dca04dc1a080108007006c00480150d66020402d81e3000601ac01084b7190634ec013835b06b20bfc16d831506ca1b5427a801329160e1a010c09f03e20af401d807b01c1000e0f580090036078c1af809f0c3a186c04080150d66009c02d810702360444001824700420af405c803a804312f41ad835905fe0b6c3478d890382125c21040038e6a16ac1938069023e000c07a83af100222f4372802b0682047200dc029002a00840c380090036187430d8081004e0f848e984ad011a1322014c015004201a403940218036108c00a8009004e0b2c3598c830102016c0108513083a15041f08e9b25ae20a4014809301f60f2c0a180eb10160e3c40b82a90e5100a602b801f00f20b2c306813b00523eb47c385691fc500a630683d31cd2203c7c992130a710086010801500121acc25e83090036071c30d8ea50c3a020402b8c83004e016c248956d093e00a421e93b9017a4b5c016810514c6051a016c5bf0125008625b801b28c200240408015004e008417f86870a0a1242010c6b326fa0d6a00dc009002a1acc641808100360084012c009002a0af430e80bb020a317a010c02706b60d6449f82c305fe28d416d945a80370054034811f00c9004600180f502222a8408e400b81160ae2004c00917fe002402d80150016004400d87570c3e08fc52581dd0042009428d8c5e804b03a452f4021a70e087c4fd80128037271c5ff81071a561d443ac93b906b2)) (q (ReplayFast.packedGroup 4 0x31c29d95ad10d1003e00a8e69001e002e005802b003600c4415801b009e23640068019028a012c0104019803223640068327006639a40d0402180da011408a8023004212ec01b4023a1de45a44cd8423007900560068bc080230054ad5400f86da2972006c01d00130024002803b002228d2004c01b001e00340268005004a28d48fa8009253100360068034801f003c01185af0d2600840028011146a0094026800d04d245e2008c011000a006c0d3801b002200b41a58016805b006c00882af0432056400480290492010a008c0a3055e00fc020813f0562008c349800500360ecc1d880090022021c14680f10e3a00b419f8dcf183e013425e402d80360ecc22480230d2600141ab815101ce00ec016866f001901060118693000a006c94584bd23be0204004945b0052010c124855b04260344176403f8c420abc01f8721105500fe0f481df10ae001401480ab06461c541da801a8047008c01f84b5009a00340028021028a302a01fc023009a003400d84b5181600d60168031836e005a011c03f00fe003400e801b004a00ac9dc8023005b001402795ba8047006c002882b0346017c25993fb0289007e945801a801712dc4154005805a002c00d8035067e286c00f80270066007415983b107660ad4224803101320024337800f000a) (q (ReplayFast.packedGroup 2 0x5400b834d06960cfc17f8027000600e4017800718d6024c57c8c410e7a080c8fe400180660004027801a8003007400480008007001400583c68003005c007801d05e20bbc00d83a507620ecc19f801500220acc15a80010005004600582cb036a1ee43fc887f00ae56acadd801100260e441ae81131cd2) (ReplayFast.packedGroup 1 0x6c001804f0001000e00f800d006d000600b885700360d341a5800d000200bc0498f908003000400180810051000e00d80010102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33880 : (runProg 6 (evenMask 217) (s33880,get4 s33880 0) p33880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h70 h82 h84 h86 h88 h94 h100 h104 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z7038 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4494,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5269 u36 36) u84 84) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2841 127),Z6156,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z167 u36 36),Z3792,(R (R Z7216 u82 82) u94 94),(R Z167 u36 36)⟩,⟨Z1038,Z4750,Z1038,Z1038⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5417 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3049 127),Z6292,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z429,Z4034,(R Z7368 u118 118),Z429⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4949 u86 86),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2383,(R Z5679 u38 38),Z2383,Z2383⟩,⟨(R u63 Z3233 63),Z6548,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4236 u84 84),(R Z7694 u94 94),(R u108 Z607 108)⟩,⟨Z1504,(R Z5114 u26 26),Z1504,Z1504⟩,⟨(R u113 Z2575 113),Z5870,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3366,(R Z6749 u82 82),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,Z7106,(R u65 Z24 65)⟩,⟨Z810,Z4550,Z810,Z810⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5308 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2912,(R (R Z6192 u82 82) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3828,(R (R Z7244 u82 82) u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1145,Z4827,Z1145,Z1145⟩,⟨(R u108 Z2223 108),(R (R (R Z5532 u26 26) u36 36) u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3097 u44 44),(R Z6343 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4076,(R Z7436 u94 94),(R (R Z485 u26 26) u42 42)⟩,⟨Z1390,Z5000,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5755 u36 36) u38 38) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z6588,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4280 u38 38) u86 86),(R Z7746 u118 118),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5156 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z5968,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,Z6775,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3704,(R Z7127 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z926,(R (R Z4586 u36 36) u100 100),Z926,Z926⟩,⟨(R u40 Z2038 40),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2956 113),(R Z6224 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u70 Z295 70),Z3863,(R Z7269 u82 82),(R u70 Z295 70)⟩,⟨(R u88 Z1228 88),(R Z4873 u38 38),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2300,(R Z5565 u26 26),Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6454,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4144,(R (R Z7586 u94 94) u118 118),(R u15 Z518 15)⟩,⟨Z1423,(R Z5026 u38 38),Z1423,Z1423⟩,⟨(R u49 Z2516 49),(R (R Z5778 u36 36) u100 100),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),Z6628,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4332 u36 36) u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6007,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3505,Z6820,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7176 u82 82),(R u65 Z126 65)⟩,⟨Z972,Z4696,Z972,Z972⟩,⟨(R u106 Z2112 106),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3002,Z6255,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z341 79),Z3976,Z7304,(R u79 Z341 79)⟩,⟨Z1267,(R Z4924 u84 84),Z1267,Z1267⟩,⟨Z2347,(R (R Z5616 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3195,(R Z6511 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z576,Z4186,Z7648,Z576⟩,⟨Z1455,(R Z5069 u84 84),Z1455,Z1455⟩,⟨(R u113 Z2537 113),(R Z5803 u38 38),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z6707,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z4436 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2774 u38 38),Z6107,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3572,Z6845,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7049 u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),Z4506,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1901,Z1901⟩,⟨(R u127 Z2850 127),Z6166,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z189 u100 100),Z3799,(R (R Z7227 u82 82) u94 94),(R Z189 u100 100)⟩,⟨(R Z1071 u86 86),(R (R Z4768 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2179 106),(R (R Z5454 u36 36) u100 100),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3057 127),Z6311,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,Z7396,(R u65 Z441 65)⟩,⟨Z1356,(R Z4968 u26 26),Z1356,Z1356⟩,⟨(R u106 Z2387 106),(R (R Z5712 u36 36) u100 100),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3239 63),Z6560,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4250 u84 84),(R Z7708 u94 94),(R u108 Z611 108)⟩,⟨Z1514,Z5136,Z1514,Z1514⟩,⟨(R u49 Z2596 49),(R Z5887 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R Z6755 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,Z7112,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4557 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1981 40),(R Z5316 u86 86),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u49 Z2921 49),(R Z6198 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R Z7248 u82 82),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R (R Z4849 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R (R Z5543 u26 26) u36 36) u100 100),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3111 108),Z6404,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4104,Z7450,(R u106 Z492 106)⟩,⟨Z1399,Z5008,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5759 u36 36) u38 38) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z6599,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4292 u86 86),(R Z7768 u118 118),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z5167,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z5982,Z2645,Z2645⟩,⟨Z3462,Z6781,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3722,Z7141,(R u70 (R u65 Z68 65) 70)⟩,⟨Z940,(R Z4606 u38 38),Z940,Z940⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5350 u86 86),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2976,(R Z6230 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3873,(R (R Z7281 u82 82) u118 118),(R (R u70 Z299 70) u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4899,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2319,(R (R Z5598 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6472,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4156 u38 38),Z7611,(R u79 Z543 79)⟩,⟨Z1430,Z5034,Z1430,Z1430⟩,⟨(R u113 Z2525 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z6667 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4370 u26 26),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1712,(R (R Z5204 u84 84) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2701 49),Z6018,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3515,Z6826,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R Z7184 u82 82),(R u65 Z130 65)⟩,⟨Z979,Z4710,Z979,Z979⟩,⟨Z2135,(R (R (R Z5379 u36 36) u86 86) u100 100),Z2135,Z2135⟩,⟨Z3006,Z6270,Z3006,Z3006⟩⟩,⟨⟨Z349,(R Z3986 u86 86),Z7331,Z349⟩,⟨Z1285,(R Z4929 u84 84),Z1285,Z1285⟩,⟨Z2358,Z5652,Z2358,Z2358⟩,⟨Z3199,(R Z6520 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R Z590 u44 44),(R Z4196 u84 84),Z7657,(R Z590 u44 44)⟩,⟨Z1471,(R Z5076 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R Z5813 u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6731 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4454,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z5244 u84 84),Z1808,Z1808⟩,⟨(R Z2778 u38 38),Z6120,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3579,(R Z6854 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R Z7057 u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z4518 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,(R (R Z5281 u38 38) u84 84),Z1912,Z1912⟩,⟨(R u40 Z2862 40),(R Z6172 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3813,(R Z7234 u82 82),(R (R Z193 u84 84) u100 100)⟩,⟨Z1081,(R Z4780 u84 84),Z1081,Z1081⟩,⟨(R u106 Z2187 106),(R (R Z5470 u36 36) u100 100),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3068,Z6318,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R Z4054 u84 84),Z7424,(R u65 Z450 65)⟩,⟨Z1369,(R (R Z4981 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u106 Z2391 106),(R (R Z5716 u36 36) u100 100),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3247 63),Z6566,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4264 u86 86),(R Z7720 u94 94),(R u15 Z621 15)⟩,⟨(R Z1522 u26 26),Z5146,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2608 49),Z5942,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3417,(R Z6761 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7117,(R u65 Z34 65)⟩,⟨Z876,(R (R Z4572 u36 36) u100 100),Z876,Z876⟩,⟨Z1990,(R (R Z5328 u26 26) u86 86),Z1990,Z1990⟩,⟨(R u49 Z2932 49),(R Z6204 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z275 70),Z3847,(R Z7256 u82 82),(R u70 Z275 70)⟩,⟨(R u88 Z1159 88),(R (R Z4860 u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2275 108),(R (R (R Z5548 u26 26) u36 36) u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3115,Z6416,Z3115,Z3115⟩⟩,⟨⟨Z499,(R Z4122 u84 84),(R Z7466 u118 118),Z499⟩,⟨Z1403,(R (R (R Z5012 u36 36) u38 38) u100 100),Z1403,Z1403⟩,⟨(R Z2477 u44 44),(R (R Z5764 u36 36) u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z6615,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z678,(R Z4302 u86 86),Z7804,Z678⟩,⟨(R u88 Z1649 88),Z5188,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2668 u36 36),(R Z5988 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3467,Z6785,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,Z7159,(R u1 Z92 1)⟩,⟨Z961,(R Z4620 u38 38),Z961,Z961⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5359 u86 86),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6236,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z315 15),Z3879,(R (R Z7290 u82 82) u118 118),(R u15 Z315 15)⟩,⟨(R Z1256 u26 26),Z4910,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2331,Z5605,Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z6490,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4170,(R Z7633 u94 94),(R u79 Z551 79)⟩,⟨Z1439,Z5051,Z1439,Z1439⟩,⟨(R u113 Z2529 113),(R (R Z5786 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z6672,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4398 u26 26),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5212 u36 36) u84 84) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6024 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R Z6830 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z147,Z3765,(R Z7190 u82 82),Z147⟩,⟨Z986,(R Z4734 u84 84),Z986,Z986⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5389 u38 38) u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3011 106),Z6282,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u88 Z385 88),Z3998,(R Z7341 u118 118),(R u88 Z385 88)⟩,⟨Z1318,(R Z4936 u84 84),Z1318,Z1318⟩,⟨(R Z2372 u38 38),Z5661,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3209,(R (R Z6527 u94 94) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z599,(R Z4206 u84 84),(R Z7676 u118 118),Z599⟩,⟨Z1493,(R Z5084 u86 86),Z1493,Z1493⟩,⟨(R u49 Z2546 49),Z5835,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z6738,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4474 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6127 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,(R Z6872 u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7071 u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z790 79),Z4534,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1923,(R Z5289 u84 84),Z1923,Z1923⟩,⟨(R Z2881 u24 24),(R Z6184 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z212 1),Z3820,(R (R Z7238 u82 82) u94 94),(R u1 Z212 1)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z4798 u86 86),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z2211 u44 44),(R Z5520 u26 26),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3093,Z6334,Z3093,Z3093⟩⟩,⟨⟨Z460,(R Z4066 u26 26),Z7431,Z460⟩,⟨Z1376,Z4988,Z1376,Z1376⟩,⟨Z2401,Z5730,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z6572,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4272 u86 86),(R (R Z7730 u94 94) u118 118),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5152 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z5962 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z6767,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7122 u94 94),(R u1 Z39 1)⟩,⟨(R Z889 u26 26),(R (R Z4578 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2025 u104 104),(R (R Z5336 u26 26) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6218 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3858,(R Z7262 u82 82),(R u70 Z286 70)⟩,⟨Z1181,(R (R Z4866 u36 36) u100 100),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5554 u26 26) u38 38),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3125 63),Z6446,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4134 u26 26),(R Z7486 u118 118),(R u106 Z504 106)⟩,⟨Z1413,(R (R Z5018 u36 36) u100 100),Z1413,Z1413⟩,⟨(R u49 Z2510 49),(R (R Z5774 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z6622 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4310 u86 86),(R Z7842 u118 118),(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5194 u26 26) u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,Z5996,Z2684,Z2684⟩,⟨Z3493,(R Z6807 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,(R Z7170 u118 118),(R u65 Z115 65)⟩,⟨(R Z965 u84 84),Z4646,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2105 u42 42),(R (R Z5364 u38 38) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2994 106),Z6248,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R Z7296 u94 94),(R u79 Z331 79)⟩,⟨Z1261,Z4919,Z1261,Z1261⟩,⟨Z2342,(R (R Z5609 u36 36) u100 100),Z2342,Z2342⟩,⟨Z3182,(R Z6495 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z562,Z4178,(R Z7639 u94 94),Z562⟩,⟨(R Z1445 u84 84),(R (R Z5057 u84 84) u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2533 113),(R Z5792 u38 38),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R Z6696 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4418 u26 26),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1761 u100 100),(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6102 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R Z6836 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3773,(R Z7194 u82 82),(R Z163 u36 36)⟩,⟨Z1023,Z4743,Z1023,Z1023⟩,⟨(R u106 Z2171 106),(R Z5408 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3025 63),(R Z6287 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4012 u36 36) u100 100),(R Z7350 u94 94),(R u1 Z411 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z4942 u36 36) u86 86) u100 100),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u106 Z2379 106),(R (R Z5668 u36 36) u100 100),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3226 u94 94),Z6539,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z603,(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z7685 u118 118),Z603⟩,⟨(R Z1497 u94 94),(R Z5104 u26 26),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2550 49),Z5864,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,Z6745,Z3355,Z3355⟩⟩,⟨⟨Z758,Z4482,Z758,Z758⟩,⟨Z1871,(R Z5265 u84 84),Z1871,Z1871⟩,⟨Z2829,Z6135,Z2829,Z2829⟩,⟨Z3602,(R Z6881 u118 118),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R Z7041 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4496,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6160,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z172,Z3793,(R Z7219 u82 82),Z172⟩,⟨Z1046,Z4757,Z1046,Z1046⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5418 u26 26),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3050 127),Z6300,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4036,(R Z7375 u118 118),(R u65 Z434 65)⟩,⟨Z1341,(R Z4950 u86 86),Z1341,Z1341⟩,⟨Z2384,(R (R (R Z5708 u36 36) u38 38) u100 100),Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6555,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z608,(R Z4238 u84 84),(R (R Z7695 u94 94) u118 118),Z608⟩,⟨Z1508,Z5127,Z1508,Z1508⟩,⟨(R (R Z2593 u82 82) u118 118),Z5871,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3392,(R Z6752 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7107 u94 94),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4552,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5309 u84 84),Z1977,Z1977⟩,⟨(R u49 Z2914 49),(R Z6194 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3829,(R (R Z7245 u82 82) u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1148,(R (R Z4828 u36 36) u100 100),Z1148,Z1148⟩,⟨(R u108 Z2224 108),(R (R Z5533 u26 26) u38 38),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3099,(R Z6344 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z486,(R (R Z4084 u36 36) u100 100),(R Z7440 u94 94),Z486⟩,⟨Z1392,(R (R Z5002 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5756 u36 36) u38 38) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),Z6592,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4282 u86 86),Z7756,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5160 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z5970,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z6776,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,Z7133,(R u65 Z63 65)⟩,⟨Z934,(R (R Z4588 u36 36) u100 100),Z934,Z934⟩,⟨(R u40 Z2039 40),(R Z5344 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2958 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3864,(R (R Z7270 u82 82) u118 118),(R (R u70 Z296 70) u86 86)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4877,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2301,(R Z5577 u26 26),Z2301,Z2301⟩,⟨(R u127 Z3151 127),Z6456,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4146,(R Z7587 u94 94),(R u15 Z519 15)⟩,⟨Z1424,(R Z5028 u38 38),Z1424,Z1424⟩,⟨(R u49 Z2517 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3272 63),Z6659,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4336 u38 38),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5199 u38 38) u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6008,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3508,Z6821,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R (R Z7177 u82 82) u94 94),(R u65 Z127 65)⟩,⟨Z973,Z4698,Z973,Z973⟩,⟨(R u106 Z2113 106),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3003 106),Z6256,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z343 79),Z3978,(R Z7305 u118 118),(R u79 Z343 79)⟩,⟨Z1268,(R Z4926 u84 84),Z1268,Z1268⟩,⟨Z2348,(R Z5623 u38 38),Z2348,Z2348⟩,⟨Z3196,(R Z6512 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z577,Z4188,Z7649,Z577⟩,⟨Z1456,(R Z5071 u84 84),Z1456,Z1456⟩,⟨(R u113 Z2538 113),(R Z5807 u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z6708,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4440,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),(R (R Z5238 u38 38) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2775,Z6108,Z2775,Z2775⟩,⟨Z3575,(R Z6846 u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R Z7051 u82 82) u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4508,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1905,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1905,Z1905⟩,⟨(R u127 Z2852 127),Z6167,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3800,(R Z7228 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1072 u86 86),(R Z4773 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2180 106),(R (R (R Z5464 u36 36) u38 38) u100 100),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3061 127),Z6312,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4046,(R Z7412 u94 94),(R u65 Z446 65)⟩,⟨Z1363,(R (R (R Z4969 u26 26) u36 36) u100 100),Z1363,Z1363⟩,⟨Z2388,(R (R Z5713 u36 36) u100 100),Z2388,Z2388⟩,⟨(R u63 Z3241 63),(R Z6562 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z612,(R Z4256 u86 86),(R Z7709 u94 94),Z612⟩,⟨Z1515,Z5137,Z1515,Z1515⟩,⟨(R u49 Z2597 49),Z5890,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3405,(R Z6756 u82 82),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,Z7114,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4558 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1983 40),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2926 49),(R Z6200 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R Z7249 u82 82),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4855,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R (R Z5545 u26 26) u36 36) u100 100),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3112,(R Z6408 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u106 Z495 106),Z4106,(R Z7451 u118 118),(R u106 Z495 106)⟩,⟨Z1400,Z5009,Z1400,Z1400⟩,⟨Z2454,(R (R (R Z5760 u36 36) u38 38) u100 100),Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z6600,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z669,(R Z4294 u86 86),(R Z7792 u118 118),Z669⟩,⟨Z1629,Z5171,Z1629,Z1629⟩,⟨Z2647,Z5984,Z2647,Z2647⟩,⟨Z3463,(R Z6782 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z7144,Z88⟩,⟨Z941,(R Z4608 u38 38),Z941,Z941⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5352 u86 86),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z2986 u42 42),(R Z6231 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z300,Z3874,(R Z7287 u82 82),Z300⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4901,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2326,(R Z5599 u38 38),Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6480,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4158,Z7629,(R u79 Z544 79)⟩,⟨Z1432,Z5035,Z1432,Z1432⟩,⟨(R u113 Z2526 113),(R (R Z5783 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z6668 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4374 u26 26),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5205 u84 84) u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6020,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z6827 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R Z7185 u82 82),Z139⟩,⟨Z980,Z4718,Z980,Z980⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z3007 106),Z6272,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z353,(R Z3988 u86 86),(R Z7332 u94 94),Z353⟩,⟨Z1286,(R Z4933 u84 84),Z1286,Z1286⟩,⟨Z2364,(R (R Z5653 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3200,(R Z6523 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z593,(R (R Z4198 u26 26) u84 84),(R Z7658 u118 118),Z593⟩,⟨Z1490,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z5828,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z6732,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4458,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z5245 u84 84),Z1809,Z1809⟩,⟨(R Z2779 u38 38),Z6123,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3587,Z6859,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,Z7058,(R u1 Z16 1)⟩,⟨(R u79 Z787 79),(R Z4520 u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1919,(R (R Z5282 u38 38) u84 84),Z1919,Z1919⟩,⟨(R u40 Z2865 40),(R Z6174 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z194,Z3814,(R Z7235 u82 82),Z194⟩,⟨Z1083,(R Z4781 u84 84),Z1083,Z1083⟩,⟨Z2189,(R Z5509 u26 26),Z2189,Z2189⟩,⟨Z3071,Z6319,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R Z4058 u86 86),Z7425,(R u65 Z452 65)⟩,⟨Z1370,(R Z4982 u38 38),Z1370,Z1370⟩,⟨(R u106 Z2392 106),(R Z5717 u38 38),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3248 127),Z6567,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4266 u86 86),(R (R Z7721 u94 94) u118 118),(R u15 Z622 15)⟩,⟨Z1553,Z5147,Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z5950,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R (R Z6762 u82 82) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R Z7118 u94 94),Z35⟩,⟨(R Z886 u26 26),(R (R Z4574 u36 36) u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2015,(R (R Z5329 u26 26) u86 86),Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z6210 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3848,(R Z7257 u82 82),(R u70 Z277 70)⟩,⟨(R u88 Z1161 88),(R (R Z4863 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2278 108),(R (R (R Z5549 u26 26) u36 36) u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3117 108),Z6420,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4126 u86 86),Z7475,(R u106 Z500 106)⟩,⟨Z1404,(R (R Z5013 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u108 Z2493 108),(R (R Z5765 u36 36) u100 100),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3264,Z6616,Z3264,Z3264⟩⟩,⟨⟨Z684,(R Z4304 u86 86),(R Z7813 u118 118),Z684⟩,⟨(R u88 Z1650 88),Z5191,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2670 u36 36),Z5990,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3488,Z6789,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,Z7162,(R u1 Z100 1)⟩,⟨Z962,Z4630,Z962,Z962⟩,⟨Z2083,(R Z5361 u86 86),Z2083,Z2083⟩,⟨(R (R Z2990 u26 26) u42 42),Z6242,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z3880,(R Z7291 u82 82),(R u15 Z318 15)⟩,⟨(R Z1257 u26 26),(R (R Z4911 u36 36) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2338,Z5606,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z6491,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R Z7634 u94 94),(R u79 Z555 79)⟩,⟨(R Z1441 u84 84),Z5052,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2530 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),Z6691,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4402 u26 26),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5222 u26 26) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2739 113),Z6026,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3538,(R Z6831 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z155,Z3767,(R (R Z7191 u82 82) u94 94),Z155⟩,⟨Z990,Z4738,Z990,Z990⟩,⟨(R u106 Z2168 106),(R Z5392 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3013,Z6283,Z3013,Z3013⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4002,Z7342,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1324,(R (R Z4938 u26 26) u86 86),Z1324,Z1324⟩,⟨(R u106 Z2375 106),Z5662,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3215,(R Z6532 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u108 Z600 108),(R Z4210 u84 84),Z7682,(R u108 Z600 108)⟩,⟨(R Z1494 u94 94),(R Z5086 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2547 49),Z5853,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,Z6739,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4476 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R (R Z5259 u38 38) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2820 63),Z6130,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3594,Z6878,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7078,(R u65 Z21 65)⟩,⟨(R u79 Z792 79),Z4538,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u70 Z1957 70),(R Z5290 u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u88 Z2892 88),(R Z6186 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R (R Z7239 u82 82) u94 94),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z4803 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z5521 u26 26),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),Z6336,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4070,(R Z7432 u118 118),(R (R Z482 u26 26) u42 42)⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5748,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z6579,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z7731 u94 94),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5153 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z5963 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R Z6768 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R Z7124 u94 94),(R u1 Z43 1)⟩,⟨Z917,(R (R Z4579 u36 36) u100 100),Z917,Z917⟩,⟨(R Z2027 u104 104),(R (R Z5339 u26 26) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6219 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 Z288 70),Z3859,(R (R Z7263 u82 82) u118 118),(R u70 Z288 70)⟩,⟨(R u88 Z1216 88),(R (R Z4867 u36 36) u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 Z2287 108),(R (R Z5555 u26 26) u38 38),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3126 63),Z6448,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4138,Z7577,(R u106 Z505 106)⟩,⟨Z1414,(R (R Z5019 u36 36) u100 100),Z1414,Z1414⟩,⟨(R u49 Z2511 49),(R (R Z5775 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z6623 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,Z4320,(R Z7849 u118 118),Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5195 u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),Z5999,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3495,Z6817,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,Z7171,(R u65 Z116 65)⟩,⟨(R Z966 u84 84),Z4676,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2107 u42 42),(R Z5369 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2995,(R Z6250 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z334 79),Z3885,Z7297,(R u79 Z334 79)⟩,⟨Z1262,Z4920,Z1262,Z1262⟩,⟨Z2343,(R (R Z5613 u36 36) u100 100),Z2343,Z2343⟩,⟨Z3188,(R Z6496 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z565,Z4180,(R Z7640 u94 94),Z565⟩,⟨(R Z1446 u84 84),(R Z5062 u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2534 113),(R Z5793 u38 38),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),Z6700,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4422,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,(R (R Z5229 u26 26) u84 84),Z1765,Z1765⟩,⟨(R Z2750 u118 118),(R Z6103 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3553,(R (R Z6837 u94 94) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3774,(R Z7198 u82 82),(R Z164 u36 36)⟩,⟨Z1025,Z4747,Z1025,Z1025⟩,⟨(R u106 Z2172 106),(R Z5411 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3030 63),(R Z6288 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4016 u38 38),(R (R Z7351 u94 94) u118 118),(R u1 Z414 1)⟩,⟨(R Z1337 u94 94),(R (R Z4943 u38 38) u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2380 106),(R (R Z5669 u36 36) u100 100),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6540,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4218 u38 38) u84 84),Z7686,(R u108 Z604 108)⟩,⟨Z1499,(R (R (R Z5105 u26 26) u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2551 49),Z5867,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z6746 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),Z4484,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R Z5266 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),Z6136,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,Z6882,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R (R Z7042 u82 82) u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4498,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1899,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1899,Z1899⟩,⟨(R u127 Z2847 127),(R Z6163 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z178,Z3794,(R (R Z7225 u82 82) u118 118),Z178⟩,⟨Z1048,(R (R Z4758 u36 36) u100 100),Z1048,Z1048⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5419 u26 26),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3051 127),(R Z6306 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4038,Z7392,(R u65 Z437 65)⟩,⟨Z1343,(R Z4951 u86 86),Z1343,Z1343⟩,⟨(R u106 Z2385 106),(R (R Z5709 u36 36) u100 100),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3235 63),Z6556,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4242 u84 84),(R Z7702 u94 94),(R u108 Z609 108)⟩,⟨Z1509,(R (R Z5128 u36 36) u100 100),Z1509,Z1509⟩,⟨Z2594,Z5875,Z2594,Z2594⟩,⟨Z3393,(R (R Z6753 u82 82) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,Z7108,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4554 u36 36) u38 38) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1978 40),(R Z5312 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2917 49),(R Z6195 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3830,(R (R (R Z7246 u82 82) u94 94) u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1150 u24 24),Z4836,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2230,(R Z5541 u26 26),Z2230,Z2230⟩,⟨(R u108 Z3105 108),Z6347,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z488,(R Z4086 u38 38),(R Z7441 u94 94),Z488⟩,⟨Z1393,(R Z5003 u38 38),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5757 u36 36) u38 38) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6595 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4284 u86 86),Z7763,(R u79 Z658 79)⟩,⟨Z1606,(R Z5161 u38 38),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z5972,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z6777 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7134,(R u65 Z65 65)⟩,⟨Z935,(R Z4590 u38 38),Z935,Z935⟩,⟨(R u40 Z2040 40),(R Z5346 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2965,(R (R Z6227 u82 82) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3866,(R Z7271 u82 82),(R (R u70 Z297 70) u86 86)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4879,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2302,(R Z5580 u26 26),Z2302,Z2302⟩,⟨(R u127 Z3152 127),Z6460,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4148,Z7596,(R u15 Z531 15)⟩,⟨Z1426,Z5032,Z1426,Z1426⟩,⟨(R u49 Z2518 49),(R (R Z5780 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z6663,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u70 Z712 70),Z4352,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5200 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6015,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3510,Z6823,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7178 u82 82),(R u65 Z128 65)⟩,⟨Z974,Z4704,Z974,Z974⟩,⟨(R u106 Z2115 106),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3004,Z6260,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z344 79),(R Z3982 u84 84),Z7320,(R u79 Z344 79)⟩,⟨Z1282,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1282,Z1282⟩,⟨Z2351,Z5630,Z2351,Z2351⟩,⟨Z3197,(R Z6517 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z579,(R (R Z4190 u84 84) u86 86),(R Z7650 u118 118),Z579⟩,⟨Z1465,(R Z5072 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z5810 u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z6711 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4450,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),(R Z5239 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u38 38),Z6112,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3577,Z6847,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R Z7052 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4510,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1906,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1906,Z1906⟩,⟨Z2859,Z6168,Z2859,Z2859⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3810,(R Z7229 u82 82),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1074 u86 86),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2181 106),(R (R Z5465 u36 36) u100 100),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3062 127),Z6314,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,Z7422,(R u65 Z447 65)⟩,⟨Z1364,(R (R Z4970 u26 26) u38 38),Z1364,Z1364⟩,⟨Z2389,(R (R Z5714 u36 36) u100 100),Z2389,Z2389⟩,⟨(R u63 Z3242 63),(R Z6563 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R (R Z4258 u26 26) u86 86),(R (R Z7710 u94 94) u118 118),Z618⟩,⟨Z1516,(R (R Z5138 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2598 49),Z5915,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3408,(R Z6758 u82 82),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z7115,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4560 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1984 40),(R Z5323 u86 86),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u49 Z2929 49),(R Z6202 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3843,(R Z7254 u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),Z4857,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R (R Z5546 u26 26) u36 36) u100 100),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3113 108),Z6410,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z497,Z4112,(R Z7459 u118 118),Z497⟩,⟨Z1401,Z5010,Z1401,Z1401⟩,⟨(R u40 Z2468 40),(R (R Z5762 u36 36) u100 100),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3261 127),Z6607,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z671,(R Z4296 u86 86),Z7793,Z671⟩,⟨(R Z1630 u24 24),Z5179,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,(R Z5985 u94 94),Z2656,Z2656⟩,⟨Z3464,Z6783,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7148,(R u1 Z89 1)⟩,⟨Z943,(R Z4610 u38 38),Z943,Z943⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R Z2987 u26 26),(R Z6232 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R (R Z7288 u82 82) u118 118),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4904 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2329,Z5600,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z6487 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4160,Z7631,(R u79 Z545 79)⟩,⟨Z1433,Z5047,Z1433,Z1433⟩,⟨(R u113 Z2527 113),(R (R Z5784 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z6670,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4384 u26 26) u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5206 u84 84) u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6022 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,Z6828,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R (R Z7186 u82 82) u118 118),Z141⟩,⟨Z984,Z4720,Z984,Z984⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3008 106),Z6278,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3992,Z7333,(R (R Z374 u6 6) u24 24)⟩,⟨Z1287,(R Z4934 u84 84),Z1287,Z1287⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5654 u38 38),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3201,(R Z6524 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z594,(R Z4202 u84 84),(R Z7665 u118 118),Z594⟩,⟨Z1491,(R Z5080 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z5829,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z6736,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4466,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,(R Z5246 u84 84),Z1810,Z1810⟩,⟨Z2806,Z6124,Z2806,Z2806⟩,⟨Z3589,(R Z6861 u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7067,(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4522,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1920,(R (R Z5283 u38 38) u84 84),Z1920,Z1920⟩,⟨(R u40 Z2871 40),(R Z6176 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R (R Z7236 u82 82) u118 118),(R u1 Z206 1)⟩,⟨Z1085,(R Z4782 u84 84),Z1085,Z1085⟩,⟨Z2203,(R Z5510 u26 26),Z2203,Z2203⟩,⟨Z3073,Z6320,Z3073,Z3073⟩⟩,⟨⟨Z455,(R Z4060 u86 86),Z7426,Z455⟩,⟨Z1371,Z4983,Z1371,Z1371⟩,⟨(R u106 Z2393 106),(R Z5723 u38 38),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3249 127),Z6568,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4268 u86 86),(R Z7727 u94 94),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2619,Z5958,Z2619,Z2619⟩,⟨Z3420,(R Z6763 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R Z7119 u94 94),(R u1 Z37 1)⟩,⟨Z887,(R (R Z4576 u36 36) u100 100),Z887,Z887⟩,⟨Z2016,(R (R (R (R Z5330 u26 26) u36 36) u86 86) u100 100),Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z6211 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z282 70),Z3849,(R Z7259 u82 82),(R u70 Z282 70)⟩,⟨(R u88 Z1162 88),(R (R Z4864 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z5550 u26 26) u36 36) u100 100),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3119,Z6440,Z3119,Z3119⟩⟩,⟨⟨(R u106 Z501 106),(R Z4128 u86 86),Z7483,(R u106 Z501 106)⟩,⟨Z1411,(R (R Z5015 u36 36) u100 100),Z1411,Z1411⟩,⟨(R Z2504 u104 104),(R (R Z5766 u36 36) u100 100),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),Z6619,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R Z4306 u86 86),(R Z7838 u118 118),Z690⟩,⟨(R Z1655 u94 94),Z5192,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2671 u36 36),Z5991,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3489,Z6790,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R Z7168 u118 118),(R u1 Z101 1)⟩,⟨Z963,Z4634,Z963,Z963⟩,⟨Z2095,(R Z5362 u86 86),Z2095,Z2095⟩,⟨(R (R Z2991 u26 26) u42 42),Z6244,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R (R Z7292 u82 82) u118 118),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z4916,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2339,Z5607,Z2339,Z2339⟩,⟨Z3175,Z6492,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4174,(R Z7635 u94 94),(R u79 Z556 79)⟩,⟨(R Z1442 u84 84),Z5053,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2531 113),(R (R Z5788 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),Z6692,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4406 u26 26),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1755 106),(R (R Z5223 u26 26) u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2743 113),Z6027,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,(R Z6833 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z158,Z3769,(R Z7192 u82 82),Z158⟩,⟨(R Z992 u24 24),Z4740,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u106 Z2169 106),(R Z5396 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4006,(R Z7343 u94 94),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1330,(R Z4939 u86 86),Z1330,Z1330⟩,⟨Z2376,(R (R Z5664 u36 36) u100 100),Z2376,Z2376⟩,⟨(R Z3224 u118 118),Z6535,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z4213 u36 36) u84 84) u100 100),(R Z7683 u118 118),(R u108 Z601 108)⟩,⟨(R Z1495 u94 94),(R Z5087 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2548 49),Z5859,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z6740,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),(R Z4478 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R Z5260 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2821 63),Z6131,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3595,(R Z6879 u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7080 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),Z4542,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u70 Z1959 70),(R Z5291 u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u88 Z2903 88),(R Z6188 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z218 u6 6),Z3826,(R (R Z7240 u82 82) u94 94),(R Z218 u6 6)⟩,⟨Z1141,(R (R (R Z4816 u26 26) u36 36) u100 100),Z1141,Z1141⟩,⟨(R Z2214 u44 44),(R (R (R Z5522 u26 26) u36 36) u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),Z6339,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4072,(R Z7434 u94 94),(R (R Z483 u26 26) u42 42)⟩,⟨Z1388,Z4990,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5752,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z6580,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4276 u36 36) u86 86) u100 100),(R (R Z7732 u94 94) u118 118),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5154 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z5964 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,Z6769,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7125 u94 94),(R u1 Z44 1)⟩,⟨Z922,(R (R Z4580 u36 36) u100 100),Z922,Z922⟩,⟨(R Z2028 u104 104),(R Z5340 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6220 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z291 70),Z3860,(R Z7264 u82 82),(R u70 Z291 70)⟩,⟨(R u88 Z1217 88),(R Z4868 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5558 u26 26) u38 38),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3127 63),(R Z6450 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z506,Z4140,(R Z7584 u94 94),Z506⟩,⟨(R Z1415 u26 26),(R (R Z5020 u36 36) u100 100),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2514 49),(R (R Z5776 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z6624 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4324,(R Z7851 u118 118),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5196 u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),Z6000,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3496,(R Z6818 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R Z7172 u118 118),(R u65 Z117 65)⟩,⟨(R Z967 u84 84),Z4691,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2108 u42 42),(R Z5371 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6252 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,Z7298,(R u79 Z335 79)⟩,⟨Z1264,(R (R Z4921 u84 84) u86 86),Z1264,Z1264⟩,⟨Z2344,(R (R Z5614 u36 36) u100 100),Z2344,Z2344⟩,⟨Z3191,(R Z6500 u94 94),Z3191,Z3191⟩⟩,⟨⟨Z567,Z4182,(R (R Z7641 u94 94) u118 118),Z567⟩,⟨Z1447,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2535 113),(R Z5794 u38 38),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3316,(R Z6703 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z741 15),Z4426,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,(R (R Z5234 u26 26) u84 84),Z1782,Z1782⟩,⟨Z2757,(R Z6104 u82 82),Z2757,Z2757⟩,⟨Z3559,(R Z6838 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3787,(R Z7199 u82 82),(R Z165 u36 36)⟩,⟨Z1026,Z4748,Z1026,Z1026⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5413 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3037 63),Z6290,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4018,Z7359,(R u1 Z415 1)⟩,⟨(R Z1338 u82 82),(R Z4944 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2381 106),(R (R Z5671 u36 36) u100 100),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6546,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z605,(R Z4222 u84 84),(R Z7687 u118 118),Z605⟩,⟨Z1502,(R Z5110 u26 26),Z1502,Z1502⟩,⟨(R u113 Z2569 113),Z5868,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,Z6747,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),Z4490,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z5267 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),Z6140,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3614,(R Z6883 u118 118),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7043 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4502,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1900,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R Z6164 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3795,(R Z7226 u82 82),(R Z188 u84 84)⟩,⟨(R Z1070 u86 86),Z4764,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z5421 u26 26) u36 36) u100 100),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3056 127),Z6310,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7395 u118 118),(R u65 Z440 65)⟩,⟨Z1355,(R Z4966 u26 26),Z1355,Z1355⟩,⟨(R u106 Z2386 106),(R (R Z5711 u36 36) u100 100),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3238 63),Z6559,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4246 u84 84),(R (R Z7703 u94 94) u118 118),(R u108 Z610 108)⟩,⟨Z1510,Z5134,Z1510,Z1510⟩,⟨(R u49 Z2595 49),(R Z5886 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,(R Z6754 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7110,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1980 40),(R Z5315 u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2920 49),(R Z6196 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R (R Z7247 u82 82) u94 94),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R (R Z4839 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,(R (R (R (R Z5542 u26 26) u36 36) u38 38) u100 100),Z2241,Z2241⟩,⟨Z3106,Z6402,Z3106,Z3106⟩⟩,⟨⟨(R u106 Z489 106),(R Z4088 u38 38),(R (R Z7442 u94 94) u118 118),(R u106 Z489 106)⟩,⟨Z1394,Z5004,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5758 u36 36) u38 38) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6596 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4290 u86 86),(R Z7766 u118 118),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R Z5164 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z5980,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z6778,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3719,Z7136,(R u70 (R u65 Z66 65) 70)⟩,⟨Z938,(R Z4604 u38 38),Z938,Z938⟩,⟨(R u40 Z2050 40),(R Z5348 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2966,(R (R Z6228 u82 82) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3868,(R Z7279 u82 82),(R (R u70 Z298 70) u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4881,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2318,(R Z5583 u26 26),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6464,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4152 u36 36) u100 100),Z7604,(R u79 Z539 79)⟩,⟨Z1427,Z5033,Z1427,Z1427⟩,⟨(R u49 Z2524 49),(R (R Z5781 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z6664,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u70 Z715 70),Z4364,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5202 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6016,Z2700,Z2700⟩,⟨Z3512,Z6825,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R Z7179 u82 82),(R u65 Z129 65)⟩,⟨Z978,Z4708,Z978,Z978⟩,⟨(R u106 Z2116 106),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3005 106),Z6264,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3984 u84 84),(R Z7321 u94 94),(R u79 Z346 79)⟩,⟨Z1283,(R (R Z4928 u38 38) u84 84),Z1283,Z1283⟩,⟨Z2352,Z5648,Z2352,Z2352⟩,⟨Z3198,(R Z6519 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4192 u84 84) u86 86),Z7651,(R Z588 u44 44)⟩,⟨Z1470,(R (R Z5074 u26 26) u86 86),Z1470,Z1470⟩,⟨Z2541,(R Z5811 u38 38),Z2541,Z2541⟩,⟨Z3322,(R Z6712 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z746 79),Z4452,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1789 u36 36),(R Z5243 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2777 u38 38),Z6119,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3578,Z6852,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,Z7056,(R u1 Z10 1)⟩,⟨(R u79 Z785 79),(R (R Z4516 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,(R (R Z5277 u38 38) u84 84),Z1911,Z1911⟩,⟨Z2860,(R Z6170 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3811,(R Z7230 u82 82),(R (R Z192 u84 84) u100 100)⟩,⟨Z1075,(R Z4776 u84 84),Z1075,Z1075⟩,⟨(R u106 Z2182 106),(R (R Z5469 u36 36) u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),Z6316,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4052,(R Z7423 u94 94),(R u65 Z449 65)⟩,⟨Z1366,Z4980,Z1366,Z1366⟩,⟨Z2390,(R (R Z5715 u36 36) u100 100),Z2390,Z2390⟩,⟨(R u63 Z3244 63),(R Z6564 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4262 u86 86),(R Z7719 u94 94),(R u15 Z620 15)⟩,⟨Z1520,Z5144,Z1520,Z1520⟩,⟨(R u49 Z2606 49),Z5918,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3412,(R Z6760 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7116 u118 118),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4568 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,(R (R Z5327 u26 26) u86 86),Z1989,Z1989⟩,⟨(R u49 Z2930 49),(R Z6203 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3845,(R (R Z7255 u82 82) u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2274 108),(R (R (R Z5547 u26 26) u36 36) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3114 108),Z6412,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z498 106),Z4116,Z7465,(R u106 Z498 106)⟩,⟨Z1402,Z5011,Z1402,Z1402⟩,⟨(R u40 Z2469 40),(R (R Z5763 u36 36) u100 100),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3262 127),Z6608,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z677,(R Z4298 u86 86),(R Z7794 u118 118),Z677⟩,⟨(R Z1631 u24 24),Z5185,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2665,(R Z5986 u94 94),Z2665,Z2665⟩,⟨Z3465,Z6784,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z7151,(R u1 Z91 1)⟩,⟨Z960,(R Z4616 u38 38),Z960,Z960⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z5354 u38 38) u86 86),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6234,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R Z7289 u82 82),(R u15 Z309 15)⟩,⟨Z1235,(R Z4905 u86 86),Z1235,Z1235⟩,⟨Z2330,Z5604,Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R Z6488 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4168,(R Z7632 u118 118),(R u79 Z550 79)⟩,⟨Z1436,Z5050,Z1436,Z1436⟩,⟨(R u113 Z2528 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),Z6671,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4386 u26 26) u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5207 u84 84) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),(R Z6023 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3531,(R Z6829 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z146,Z3764,(R Z7187 u82 82),Z146⟩,⟨Z985,Z4726,Z985,Z985⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5387 u38 38) u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z3010 106),Z6280,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z3994 u26 26),Z7340,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1317,(R Z4935 u84 84),Z1317,Z1317⟩,⟨(R (R Z2370 u38 38) u42 42),Z5659,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3203,(R (R Z6526 u94 94) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u108 Z595 108),(R Z4204 u84 84),Z7675,(R u108 Z595 108)⟩,⟨Z1492,(R Z5083 u86 86),Z1492,Z1492⟩,⟨(R u49 Z2545 49),Z5833,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z6737 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4470,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6125 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,Z6870,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7070,(R u65 Z19 65)⟩,⟨(R u79 Z789 79),Z4524,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1922,(R Z5288 u84 84),Z1922,Z1922⟩,⟨(R u40 Z2873 40),(R Z6182 u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u1 Z207 1),Z3817,(R Z7237 u82 82),(R u1 Z207 1)⟩,⟨Z1094,(R (R (R Z4789 u36 36) u86 86) u100 100),Z1094,Z1094⟩,⟨Z2204,(R (R (R Z5511 u26 26) u36 36) u100 100),Z2204,Z2204⟩,⟨Z3086,Z6328,Z3086,Z3086⟩⟩,⟨⟨Z459,Z4064,Z7430,Z459⟩,⟨Z1375,Z4987,Z1375,Z1375⟩,⟨Z2394,(R Z5724 u38 38),Z2394,Z2394⟩,⟨(R u127 Z3250 127),Z6571,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4270 u86 86),(R (R Z7728 u94 94) u118 118),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5149 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z5960,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,Z6764,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R Z7120 u94 94),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),(R (R Z4577 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2024 u104 104),(R (R Z5335 u26 26) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6212 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3854,(R Z7261 u82 82),(R u70 Z284 70)⟩,⟨Z1171,(R (R Z4865 u36 36) u100 100),Z1171,Z1171⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5551 u26 26) u38 38),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3124,(R Z6444 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z503 106),Z4132,(R Z7484 u118 118),(R u106 Z503 106)⟩,⟨Z1412,(R (R Z5017 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u49 Z2509 49),(R (R Z5767 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6620,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4308 u86 86),(R Z7840 u118 118),(R Z692 u6 6)⟩,⟨Z1659,(R (R Z5193 u84 84) u86 86),Z1659,Z1659⟩,⟨Z2678,Z5992,Z2678,Z2678⟩,⟨Z3491,(R Z6791 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,Z7169,(R u1 Z104 1)⟩,⟨(R Z964 u84 84),Z4638,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2104 u42 42),(R (R (R Z5363 u36 36) u86 86) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2992,Z6246,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),Z3882,Z7295,(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z4917,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2341,(R (R (R Z5608 u36 36) u38 38) u100 100),Z2341,Z2341⟩,⟨Z3177,(R Z6494 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z4176,(R Z7637 u94 94),(R u79 Z557 79)⟩,⟨(R Z1444 u84 84),Z5056,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2532 113),(R Z5790 u38 38),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z6695 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4410 u26 26),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1756 106),(R (R Z5224 u26 26) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2744 113),Z6028,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,(R Z6835 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z162,Z3771,(R Z7193 u82 82),Z162⟩,⟨(R Z995 u24 24),(R (R Z4741 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2170 106),(R Z5404 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3024 63),(R Z6286 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R (R Z4010 u36 36) u100 100),(R Z7349 u94 94),Z406⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4941 u86 86),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2378,(R (R Z5667 u36 36) u100 100),Z2378,Z2378⟩,⟨(R (R Z3225 u94 94) u118 118),Z6536,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z602,(R (R (R Z4214 u36 36) u84 84) u100 100),Z7684,Z602⟩,⟨(R Z1496 u94 94),(R Z5103 u26 26),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2549 49),Z5863,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z6744,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z757 79),(R Z4480 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z5264 u84 84),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6132,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,Z6880,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7081,(R u65 Z23 65)⟩,⟨(R u79 Z794 79),Z4544,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u70 Z1968 70),(R Z5307 u84 84),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6190 u82 82) u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3827,(R (R Z7242 u82 82) u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1142,(R Z4825 u26 26),Z1142,Z1142⟩,⟨(R u108 Z2217 108),(R Z5531 u26 26),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z6340,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4074,(R Z7435 u94 94),(R (R Z484 u26 26) u42 42)⟩,⟨Z1389,Z4991,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5753 u36 36) u38 38) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z6587,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4278 u38 38) u86 86),(R Z7739 u118 118),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5155 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z5966,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z6773,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R (R Z7126 u94 94) u118 118),(R u1 Z45 1)⟩,⟨Z925,(R (R Z4584 u36 36) u100 100),Z925,Z925⟩,⟨Z2029,(R Z5341 u86 86),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z6223 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3861,(R Z7268 u82 82),(R (R u70 Z294 70) u86 86)⟩,⟨(R u88 Z1218 88),(R Z4872 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2295,(R Z5562 u26 26),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z6452 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4142,(R Z7585 u94 94),Z512⟩,⟨Z1421,(R Z5021 u38 38),Z1421,Z1421⟩,⟨(R u49 Z2515 49),(R (R Z5777 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6627,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4330 u36 36) u100 100),(R Z7852 u118 118),(R u70 Z702 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5197 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6006,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3498,Z6819,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3747,(R Z7173 u82 82),(R u65 Z118 65)⟩,⟨Z969,Z4694,Z969,Z969⟩,⟨(R u106 Z2110 106),(R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3001 106),Z6254,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z340 79),Z3902,Z7299,(R u79 Z340 79)⟩,⟨Z1265,(R (R Z4923 u26 26) u84 84),Z1265,Z1265⟩,⟨Z2345,(R (R Z5615 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3194,(R Z6504 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z568,Z4184,(R Z7642 u94 94),Z568⟩,⟨Z1452,(R Z5065 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2536 113),(R Z5802 u38 38),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z6704 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4432 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,(R Z5236 u84 84),Z1785,Z1785⟩,⟨Z2768,Z6106,Z2768,Z2768⟩,⟨Z3560,Z6844,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3791,(R (R Z7200 u82 82) u118 118),(R Z166 u36 36)⟩,⟨Z1037,Z4749,Z1037,Z1037⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5414 u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3045 127),Z6291,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4020,(R Z7360 u118 118),(R u1 Z426 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4948 u86 86),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2382,(R Z5677 u38 38),Z2382,Z2382⟩,⟨(R (R Z3229 u94 94) u118 118),Z6547,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4234 u84 84),(R Z7693 u94 94),(R u108 Z606 108)⟩,⟨Z1503,(R Z5111 u26 26),Z1503,Z1503⟩,⟨(R u113 Z2570 113),Z5869,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3365,(R Z6748 u82 82),Z3365,Z3365⟩⟩,⟨⟨(R u15 Z761 15),Z4492,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2840 127),Z6148,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3615,(R Z7037 u82 82),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33880 ok33880)
