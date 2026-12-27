import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 801722103438393364) (lf 57349)) (node (lf 1564823) (lf 327704) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 109963377115190) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980517101) (lf 105014769516586) (lf 16980517101) (lf 16980517101))) (node (node (lf 79174032212100) (lf 3277145) (lf 1044928579018194986) (lf 79174032212100)) (node (lf 1400973) (lf 1117005965339246616) (lf 1400973) (lf 1400973)) (node (lf 16309248211) (lf 16913072252) (lf 16309248211) (lf 16309248211)) (node (lf 13724936101522781798452) (lf 120952655151164) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224996691971768328) (lf 10939072536) (lf 120952453791804) (lf 1224996691971768328)) (node (lf 7852171285) (lf 9150666010240467468316) (lf 7852171285) (lf 7852171285)) (node (lf 1567320846489067610) (lf 666607518017028104) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255332443) (lf 1044957723190165586) (lf 8255332443) (lf 8255332443))) (node (node (lf 48932092846089) (lf 16644595832) (lf 48932092846089) (lf 48932092846089)) (node (lf 67624059232299) (lf 819750793988456494) (lf 67624059232299) (lf 67624059232299)) (node (lf 7986798663) (lf 1044912086343999500) (lf 7986798663) (lf 7986798663)) (node (lf 8658067553) (lf 7305739390291907379208) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1098959680723976212) (lf 1204363)) (node (lf 10805805200) (lf 98960341893144) (lf 10805805200) (lf 10805805200)) (node (lf 15638012041) (lf 1116994970222854202) (lf 15638012041) (lf 15638012041)) (node (lf 16040714415) (lf 97862910771250) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 3539297) (lf 9002920932959310135346) (lf 10403029131)) (node (lf 131403384971431) (lf 85766202261532) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 14362083414) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443547829) (lf 122609640030276) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570453523) (lf 837759151358033948) (lf 1099005860212703300) (lf 5570453523)) (node (lf 65424633258023) (lf 100059853537320) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 891817738707189768) (lf 1827031) (lf 1827031)) (node (lf 70926889492573) (lf 1044957723861254236) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361547) (lf 1116971880478343184) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 131953073193006) (lf 35738222026781) (lf 35738222026781)) (node (lf 108807751488355205487820840) (lf 105013293121556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3285391) (lf 909801896486141960) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9002812839971183280166) (lf 9463472261)) (node (lf 127005875364007) (lf 1135007169977434136) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 13422559296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177961) (lf 101159298105400) (lf 16175177961) (lf 16175177961))) (node (node (lf 1206980094371930116) (lf 3506545) (lf 101160975892536) (lf 1206980094371930116)) (node (lf 11289920815357227335731) (lf 9297969746852769595420) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 66526963769369) (lf 1080977167783559246) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 945864779774967878) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 131954482479144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 6442975272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 1044957718224109576) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 630578718649188360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280076) (lf 102264245534736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 102266661453876) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227)) (node (lf 3408145) (lf 666609714691473420) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 1098969576328691750) (lf 13355835527)) (node (lf 7046766601) (lf 113263120072728) (lf 7046766601) (lf 7046766601)) (node (lf 16174882961) (lf 1117010363385823296) (lf 16174882961) (lf 16174882961)) (node (lf 16577896691) (lf 1004423675531460664) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3375485) (lf 8707908139066776682552) (lf 5301985295)) (node (lf 3825639475) (lf 1134992876326354972) (lf 3825639475) (lf 3825639475)) (node (lf 138003542139091) (lf 122604673818632) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554745) (lf 111057050468426) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 1335360) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 16912449576) (lf 31339638497305) (lf 31339638497305)) (node (lf 860261) (lf 105012756185100) (lf 860261) (lf 860261)) (node (lf 2105583) (lf 747672309497905160) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 783712100156669976) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 117659824472116) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 1004411579695415334) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 1044912086343712780) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3359023) (lf 828743699860488212) (lf 90119)) (node (lf 1318945) (lf 6442778648) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 1116992771199598646) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211051) (lf 1004413778987139114) (lf 7584211051) (lf 7584211051))) (node (node (lf 109960827576454) (lf 3490139) (lf 9002839868166017318962) (lf 109960827576454)) (node (lf 1433647) (lf 1135024762163740696) (lf 1433647) (lf 1433647)) (node (lf 14832787605) (lf 1117010368754810966) (lf 14832787605) (lf 14832787605)) (node (lf 136905641320629) (lf 127558314950716) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731940489) (lf 548888) (lf 1044956066809086012) (lf 9731940489)) (node (lf 134702322573461) (lf 11677319208) (lf 134702322573461) (lf 134702322573461)) (node (lf 1567320846489067548) (lf 860280996443275272) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16980599003) (lf 1099000918718709842) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252196339615170568) (lf 117658683703382) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 11677466670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 1098955282677751820) (lf 15638257863) (lf 15638257863)) (node (lf 8658034753) (lf 8560117987306438590472) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1062930883168206868) (lf 1597587)) (node (lf 6778429481) (lf 981883680853491736) (lf 6778429481) (lf 6778429481)) (node (lf 50033081278475) (lf 1135017069743407162) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084186217) (lf 1004413779524010034) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624270987) (lf 3342691) (lf 9003074055346641010738) (lf 13624270987)) (node (lf 16174669969) (lf 85768349745180) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038389123694614) (lf 14630518874) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 120952655151172) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1080953531236483100) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 100062001020968) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095537184) (lf 909801897895477256) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68726792364093) (lf 1062977068226936936) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 85771570872336) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 9298086850338686091310) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789404873) (lf 1004411578487455764) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457287) (lf 1062924286098440200) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1105927) (lf 3178821) (lf 8117396146029278461990) (lf 1105927)) (node (lf 1035927981531652258) (lf 963872580610506776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 43435743043599) (lf 13825065024) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952553) (lf 105015709040696) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321394720901) (lf 3195253) (lf 1098979471933341752) (lf 86321394720901)) (node (lf 133602945179827) (lf 102265050841116) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248956297240) (lf 1080981565830070358) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 66528440295513) (lf 990900776048754758) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931263069331460) (lf 927848737299611694) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772813353) (lf 1638440) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925351) (lf 1098983321566609416) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703836) (lf 8559919828922833928200) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521223348365) (lf 117657408552976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 109963242897460) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 1062972117538930708) (lf 7315742763) (lf 7315742763)) (node (lf 3522833) (lf 747674507984289804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 8707908129171172032550) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 131954818023448) (lf 32438747488267) (lf 32438747488267)) (node (lf 16107815056) (lf 131948912312384) (lf 16107815056) (lf 16107815056)) (node (lf 16577880275) (lf 1062972119954849848) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 3359103) (lf 115454224400444) (lf 11745222795)) (node (lf 33538661834773) (lf 1117002669220626460) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410684874907) (lf 122606687084582) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 1044946177043005514) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 6442999872) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 1117010363385823272) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564549) (lf 122604942295052) (lf 7852564549) (lf 7852564549)) (node (lf 2056431) (lf 8560036922513145774088) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 109961631989784) (lf 778267) (lf 778267)) (node (lf 178125514752004) (lf 136351522422836) (lf 178125514752004) (lf 178125514752004)) (node (lf 1941613) (lf 122606687289382) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 8560280119092047478796) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 8707691946493453205524) (lf 1106053)) (node (lf 6509830173) (lf 95661806960664) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 12214599734) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 1044957720505810986) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 3342685) (lf 990889780730888242) (lf 1812045835)) (node (lf 11142112669538808283150) (lf 131948912312344) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14765670548) (lf 1117024662405972080) (lf 14765670548) (lf 14765670548)) (node (lf 16980582645) (lf 108864469516356) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187977) (lf 10939531288) (lf 1099005860212703292) (lf 1187977)) (node (lf 1098979476296319124) (lf 837768490630152232) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353181) (lf 828737102455177224) (lf 16980353181) (lf 16980353181)) (node (lf 16846250203) (lf 127550328922200) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 136350381572192) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109979) (lf 1116988373153087534) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 860280997248581652) (lf 16577781959) (lf 16577781959)) (node (lf 17249050873) (lf 891787497708158984) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 73733) (lf 3522875) (lf 1098959680724205588) (lf 73733)) (node (lf 1315106070263562244) (lf 1135006070465789976) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 12175328519691862294538) (lf 131953878499386) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 1004423675128807474) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 101160975827000) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 95667980976156) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 16107044960) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 127558314950724) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 102265520603176) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 12482723880) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 1004418174752014344) (lf 876645) (lf 876645)) (node (lf 114852675792889672121417788) (lf 1099005860212703327) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 810727102059282448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 1135002771931267118) (lf 68723570810909) (lf 68723570810909)) (node (lf 136904835899593) (lf 945837291984273428) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293449) (lf 8707773004689676255240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 91264028999718) (lf 4764917767)) (node (lf 3825541159) (lf 13422297112) (lf 3825541159) (lf 3825541159)) (node (lf 16040714443) (lf 16107044928) (lf 16040714443) (lf 16040714443)) (node (lf 8255348851) (lf 909828286174543928) (lf 8255348851) (lf 8255348851))) (node (node (lf 702640716170477700) (lf 3252619) (lf 945857082723811384) (lf 702640716170477700)) (node (lf 133603213631667) (lf 9297996768450533867548) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 9298276023513268551766) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621024345) (lf 1044957722384859206) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 136352864600104) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990891) (lf 666609717040283660) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 6789068426640514777096) (lf 1007727) (lf 1007727))) (node (node (lf 720662262378037388) (lf 136349106503696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601592) (lf 1080962874132135988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255266859) (lf 860285396503117862) (lf 8255266859) (lf 8255266859)) (node (lf 3326229) (lf 801717703512834060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3162451) (lf 828755793951522858) (lf 13745036271621)) (node (lf 1342130966965346314) (lf 14362001432) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 63228026216531) (lf 1135039055815114816) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 12818350140) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 3539327) (lf 129749620391996) (lf 13892968591)) (node (lf 64324987412501) (lf 119857237147676) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 14965997631) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 1098989372571549770) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870385950048390) (lf 117661167280214) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416630964) (lf 131948912312360) (lf 12416630964) (lf 12416630964)) (node (lf 16443580645) (lf 945832893937762316) (lf 16443580645) (lf 16443580645)) (node (lf 2023647) (lf 765686707470549000) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 1080949679992307736) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 8855401024664405458996) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 1062972118746890278) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195173) (lf 747678906567671828) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 909808493555843092) (lf 1597573)) (node (lf 4362346513) (lf 1116988373152940056) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 927843783054721082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 860288695843356722) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033287691) (lf 3440993) (lf 1044932977064706098) (lf 5033287691)) (node (lf 11745452199) (lf 1135039055815114776) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 13825212494) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 111057050353732) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570207763) (lf 136350381572120) (lf 127550328864836) (lf 5570207763)) (node (lf 1499191) (lf 98962489376808) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 122604673794056) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 134153237332056) (lf 2072701) (lf 2072701))) (node (node (lf 6107127827) (lf 9663873040) (lf 6107127827) (lf 6107127827)) (node (lf 1126004372998078618) (lf 1117002670428586030) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908841) (lf 828743701672427540) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 990866690986704904) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 765703200144965670) (lf 4630618117)) (node (lf 30239724199943) (lf 12214255640) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509461643) (lf 9298239979323086733370) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194349) (lf 1098976173398417458) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 1098979471933276216) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 900818891990007836) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 138554572243056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 134148203995204) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 117658683621416) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 13422297128) (lf 135801968320663) (lf 135801968320663)) (node (lf 843843) (lf 990866691188293640) (lf 843843) (lf 843843)) (node (lf 141304224719085) (lf 1099008066416705644) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 810727104206766096) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900734477227950108) (lf 819754094670823476) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1080992019110461640) (lf 122605479329812) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244301) (lf 8560280116893024223240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 91265371242534) (lf 10134560903)) (node (lf 57728185999399) (lf 131948912050200) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040714383) (lf 1080977167783411776) (lf 16040714383) (lf 16040714383)) (node (lf 7986896947) (lf 105015709204536) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 3506553) (lf 1098979471933505592) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 981870486714056732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104575551798932480008470554) (lf 1117024657037197408) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643491687329514818043960) (lf 1098987168514957382) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810733704834072708) (lf 12483584058) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136281) (lf 14630469672) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 1004400582834143244) (lf 1876069) (lf 1876069)) (node (lf 909375) (lf 8707529810309797806088) (lf 909375) (lf 909375))) (node (node (lf 990878240020267148) (lf 9150566924451595370512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 963880283500363828) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 122606687060006) (lf 15906726091) (lf 15906726091)) (node (lf 3375389) (lf 828739303156154380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 93463052255274) (lf 9739988966106397196292)) (node (lf 12550758539) (lf 16643981336) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668770955282) (lf 14631370842) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 122609103093820) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 18143082815497) (lf 89619861864464) (lf 1044943972181000252) (lf 18143082815497)) (node (lf 64325255864341) (lf 138548935098396) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 860264503768612872) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 122609640079442) (lf 2056315) (lf 2056315))) (node (node (lf 48930482233365) (lf 1335392) (lf 48930482233365) (lf 48930482233365)) (node (lf 16644513974) (lf 6862999539014284247086) (lf 16644513974) (lf 16644513974)) (node (lf 7449944167) (lf 122604942458892) (lf 7449944167) (lf 7449944167)) (node (lf 9445859000902036996286) (lf 801715505026449416) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 100059182333976) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 837769590544482358) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 1004400584847409194) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326245) (lf 765693304540315668) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 8560090972305744085012) (lf 90117)) (node (lf 1826967) (lf 113254932480024) (lf 1826967) (lf 1826967)) (node (lf 127007486189767) (lf 12214337590) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484325) (lf 93464864260138) (lf 16980484325) (lf 16980484325))) (node (node (lf 900799099506311300) (lf 3293529) (lf 828760191998033970) (lf 900799099506311300)) (node (lf 1941675) (lf 117654187327512) (lf 1941675) (lf 1941675)) (node (lf 14698569875) (lf 963883583377424462) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250566708) (lf 122610311200828) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956877) (lf 100066497314840) (lf 127550328864828) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 9298239962830412316700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1567305453124927516) (lf 1004384089891045384) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8255135803) (lf 1062964968028889170) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 16912769148) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 837765192497971246) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 1044957718492545036) (lf 6912794663) (lf 6912794663)) (node (lf 8658067521) (lf 7748461248061741924360) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3473719) (lf 909808493555908628) (lf 1335435)) (node (lf 1368227) (lf 109963242799128) (lf 1368227) (lf 1368227)) (node (lf 127556839325832) (lf 1135009369000771642) (lf 127556839325832) (lf 127556839325832)) (node (lf 8855513644349823500462) (lf 122607492431922) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 3162467) (lf 1098976173398622258) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 109961632088092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 131955757547606) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513076) (lf 12818513988) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10134659219) (lf 89620667170844) (lf 1099008059235991620) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 109963377033256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827023) (lf 891787499385962504) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 1062970465587028060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 6862891436130552741904) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 138550143057966) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282160193960349040680) (lf 81370236354580) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293443) (lf 74772696825864) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 828753594928267302) (lf 10000343173)) (node (lf 127005338427527) (lf 102258876825624) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 131954818023488) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 105015708975160) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720907) (lf 3539313) (lf 990893079265837112) (lf 86321394720907)) (node (lf 11289920813158069854226) (lf 6863008536317934354460) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1549304248956297302) (lf 1117005965339394126) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577650871) (lf 1004418178912763974) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931263069331474) (lf 136350381572136) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9076653868811560468630) (lf 131948912050216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1062954524547579912) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975724) (lf 630578719186059272) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86322065875085) (lf 9664200720) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 837768493180338228) (lf 516151) (lf 516151)) (node (lf 7449976939) (lf 1044957719029415956) (lf 7449976939) (lf 7449976939)) (node (lf 3440913) (lf 666609715228344332) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 891803991590617126) (lf 11208417415)) (node (lf 57728185999369) (lf 117661166649368) (lf 57728185999369) (lf 57728185999369)) (node (lf 16107815112) (lf 1135024762163740736) (lf 16107815112) (lf 16107815112)) (node (lf 16846332147) (lf 1044940129259290680) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 3391869) (lf 9003056044246666379320) (lf 9731956875)) (node (lf 31339638579221) (lf 13423050780) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439131) (lf 105012488036360) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 122609103208522) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 548928) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 113256140750888) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852630117) (lf 122604942229516) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 7453232278088559411208) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 810733698323546136) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 119858847760436) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1004413778718703654) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 1098955282677465100) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 828743701202665492) (lf 155655)) (node (lf 2214830105) (lf 131948911853592) (lf 2214830105) (lf 2214830105)) (node (lf 127007083520135) (lf 1135007169977516086) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584211047) (lf 1004418177033715754) (lf 7584211047) (lf 7584211047))) (node (node (lf 109960827576452) (lf 3178845) (lf 97861098766386) (lf 109960827576452)) (node (lf 25841409253391) (lf 119853210615832) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400341) (lf 119860189986906) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 129749620613180) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715085) (lf 1597464) (lf 1062970465587003452) (lf 10805715085)) (node (lf 134702591025301) (lf 927837185984806952) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353243) (lf 1004396184519131144) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 120952655151192) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210760) (lf 1117010366271782998) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 963865983540789294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 1099000914021089292) (lf 15638257831) (lf 15638257831)) (node (lf 8657969249) (lf 8707691939896383438856) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 1098959680724041748) (lf 7158066364012550996100)) (node (lf 160532187643908) (lf 98962489376792) (lf 160532187643908) (lf 160532187643908)) (node (lf 12175328519692063694914) (lf 113262180548666) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 1004418177570586674) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 3211625) (lf 101159633649720) (lf 11476885643)) (node (lf 1974417) (lf 1116978477548240924) (lf 1974417) (lf 1974417)) (node (lf 135804116164807) (lf 131956025983066) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 122610311200836) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1116982328255512604) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 1116992771199516712) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 1004413776705437704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 1062977062656868447) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 810727101253877776) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 963865984212058158) (lf 35738221977629) (lf 35738221977629)) (node (lf 136904835915977) (lf 909808494965243924) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178761) (lf 1098953083654275080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 8560118003799113007142) (lf 2617319431)) (node (lf 1035923583015338118) (lf 102261024309272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920488879339945998) (lf 14362001472) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 101161445654584) (lf 1974505) (lf 1974505))) (node (node (lf 9731940485) (lf 3277173) (lf 891813887195267128) (lf 9731940485)) (node (lf 102816485367955) (lf 837755299040804892) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794139) (lf 1135024762163822678) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 1004423676470984774) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516339626131) (lf 107214061436974) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 117661166649384) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990887) (lf 1098953083654496264) (lf 1990887) (lf 1990887)) (node (lf 1153060609204256988) (lf 8707493781512778776584) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506840682645) (lf 119856431841296) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 12080119860) (lf 1564847) (lf 1564847)) (node (lf 7449960523) (lf 1098983322371915796) (lf 7449960523) (lf 7449960523)) (node (lf 3227925) (lf 747674508521160716) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3457359) (lf 9003056034351061729318) (lf 1122313)) (node (lf 1342104577880973322) (lf 136352864600088) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 131955221397648) (lf 136347495694400) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880243) (lf 1098983324787834936) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 3383707) (lf 5906137148) (lf 13892706443)) (node (lf 64325524299827) (lf 1135017067730141212) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855771) (lf 14965792828) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 1044946171204460618) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 131952334995520) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 1135024762163740712) (lf 66524816023577) (lf 66524816023577)) (node (lf 958565) (lf 891789698409218060) (lf 958565) (lf 958565)) (node (lf 2056415) (lf 8707610875103090622472) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 10469212184) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 138550545711156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 990883183862710310) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 8707908114877520871436) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 9002839851673342902292) (lf 1138821)) (node (lf 2214797329) (lf 11677319192) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 138550679928886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 1098983323848310826) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3318163) (lf 1044932977064640562) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 136347495694360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16376283284) (lf 1135039060915486832) (lf 16376283284) (lf 16376283284)) (node (lf 139104933028021) (lf 108858027065412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319057) (lf 13087014936) (lf 108857557303364) (lf 1319057)) (node (lf 1098979476296319124) (lf 98960341893160) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138553297944732) (lf 860288693024784392) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250171) (lf 127558314950744) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 79167521751056) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 1135002771931004974) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 1004396185324437524) (lf 16577781927) (lf 16577781927)) (node (lf 17249050865) (lf 909801896486076424) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3178813) (lf 9003056024455457079316) (lf 4630585349)) (node (lf 160535408967684) (lf 837769590141796376) (lf 160535408967684) (lf 160535408967684)) (node (lf 99740291233317385788735498) (lf 136351925076026) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 1044940128856637490) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1155085) (lf 3244397) (lf 990893079265771576) (lf 1155085)) (node (lf 63225610018867) (lf 7600842270470639566876) (lf 63225610018867) (lf 63225610018867)) (node (lf 999917328870719638) (lf 16643981408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130803) (lf 129755190755396) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 10939269160) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669463) (lf 102261024309288) (lf 135802102669463) (lf 135802102669463)) (node (lf 942181) (lf 105012487979016) (lf 942181) (lf 942181)) (node (lf 139105067245805) (lf 1099005867393450088) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 900818891184701456) (lf 1286173) (lf 1286173)) (node (lf 11658630518499585720348) (lf 819754092523339828) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 136905372803273) (lf 1004418175557320724) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 990866690986934280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 91265371176998) (lf 4765048839)) (node (lf 2751782921) (lf 524312) (lf 2751782921) (lf 2751782921)) (node (lf 13893197967) (lf 16643981376) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 1004413779926663224) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 3375481) (lf 990893079266000952) (lf 1140973579)) (node (lf 133603213598867) (lf 109961632284700) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398212635) (lf 1080983764853325914) (lf 51133398212635) (lf 51133398212635)) (node (lf 66527500640313) (lf 1062958376529264710) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312389) (lf 837769597188259894) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 138551887888424) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 1004384090159480844) (lf 1925283) (lf 1925283)) (node (lf 1007679) (lf 666607515668217864) (lf 1007679) (lf 1007679))) (node (node (lf 8117288054694580748428) (lf 138548129792016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 1116991671687970868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 1004400584578973734) (lf 7181262891) (lf 7181262891)) (node (lf 3424537) (lf 9002812825677532119052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541129293829) (lf 3195219) (lf 828755794488393770) (lf 22541129293829)) (node (lf 12550791339) (lf 14630469656) (lf 12550791339) (lf 12550791339)) (node (lf 12470512453668972421186) (lf 1135043453861691456) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9224480056519836713138) (lf 6375899196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 1335363) (lf 134148203774012) (lf 7600842263877932630150)) (node (lf 4094107701) (lf 10469769244) (lf 4094107701) (lf 4094107701)) (node (lf 9224371956933029609626) (lf 127558314950719) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933496) (lf 1098989367538212938) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48929945346069) (lf 117661167542358) (lf 48929945346069) (lf 48929945346069)) (node (lf 136351858475188) (lf 136347495694376) (lf 136351858475188) (lf 136351858475188)) (node (lf 16443613413) (lf 1004418175020449804) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 765686708007419912) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 1116978477548142616) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 1080962874132398132) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441600868458) (lf 1098983323579875366) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227941) (lf 8560036929110215540756) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 81369766526996) (lf 1138823)) (node (lf 6509830161) (lf 1135002771930857496) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 981886979388473402) (lf 15638012103) (lf 15638012103)) (node (lf 16040943791) (lf 105015306321970) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 3473761) (lf 1062947375842623538) (lf 2885902347)) (node (lf 16040452267) (lf 1135043453861691416) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587207) (lf 131955220676686) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 122609103093828) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570224147) (lf 89620666974236) (lf 129749620555844) (lf 5570224147)) (node (lf 31339772796967) (lf 1080962874132037672) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 105012487815176) (lf 778327) (lf 778327)) (node (lf 68727732019293) (lf 134148203995224) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959644171) (lf 963849490866044944) (lf 3959644171) (lf 3959644171)) (node (lf 1126004372998013082) (lf 113261375242286) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 62129454243881) (lf 1004403881905946644) (lf 62129454243881) (lf 62129454243881)) (node (lf 3187075) (lf 1044909887320457224) (lf 3187075) (lf 3187075)))) (node (node (node (lf 172037) (lf 3375425) (lf 765703200681836582) (lf 172037)) (node (lf 10847144907794660253702) (lf 100062001020952) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1053962173398212802) (lf 9298276008120105762874) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194345) (lf 1098983324385181746) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206973497100812292) (lf 3375473) (lf 891813885987291192) (lf 1206973497100812292)) (node (lf 63225610002451) (lf 98966515908636) (lf 63225610002451) (lf 63225610002451)) (node (lf 66526963769431) (lf 138555109113976) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 134155384815684) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 119857706909736) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 524328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 1004423672310235144) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 5460866824533992112136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569877) (lf 100065222246416) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900736126696718364) (lf 9150404814656219037748) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1117020816129425608) (lf 990873288258060308) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293453) (lf 8707908112678497615880) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 990883183661187110) (lf 11208302727)) (node (lf 57727112241161) (lf 136347495432216) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 1135020364117164096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 101161445818424) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301723147) (lf 3539321) (lf 8560280143281303289912) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 85768349941788) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 1135039055815114848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445145505848) (lf 1099000917913403462) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 102265520914490) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 786472) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 860288693293219852) (lf 7315726437) (lf 7315726437)) (node (lf 115457138689183988937637950) (lf 9002677715489687502856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489035404) (lf 9298140877041540218896) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 581699) (lf 109963243159604) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 105014501081126) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 8117396131735627300876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3490135) (lf 909820588183748650) (lf 9740061023700435124228)) (node (lf 15772115115) (lf 16912449560) (lf 15772115115) (lf 15772115115)) (node (lf 14698602707) (lf 1638496) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681444) (lf 122609640030268) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224988445433233416) (lf 10939924496) (lf 1044946171204288572) (lf 1224988445433233416)) (node (lf 4094074901) (lf 8855419025868775440412) (lf 4094074901) (lf 4094074901)) (node (lf 53332555816989) (lf 630578720997998600) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 1004423677276291154) (lf 8389615731) (lf 8389615731))) (node (node (lf 31337759285257) (lf 1597536) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513972) (lf 900818893197967406) (lf 16644513972) (lf 16644513972)) (node (lf 7047274567) (lf 990868890211549196) (lf 7047274567) (lf 7047274567)) (node (lf 2105473) (lf 9002812823478508863496) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 102258474024984) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 900822192269770806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 860288695306485802) (lf 16175177963) (lf 16175177963)) (node (lf 3162407) (lf 9002776801278559600660) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 9002812830075578630164) (lf 155653)) (node (lf 1564815) (lf 117653515862040) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 100062001102902) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399416036) (lf 122606955561002) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 900799099506311300) (lf 3359067) (lf 828760192534904882) (lf 900799099506311300)) (node (lf 1941645) (lf 1080981565829988376) (lf 1941645) (lf 1941645)) (node (lf 8929206034056095482002) (lf 981902379933450326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 127550328660028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187983) (lf 10939269144) (lf 129749620555836) (lf 1187983)) (node (lf 101716973740181) (lf 9298275991627431346204) (lf 101716973740181) (lf 101716973740181)) (node (lf 12839492374438441861148) (lf 747672311309844488) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599027) (lf 1062972121699680338) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054144109948558278664) (lf 113262784675918) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 67623924949035) (lf 102266258800686) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 1062926485121916940) (lf 16040927463) (lf 16040927463)) (node (lf 8658034801) (lf 828737104132898824) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3522871) (lf 81369766592532) (lf 1597579)) (node (lf 1400995) (lf 12080021528) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 13423296570) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 891817741525762098) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3195235) (lf 9003001997752602951730) (lf 13624254603)) (node (lf 1433745) (lf 10469310492) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151126) (lf 136353804124246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 6376063044) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 10940022812) (lf 1044946171204403274) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 12214255656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695256) (lf 1004411577682149384) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727329366077) (lf 1062972122370768988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 702640711002193936) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 927837187193028654) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282196222757368004648) (lf 122605479165972) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3318163) (lf 990866690986770440) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 828753595465138214) (lf 10000375941)) (node (lf 127005875298439) (lf 109963645501464) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 136352864600128) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 101161445589048) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940491) (lf 3539315) (lf 1044936275599589432) (lf 9731940491)) (node (lf 11289920815357093109778) (lf 100066027552796) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1549291054346977304) (lf 1135020364117311566) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9150697582724241866934) (lf 108858027212870) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836929063844724740) (lf 11678277678) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 136347495432232) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 1062924286098661384) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975708) (lf 7453115184498247565320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 79171280175120) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 8855274923874838855732) (lf 516143) (lf 516143)) (node (lf 8255283307) (lf 1062954525352886292) (lf 8255283307) (lf 8255283307)) (node (lf 3457297) (lf 9002677717688710758412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 1044926379995103270) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 119860189937688) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13826064528) (lf 119853210615872) (lf 13826064528) (lf 13826064528)) (node (lf 16443662547) (lf 1044936275599810616) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 3416479) (lf 9003074058645175894072) (lf 9731956871)) (node (lf 64325255864371) (lf 109961632546844) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 105012756471820) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 990902975072010314) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 1597504) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119897) (lf 117654187327528) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693637) (lf 105012756250636) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 747672310840082440) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 837755296490422296) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 12080382004) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 945860936248999974) (lf 15772246187) (lf 15772246187)) (node (lf 3408159) (lf 1044912086343778316) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 8117396136133673811988) (lf 155659)) (node (lf 2214830097) (lf 136347495235608) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 109963377377334) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3244381) (lf 909824986230259762) (lf 1138699)) (node (lf 61026049810471) (lf 1117012562409111576) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482261) (lf 131954818023520) (lf 16443482261) (lf 16443482261)) (node (lf 16443662517) (lf 134148203995196) (lf 16443662517) (lf 16443662517))) (node (node (lf 1187981) (lf 117658683621400) (lf 1098999263142838332) (lf 1187981)) (node (lf 101167217918100) (lf 95663954444328) (lf 101167217918100) (lf 101167217918100)) (node (lf 14832853149) (lf 860285394489851912) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 122610311200856) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107194376) (lf 119857706958938) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 102816351084699) (lf 95663954591790) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047)) (node (lf 8657969217) (lf 9002839845076273135624) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3473723) (lf 9002902902068126203924) (lf 1089541)) (node (lf 160535408967720) (lf 1080962874132037656) (lf 160535408967720) (lf 160535408967720)) (node (lf 12175256455500754599946) (lf 117660227125306) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 105015306551346) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 3228009) (lf 891813885987225656) (lf 13624369291)) (node (lf 16107552912) (lf 1134992876326158364) (lf 16107552912) (lf 16107552912)) (node (lf 118211661586583) (lf 136354072559706) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 127556167467076) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 98966985670696) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 1135007169977434152) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450662432) (lf 945860934235734024) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 114852675792889672658419772) (lf 1062977070374420584) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 79169132494864) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 9150548926545760272430) (lf 68723839311925) (lf 68723839311925)) (node (lf 136905372803301) (lf 1004413777510744084) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211529) (lf 909801897425715208) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 8707691956389057855526) (lf 4764803079)) (node (lf 1035927981061849222) (lf 1116994970222805016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879339913230) (lf 14630469696) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 122607895085112) (lf 2105585) (lf 2105585))) (node (node (lf 10537279629) (lf 3309941) (lf 909828285704781880) (lf 10537279629)) (node (lf 133603213615283) (lf 8855274910680699322396) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 9150666042126304673878) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 1044943978019749958) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 819754099167117364) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 13422559272) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892547) (lf 1099000913752653832) (lf 1892547) (lf 1892547)) (node (lf 1056887) (lf 6124985639985762959368) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 9664462864) (lf 121506840682637) (lf 121506840682637)) (node (lf 70922862567481) (lf 927840484519837748) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449960491) (lf 1099000914557960212) (lf 7449960491) (lf 7449960491)) (node (lf 3277077) (lf 8560036924712169029644) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 801734196187250730) (lf 13745036271623)) (node (lf 1342130966965370923) (lf 138551887888408) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16107765904) (lf 138546787385408) (lf 16107765904) (lf 16107765904)) (node (lf 16846315731) (lf 1098979471933562936) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 3408255) (lf 120952453627964) (lf 11745222791)) (node (lf 3557187605) (lf 113260167282716) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675210) (lf 12818571332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 1044957722653294666) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 1638563) (lf 14429642887) (lf 14429642887)) (node (lf 66524279021593) (lf 119853210615848) (lf 66524279021593) (lf 66524279021593)) (node (lf 827461) (lf 1004411577950584844) (lf 827461) (lf 827461)) (node (lf 2056383) (lf 9002758780282980319240) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 981870486713761816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 927840485727911988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 1004423674323501094) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522847) (lf 6789149498030877360148) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 81368424349716) (lf 1204357)) (node (lf 4362346521) (lf 963865983540641816) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 109963645550650) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 1098971775352168490) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3375457) (lf 1098976173398392882) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 138546787385368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134155184259220) (lf 117661569302606) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114405) (lf 122608834625604) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 131952334995480) (lf 990900775847247940) (lf 1204243)) (node (lf 134152566751380) (lf 109963242799144) (lf 134152566751380) (lf 134152566751380)) (node (lf 1826911) (lf 828737104602660872) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 129749620613208) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 810727101253746704) (lf 6107144219) (lf 6107144219)) (node (lf 855786745484361882) (lf 13423198254) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15503777959) (lf 860285395295158292) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 945830694041911304) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3244349) (lf 9003074038853966594068) (lf 1409392645)) (node (lf 1368103) (lf 100059853537304) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 138550948364346) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 1044957721042681906) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 15944059559947) (lf 3309933) (lf 1044936275599523896) (lf 15944059559947)) (node (lf 32439150206995) (lf 6862999529118679597084) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108007568553951382) (lf 16912449632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 129749620613188) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1335336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1080966172666970152) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 74773166751752) (lf 876647) (lf 876647)) (node (lf 139105067245789) (lf 1099008064269221996) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537319477261) (lf 98965710602256) (lf 33537319477261) (lf 33537319477261)) (node (lf 11658900736126696767540) (lf 900819993112264756) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9150666052579048063176) (lf 105013293285396) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178765) (lf 1044909887320686600) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79187223900077411688054791) (lf 3162439) (lf 1044926379994873894) (lf 79187223900077411688054791)) (node (lf 7046766631) (lf 117653516058648) (lf 7046766631) (lf 7046766631)) (node (lf 16040714439) (lf 16912449600) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 1004418177973239864) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 3424633) (lf 1044936275599753272) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 10469507100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626072694859) (lf 1117012562409160794) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950943288) (lf 1062958370959122502) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147990677) (lf 12215148598) (lf 12147990677) (lf 12147990677)) (node (lf 31339772715033) (lf 13825065000) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990819) (lf 1004393985764278284) (lf 1990819) (lf 1990819)) (node (lf 974959) (lf 666607516205088776) (lf 974959) (lf 974959))) (node (node (lf 990879889489084564) (lf 963849491537641488) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 1135006070465888308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 860288695038050342) (lf 16040960235) (lf 16040960235)) (node (lf 3473689) (lf 828739301277106188) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 828755795830571050) (lf 22541666230281)) (node (lf 11745452171) (lf 786456) (lf 11745452171) (lf 11745452171)) (node (lf 12470404365078690807826) (lf 13826064462) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007157) (lf 14965833788) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 734172510832263184) (lf 108857557303356) (lf 1187857)) (node (lf 3825639445) (lf 131951865233436) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956382669815962) (lf 127556167467103) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 1099000918181838922) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 48929945346057) (lf 14362632278) (lf 48929945346057) (lf 48929945346057)) (node (lf 136351858475188) (lf 138546787385384) (lf 136351858475188) (lf 136351858475188)) (node (lf 134156258181349) (lf 105012756414476) (lf 134156258181349) (lf 134156258181349)) (node (lf 1958111) (lf 6789203534629336137736) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 1134992876326060056) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 1135006070466150452) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441399517284) (lf 1098969576328912934) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260709) (lf 9002758786880050085908) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1044916484390223892) (lf 1204359)) (node (lf 6510092321) (lf 819754091852234776) (lf 6510092321) (lf 6510092321)) (node (lf 13490512009) (lf 102261024358458) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 122607492366386) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3490145) (lf 1098976173398458418) (lf 5033517067)) (node (lf 11745419407) (lf 810733698323644444) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254343) (lf 138552290541646) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 115461539381316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422773267) (lf 810737553593761820) (lf 134148203937860) (lf 3422773267)) (node (lf 31339772698647) (lf 1135006070465789992) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 74773166587912) (lf 778319) (lf 778319)) (node (lf 68727732019261) (lf 134155384815704) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389979) (lf 981863889643962384) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 117659421818926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642281) (lf 105013293056020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3219847) (lf 1062924286098374664) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 801731997163995174) (lf 4630683653)) (node (lf 10847144912192706764806) (lf 1080963973643681816) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 981897982089117834) (lf 1638464) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974511) (lf 1098976173398679602) (lf 1974511) (lf 1974511))) (node (node (lf 1206980094371930122) (lf 3457393) (lf 909828284765208632) (lf 1206980094371930122)) (node (lf 63225878437907) (lf 810733701276532764) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348761) (lf 963883576398102606) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 909835982755938374) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 13087014952) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 113254932676648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13060808272824844976194) (lf 1044940126038065160) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 141304224653533) (lf 6124949611188743929864) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 837748699823554576) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 837768491032854580) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465800) (lf 1004423673115541524) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326221) (lf 9003056017858387312648) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 1044926379994939430) (lf 13355786375)) (node (lf 3825541129) (lf 138546787123224) (lf 3825541129) (lf 3825541129)) (node (lf 16174932169) (lf 117654187327552) (lf 16174932169) (lf 16174932169)) (node (lf 7718199347) (lf 122607895248952) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239495) (lf 3187075) (lf 8707854095871248138296) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 1080949679992602652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 1135043453861691488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955257345633878072) (lf 945866978798223434) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1677910035) (lf 1080966176089964602) (lf 1677910035) (lf 1677910035)) (node (lf 35737953542169) (lf 16107044904) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852597349) (lf 828739303625916428) (lf 7852597349) (lf 7852597349)) (node (lf 2105595) (lf 6789149491433807593480) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 1116971880478933008) (lf 270363) (lf 270363)) (node (lf 614467) (lf 1080973873812209716) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 91265841004582) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 8560117989505461846028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061028098481635332) (lf 3178841) (lf 1044928579018129450) (lf 9740061028098481635332)) (node (lf 15771984011) (lf 963883575726948376) (lf 15771984011) (lf 15771984011)) (node (lf 16309215443) (lf 16107765872) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681396) (lf 12818513980) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1224996691971784716) (lf 107212048171024) (lf 1098989367538040892) (lf 1224996691971784716)) (node (lf 7852236853) (lf 1080949679992864796) (lf 7852236853) (lf 7852236853)) (node (lf 68725718605853) (lf 1004379691844468744) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1044950575089516626) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945329673) (lf 16107462768) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 98967723868206) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 1004423672578670604) (lf 7047274535) (lf 7047274535)) (node (lf 8658067577) (lf 828737102253850632) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 4295295000) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 102266795671606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 828755796300333098) (lf 16980484331) (lf 16980484331)) (node (lf 3309863) (lf 6789203541226405904404) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 828743699323617300) (lf 548869)) (node (lf 8191210140627507527822) (lf 119852807553048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 1080963973643763766) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 891817740988891178) (lf 1957999) (lf 1957999))) (node (node (lf 109960357789828) (lf 3391835) (lf 8560118010396182773810) (lf 109960357789828)) (node (lf 15839084684) (lf 1117010363385823256) (lf 15839084684) (lf 15839084684)) (node (lf 16443482323) (lf 117661166731350) (lf 16443482323) (lf 16443482323)) (node (lf 16712114419) (lf 127556167467068) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731940489) (lf 1335320) (lf 134148203937852) (lf 9731940489)) (node (lf 134702591025331) (lf 810743593928343592) (lf 134702591025331) (lf 134702591025331)) (node (lf 1567320846287716380) (lf 1004393985495842824) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599019) (lf 1098993770618060882) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210772) (lf 981902377450422358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665770) (lf 109962840244270) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577798375) (lf 1098983321835044876) (lf 16577798375) (lf 16577798375)) (node (lf 8658034785) (lf 8117396129536604045320) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 3359035) (lf 1044916484390289428) (lf 1335443)) (node (lf 1466531) (lf 963869282075574296) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 963880283903017018) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 1004411580500721714) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 3309923) (lf 9003056040948131495986) (lf 11476787339)) (node (lf 1974447) (lf 981870486713860124) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215052822) (lf 138552827412566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147507) (lf 14965997636) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 89620667432988) (lf 1062977062656868440) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 927841584031383592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12986944728738600517664) (lf 909832137216704520) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68727329235005) (lf 1099000919389798492) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 900805697044971536) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 9150512897748741242926) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803303) (lf 891794096455729172) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326211) (lf 1044909887320522760) (lf 3326211) (lf 3326211)))) (node (node (node (lf 81373256810629) (lf 3547567) (lf 828753596807315494) (lf 81373256810629)) (node (lf 819750800901554310) (lf 12482723864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028197556295) (lf 138551887888448) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974509) (lf 122607895019576) (lf 1974509) (lf 1974509))) (node (node (lf 10537246859) (lf 3178869) (lf 1062950674377506872) (lf 10537246859)) (node (lf 102816619602099) (lf 837755296893321244) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248486510616) (lf 9150566962934502342742) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2039929) (lf 122608834773062) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 13087653934) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 138546787123240) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876131) (lf 1062972116733624328) (lf 1876131) (lf 1876131)) (node (lf 1153060609606910172) (lf 630578720528236552) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572230797) (lf 13422952464) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 9297996781644673400884) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 1062930883168428052) (lf 7315742795) (lf 7315742795)) (node (lf 3490065) (lf 6789149493632830849036) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 8560280133385698639910) (lf 13356032135)) (node (lf 1400875) (lf 13422559256) (lf 1400875) (lf 1400875)) (node (lf 131955221397648) (lf 1135026961187029056) (lf 131955221397648) (lf 131955221397648)) (node (lf 16443662515) (lf 1044957721445335096) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 3539325) (lf 111055641018428) (lf 13892722831)) (node (lf 4094074931) (lf 1080973872201596956) (lf 4094074931) (lf 4094074931)) (node (lf 138003542139035) (lf 122605479125012) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283577) (lf 1004423676739420234) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 10939531328) (lf 12282159251) (lf 12282159251)) (node (lf 35737953443865) (lf 1080981565829988392) (lf 35737953443865) (lf 35737953443865)) (node (lf 893029) (lf 76972189843468) (lf 893029) (lf 893029)) (node (lf 2056439) (lf 8117315064743311228936) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 85766202163224) (lf 221199) (lf 221199)) (node (lf 178127595151426) (lf 131953475846196) (lf 178127595151426) (lf 178127595151426)) (node (lf 9224444023324234301610) (lf 1004418176765280294) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440927) (lf 1044912086343942156) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 9518817189505810874372) (lf 3522863) (lf 8560117993903508357140) (lf 9518817189505810874372)) (node (lf 4362346525) (lf 138546786926616) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 117659958689846) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 1044940128319766570) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 3277149) (lf 97862440943666) (lf 1006739467)) (node (lf 61026049810447) (lf 1135026961187029016) (lf 61026049810447) (lf 61026049810447)) (node (lf 16376365266) (lf 136352864600160) (lf 16376365266) (lf 16376365266)) (node (lf 139104933028069) (lf 134155384815676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715081) (lf 117660831105048) (lf 1062977062656868412) (lf 10805715081)) (node (lf 134152768102578) (lf 819754091852234792) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053766813) (lf 1004400582565707784) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 127556167467096) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 131954482479200) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1080959575597252654) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 1004393986301149204) (lf 16040911015) (lf 16040911015)) (node (lf 8657838145) (lf 74771354583048) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3506491) (lf 1062930883168370708) (lf 872488965)) (node (lf 160535408869380) (lf 1116991671687872536) (lf 160535408869380) (lf 160535408869380)) (node (lf 12175328513094792527882) (lf 12483035194) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662171752) (lf 122607492595762) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624500363) (lf 3309929) (lf 945857082320977976) (lf 13624500363)) (node (lf 1466419) (lf 783712101364776988) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 138553095848026) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 127550328922180) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013756563) (lf 100066497314856) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 102258876825640) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 945830694914506760) (lf 843877) (lf 843877)) (node (lf 114852675792889672658288700) (lf 1099005865245966440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 9664004112) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 1116988373153349678) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506789388489) (lf 945860935041040404) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260681) (lf 8560199052099731406856) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 9002839861568947552294) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 1135009369000722456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 786496) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 1004411580903374904) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 3342709) (lf 8560199078488010473528) (lf 10537246853)) (node (lf 102816619585683) (lf 9150422815860589019164) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978131) (lf 9298239994716249522262) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528305946681) (lf 1044943972181205062) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147925139) (lf 837768497676632116) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558569) (lf 131954818023464) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892515) (lf 860268902083624972) (lf 1892515) (lf 1892515)) (node (lf 1056879) (lf 6567707497755597504520) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 131951059927056) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 98962489475124) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266891) (lf 1004396186532397094) (lf 8255266891) (lf 8255266891)) (node (lf 3293461) (lf 765688906493804556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293831) (lf 3539279) (lf 9002812842170206535722) (lf 22541129293831)) (node (lf 1342130966160039946) (lf 13825064984) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1728595) (lf 1117024657037197376) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1099000916973879352) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 3506559) (lf 127550328700988) (lf 13892706439)) (node (lf 7852171315) (lf 117658213859356) (lf 7852171315) (lf 7852171315)) (node (lf 8191345281055680184474) (lf 122609640030271) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 1062972121162809418) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 1638595) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297269) (lf 1135026961187029032) (lf 136901614297269) (lf 136901614297269)) (node (lf 15906709733) (lf 945860934504169484) (lf 15906709733) (lf 15906709733)) (node (lf 2023663) (lf 6789167505832317108232) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 85768349646872) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 963869282746941492) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 1044957720237375526) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178789) (lf 747678906030800916) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 891794094777925652) (lf 1335429)) (node (lf 6509830169) (lf 95663954444312) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 12482773050) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 1099000916034355242) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885804043) (lf 3408225) (lf 97862441009202) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 1117024657037197336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376365204) (lf 119860592590926) (lf 16376365204) (lf 16376365204)) (node (lf 136905641205941) (lf 111063492804676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 131954482479128) (lf 120952453791812) (lf 3422724115)) (node (lf 134152768102548) (lf 12080021544) (lf 134152768102548) (lf 134152768102548)) (node (lf 794719) (lf 105012487749640) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 129757338239064) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 79169132363792) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078634) (lf 109962840506414) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266164902) (lf 1004400583371014164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304157634800) (lf 74772696760328) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 106501) (lf 3277117) (lf 6789167522324991524902) (lf 106501)) (node (lf 30239724216359) (lf 109963377033240) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 1135009369001033786) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192107241) (lf 1062972119552196658) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 1062950674377441336) (lf 9887580933094851559428)) (node (lf 63225878454323) (lf 810733699129049116) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553853078) (lf 136355548954736) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 134153237332036) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 548904) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 1135009369000722472) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 122604674023432) (lf 942183) (lf 942183)) (node (lf 139105067180253) (lf 1099008059235991647) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 7896017190651223769104) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900736126696767516) (lf 100067638165556) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1117024664621465828) (lf 81370236518420) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195149) (lf 1062924286098604040) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 1098969576328626214) (lf 9597689991)) (node (lf 31338833174537) (lf 6442975256) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165199) (lf 113256140750912) (lf 13893165199) (lf 13893165199)) (node (lf 7986896979) (lf 101160975851576) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 3449251) (lf 1062950674377670712) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 927827290380304412) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033349713947) (lf 9298239996915272777818) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950812216) (lf 1062972120894373958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925125) (lf 100066497658934) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136297) (lf 14362001448) (lf 66524279136297) (lf 66524279136297)) (node (lf 8929278100447367282850) (lf 860285394758287372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 909407) (lf 8559955857719852957704) (lf 909407) (lf 909407))) (node (node (lf 990879889489084556) (lf 9150548910053085855760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 13423247412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 1004403883113906214) (lf 16846266603) (lf 16846266603)) (node (lf 3490073) (lf 828739301813977100) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79790579942186610048679940) (lf 3342675) (lf 8560118005998136262698) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 16107044888) (lf 15772016811) (lf 15772016811)) (node (lf 12470512451469747699730) (lf 14362935382) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329415221) (lf 122608834625596) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 990900775847247932) (lf 9346855575561)) (node (lf 7852204085) (lf 136349911810076) (lf 7852204085) (lf 7852204085)) (node (lf 1810525) (lf 134155384815679) (lf 1810525) (lf 1810525)) (node (lf 1153058410180968632) (lf 115455096979538) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 31338296188949) (lf 14362894422) (lf 31338296188949) (lf 31338296188949)) (node (lf 136351858475188) (lf 1117024657037197352) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892455) (lf 76972190007308) (lf 1892455) (lf 1892455)) (node (lf 1958079) (lf 801715504489578504) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 98959536488472) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 9298239976024551850036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868452) (lf 1099000915765919782) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309861) (lf 6789167512429386874900) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1062930883168141332) (lf 1597575)) (node (lf 10805813393) (lf 837768490630152216) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147913) (lf 1080966172667019322) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 105015306387506) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 3514795) (lf 9002902918560800620594) (lf 9597722763)) (node (lf 16040452263) (lf 837755296490520604) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 119861129461846) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 115455096930372) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570256915) (lf 819744752848519196) (lf 1062977062656868420) (lf 5570256915)) (node (lf 65424767508519) (lf 837769590141796392) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827035) (lf 122604673859592) (lf 1827035) (lf 1827035)) (node (lf 70926889558077) (lf 1044956066809110620) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537361555) (lf 79171279847440) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 11677728814) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196226605860044900) (lf 122605479100436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227907) (lf 1098953083654209544) (lf 3227907) (lf 3227907)))) (node (node (node (lf 565253) (lf 3440961) (lf 801731997700866086) (lf 565253)) (node (lf 100617059360903) (lf 1116992771199516696) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 117661166649408) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177961) (lf 1099000916571226162) (lf 16175177961) (lf 16175177961))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 945857082321043512) (lf 1206980094170578948)) (node (lf 11289668611578937106450) (lf 8855247889082935050268) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 66526426882073) (lf 9150548944137946316878) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 1004413780866187334) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 131952334995496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 117653516058664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 1044909887320743944) (lf 1892581) (lf 1892581)) (node (lf 139104664527069) (lf 6789032397843495747592) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280084) (lf 900822189719633936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 900822192135553076) (lf 532543) (lf 532543)) (node (lf 1117024664621449416) (lf 1044940126843371540) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375377) (lf 6789068428839538032652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 1062940778772856870) (lf 11208351879)) (node (lf 7046897705) (lf 1638424) (lf 7046897705) (lf 7046897705)) (node (lf 13893181585) (lf 1080981565829988416) (lf 13893181585) (lf 13893181585)) (node (lf 111830139851395719213236274) (lf 990893079467360312) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5301723143) (lf 3219847) (lf 9003002001051137835064) (lf 5301723143)) (node (lf 1482805) (lf 1116978477548437532) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 9298276037806919712880) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 1004418179181199434) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 1116994973108994106) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023605) (lf 16643981352) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258181) (lf 1004403881369075724) (lf 7047258181) (lf 7047258181)) (node (lf 2105591) (lf 747672308961034248) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 85764591550488) (lf 270359) (lf 270359)) (node (lf 680003) (lf 1135017069340753972) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 122606687125542) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 76970377838604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110510650499207) (lf 3211609) (lf 1098971775351881770) (lf 110510650499207)) (node (lf 8633913991695749628042) (lf 113256140750872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134419) (lf 16644636792) (lf 14430134419) (lf 14430134419)) (node (lf 13724918087124272316468) (lf 14965997628) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971784712) (lf 89620666875928) (lf 1044950569250865212) (lf 1224996691971784712)) (node (lf 64325524299797) (lf 1134992876326617116) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057693) (lf 860268901815189512) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 1044950569250971730) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846101) (lf 16644333688) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064487979) (lf 810743596881182766) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449927751) (lf 1044940126306500620) (lf 7449927751) (lf 7449927751)) (node (lf 8658067569) (lf 828737102790721544) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 13422100504) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 9297996782744185028662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 93464864194602) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424553) (lf 801722101559345172) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p32186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ce292ac193037d494e2b785baa4a3084445081bf0fc3211c3f0524f8e160e5a296c5170a5918562c585ba8c2718543098556a49b226446ac8d711a9492e925924d13fa0d4c4fc524d86d60d64590524b86da0d5c1b48a34a493162c2db524780b648f6021808087db0f6401e814524120fb2595cb2b247949160d080c703a1490e3c986010e85490629086bf080e12da91fc3e30bca155a1ccc3c70731302602d8080900f20e44034b2b98120d9c1a88b2a98132d141aa8c08a47b28fc506834f14b548ee00c801f010148e69189232a46f0074040523583560e6a919c05b049948c62c9858f0ef148be1398396a45b1c2c1cc4c3398a62bdc1d08c32a45717248d04a37946e0d3c52847b191261ec28aec2230b160922404d15d101148a606b829687370f1c1cd5227878e1c2c1cd52258346075a911c55f0b49488630f861b0aad487e24d84c6a43b024c138521b8846115420c5219897e12f4647513d8abe0fb25e9d1590f692eee89e921917a62ecc1b58bba97a70d441ac8bd2a43344f45178a1d06a6288290bc7670eba1bd2655ccab197213e465852158efe1cba8a9c3dd0ba6454c908521380720fba908c09d04e10fbe2b283eea32315942e483d9012600e48c8485191262142907c11900760c048bd917302891f3e44987cea41b192431d8778a4170db433f520990a61f4641c87d0a28316548a052078ade162c8ed52058c1e0f1406b8294a4071e0c1e952018a2e1e2c295474b819a031c3a5805f005547fe2b18031233547f62b385c90126467c8fdc26f23f345643f751f7a3b61e443bc51f587c2148c2908418a3e71b8c3758778a3e30274137481191ba20428f7c25d04a64112891c56b0ace448a8f6c5570d0a18128f5c13309090c961e18324a3d3156442551bf877e46fa1f5c03307d5479e1f0806101e21062125c22300ce0a7c12551e5865245028e5c0a5087947061df878b2382472c8f1c83b23c323ac40451df91ca1f6a8dec6ad237947763c585170c1a1134319915d10d1476e38387050aad4766111824aa3af029421f5141844645028eac5710d2216da8e9c5710dd216da8e8c7090a1e1d1a8e7c19509b947363078632a397183c11b8296a393029422051c78e1a120427851c58a2e08748df852b2387210c44ec89f113947061e1834f237f08741eb51bd878608dc307829703d60c9a8ddc703033a0e228dcc3c70e26184c3bc51b78a3e0f1c38a8778a36b16ac37651b38d221d120edc67102660b620ecc1d903de076a8d0c53d234217d28d8c117028d46be1b38355180546b62b08230a357160c02983fca347094c8c5c22f0f5b01ec37bc7f10ab3237c3d6410f8ab2043c86a85712182436401f918b23451bce37b875f0de546a645987f2a34f06cc0ac51a584c208ba8c9c7230be91e9642a8848821f43048c9810f21b215641f388510f4a1fdc8d1d19b21610f9e1ec83e6a34322c446e88a2a33f00dc119519d8b8e17c28cdc2fd046546661ec83eea32f17242f851958e4a17ca8c9c03f2181402e1f585f51cb32134459c8d1116520068b190cc8f370bf42a2c7250d01043e8c5879b218200fc2ac85470a7e396472e8233045e095413090471f0a016c125829d021e402c17d90b0821f151c2a280430056458408780808f37430401f83d90ab20fac2b990d7011a006c860803f0ab2151c29f884910a21e6c3d288010fee08bc12a904704960a64144915520e9462e3fb87a510a2430401f918a8f431e844658680a32309c4400879b231f21241f7518d8d8605bc19f4085822202128c5c3d90ab20fba42fc85f11ba21228c4c62508cd461e0dc80bea30b00e48c1c56d045d46060848082a2ff15a401e83eea2fb04640a3517b8ad60c0411951798d8605bc25a517787be194c08c84788f8303642fa85f10efe1cbc07f88e311ca1f028bac14722e71fd43e6c8b90f99221e0f6888711ca1f928b8c85f11ba1ed28b7c6df0dca1de28b6c1b9018145ae0b186ab03161b6c8b4c7d7113e2362045c70909e1022604580110111458e1f191628bef162c1978063049917ce2fb85310be5459e8b08158a2cb171c2fa51638bca02bc21f5161824a048c103512b8a46188422d474b838607240638207024644aa3a4c7490eba1d2a895c22301a200ac0e181c9225544ee11383092275216e449885aa2a34544400515f8eb618cc474915d91d622ea8adc8dd10bd21563cd8854a2b3237440051578e5217d28aac5c904dd21d63d08874800f001c00088ab8af60fea3cec79d115520563d0881490af1e7442b5153885e21964328804a2a32374458514f8efe18ca8a6c64b0b7121963d288648ff723743fd48139026200e4688802a297226c3e2c8bf0f8945260b4816d0055451e0b581670055451638481a509e1450e06b80fea283019c12643d5877e0f5289fc305024e0b6289ed13d227e0d941a68a34a27f44f4604834b14b544f61af834706ba28fa89dc1270cce0b6289cc1f103ee075a652ca79196612f465251378342069422051358eca1d8c0e281cb040d44ce0f981f903ad44be1948374a25b088c2a582d1049d3f8e897913322593f467e882ef1fc544ce17b82e1212944c63b2875d04f20e6a897c2f3225d44b6896912f85fa0b9c844512da1060bbc85c512b80c6081a1f4c3d907d13cee018803b006e3cea894c21d07a5) (ReplayFast.packedGroup 6 0x4bae89b845aa5d3210c44e852ca5cf00e405f52e58bc609fa971c71307354b8606b860f23e14ac61d792b0a5bf035c07e52dd8ede0a8a96dc4ff0f0214aa96cc89b117a1f1444a91e101ae183c8e688e904b603fa95cc3af25714b5e37f838a8f6f02fc2d2879d0f6d4b5610e9278a5a74a4431852d18a5a49ac0c552bb8f1a4aea3e1c7d30f854b3e3fc8852a59b47843df52cb84ee179a964d14706814b1e070844ca573083c95c52c58e2a13d2065c191037d031606580c500554b0e06b92bea583011406852bf87aa4a7407e52bd8c1e4aee95088e7a52618c23f0c7e111cd4ae627f9278a56f067426e52b580b6476293fd27f0a554ace2c591d8a5631e0c1ea52af834a13ca956c60d08954aae37e84dca55349cc953d1a90be94a968f08294a54706bc38a84f28c6b1dbc25b462f8c6a1d3c31752a1841e4a7e3c683d4a53b1f1c421529b8f1e0f5294cc89d101949e63c79278a52f22f431952958e1213ca949c84511854a46945852c8faf1f5c421528f8c1a18ca946c52b25172274460528982220222943c611052d4a162c59232a50721d442752818dfa136a93fc73124fb22e444b527ba40249a68a580fe87a749a41e9527987aa49a64219263913a14aa91cc8510fd148be3d38894a453015c02c8206a40f15bc2db520383da22928f8c0fd0c621f2446151ed803602028e7c56924bd47162b79248a37b19d424b51b5880212da8d9c0d901fd468e0b786c322f211f41a1813305b5466e41888a0a32704cc33882da8e9701143a5518f8ad2463a8bdc57323d9402e1ec900aa2db088c934516b844648e28a9c3572379450e01891a2a27b12fc8b55129806a45b23cdc56b0f352cae2b1919291e30efc8e248ef878e498a476c033227923ae04e915291d30f1491448e5879648ba471d24b1655237e111920691bb0efc90143ef87b20fba1f5c3d907d5235e2e991f091a314648e748ab87b622aa465c03b22f523162b5919a917f1ad48da489f8f2246ca1ebc3bf07ad0a561e2829488670f7421948938432450a295c5170a550fde1ed83f687fb0f6c1fe432787860c9a14bc3c5052d0a461e28290885f0f74217432387860c8a1c3c3c1070d0a4e1e2829291130efc89443d3877e0f4a1e8c3bf07a10f3e1df83ce908f00f41f4447787be11da1fcc3db07f10fee1ed83fa87ff0f6c1ff447387be11ca23ac3df08e9136628c84d889bb146426e444b8a3a112a3f1c8470fc5211642388449063211c4184825908e2092407c847101d1f2642387c883db227c0f647df913e1f7a436c89f10d920e644f88888f8f227c3e347d7913e1f5a007c839001d1fe641c87f88f7b20e43de47b390721eca3d1c8930f45220e44988828f77224c3dd4055917e015245ec8bf117921ae45f886a901722fc405487991ae21e245cc8e511c520a647288289037239440d48a391d6228a3d3c8eb0f4d2216475888490d323ac434482791d6209a40ec8eb103922a645c88ca911f22e444748819172220241bc8b9106d2236468888c906b234441a47b991a21ee243fc8df10fd1fb646e87ec8f3323743cc487191ba21c23adc8f10eb5229e476875a914b23bc3ad48a391d21d6a32fc8c50cbd14f6452853c8fdb228c29e47eb915214f23f4c8a70a7907b63f581ec8fcf1fa40f647e38fda07b23d4c7e703d91e9e3f181ec80ab1ea402a400f8f4e003a3d1c7a3001d1e7e3cf800e8f331e6400747db8422145c295889711ca1f6c0c981bf11c61bfc397889511d6209c1788388a4ef158c8cd438987820e221c5c3c10715136e28c84da894b146c25244a98a3612a2253c51b094d113628e844c885b0f74216443187ba10c2215c3dd085511e61ef84788a53145c29445258a2e1492293c5170a4d44c610e9130a49f0f1c927408b8a3e022a919c223246548fe112923ea45b0f1c91651e58b2a4792900c21b240149d63c791bea423174c90851cb87c6472a8f5c67123d547261f191c8a2ff0f648bf52738ace467a8ddc3c12375475e1f191d6a3570f6c8d551c78a3e471a8a2c50f22890a8e1e582a288b7148c22d44ed8a3e13b2221c3e3088510f61f1843c88770f8c21d513f844e44fa19ec3c906790d061e4834086870f241a1439d878e0e721cbc3c7072d0e561e38394849b088c126424984460922127c223049d0b5611382d485b3089c16c448587ca1212123c223048d105e1f084168973148425c44b78a4212da25ac52109690cee1e4833a867f0f2419f42dd844e0b7216bc22705ad0b6e11382da84ff089413f441987c2106220ac3e1082910461f0841088270f84209443f87c610fa220c3e3088112c629084b08967148425944f58a3e13d2278c51f09e113be28f84ee89e7147c279513787c644da92bc3e124ad45e6290917883b7089c0ed518d879246322fbc2230bed49c6021923702b149be2b886a2a4db061c935c8990fa7235c3e95269a28209342c584228497165412547e58fca07b2933d2092331499608c83ec8fff235c3ff487b913e21ea410c8d71041498e1398394a4c3068c0e8525f8cfe466492ec8511199496e3e788cc8bff17e42ff8556a4b3016c0338422a4af019c2ca841881db089c385870505b903a607680e9005515362a6801f23b144c628b878f0a512c8e0d59130946f495c51b89ff06a22c8a51bc367146d495e5288c0106aa)) (q (ReplayFast.packedGroup 6 0x13401f83c9079650dc7748249078e0f2c2a485770576383c051827ea86f5004766804d007e500476683c907960924a1b885d0ff208cc1738e86a86f15242bb91d7088a0feaa19c09301750af615e9433286b4eb468d5433a866350e9d68d42a86750b4a194d27a75a349aa19c03f285e21544249198a86350b41ec942b0a7a215ca17d40107920f2c1238249275a012400d85491a42349c21f8445115550b601f83d92856171c9f682b3285350a43f4542ba8020f241e585770af6093c02d8d20a8474eb469042b3878e0f2415b82b317f90af61309422857717241ec83c7079202748cc88490fda1e6415e82bb17f9508ea00942327463a42a14c8512331509e3fb885107d5508e2bd804d0062508c11787ef0fee1fc442a87b10f3a0ff403e85a5097e3a8aa12c031273d508e018942187b64e7c476541f878e0f2ca0ec5e5015e09faa0dc03105de46b2a0cd2ed0b45505e2e487eca82b503c650813114e1504e2e9842ea8230b7c1b8540f8932329425d84bf14e950362a4843ea7bb157417893dca81721d442c54098ac24bbc8d65407897e13044ea49d793ae268425e89dca80b1d941e487732809156603e85590fe208baa02c37906e21a6437653c9822e0bb49e45189888a03d48c453dd8caa4f72a01c49b07ed50061e483cb27ff1654033824ea7fb0f241e5915ca7f716cc37653f98bb247226edc567046646a48b24d8d9b1a376a9fbc08327eb006c0684d8d807e15b46c682df27d54fce0c0807ca7e302543fb87bb017d4fbe2b093ed807e4fae9878232a7d315ec1fb53e789be47229f2c05d082d4f8e04e85d308614f8604a80bea7bf1ba41bc53dd8d9619fa9edc3a9182d4f661e383c927af04cc33882dca7ab176430247a18f421fd29e9cab70175204e001800504e2204c162520ba4e61fcc45985670be1205e1e593b486af195408b83570586205c40887cf118e482c0a2435786aa0d5c0a2925b0cfd4f4633382d6978f0e845e353cfa5f202fa9e6c093017d2b062e4921c956f1ee43f94ab5956e2ad41d18ac0a7971b2c5f453c9828a45cc8d653b38af601341fe53b180764ebe0a291730461483e2bd92229be700fc1f44de58b12105a6eac65d024211da6e8c17f028936361e383c91baa4ecc6e882d703b64d249d786671bca36345d98b0f1be6483c1b393b0a78f22a43fa53b387924ecc6ea83c9176d4f169db83729bab0f241b88dd4a78715ac32a93c18cfe233e46787f904654efe07a9310a77b0f2c08893b58c960ab26ead3b51baa4eee9dd834f06aa28829ddc9f706a22c4a9dcc3c906e14ede3b287730dd94ed69d78dd107924ece17093b186e237529d7c3c707920b5c9a486671b1a0c046f953ad87920f2c9d5c05b048d4ea63078630982b30545e483a3177d30561d383ad18294e9e40e883aa74b1e3495fc219257d4e8e01f93a187ce4e7e967822ea5e719bc979539d8dfe1cc299bc03b04554b6e2cc93370845498e93188a488970384225527d89f21bf43c0821125b60ec493e539b806209742b582f7273301f437b8230a72f012c019807d23d20fa29cac217030e1f4c44c852ca7271e4434886f0a723038c072802aa71f4a741eb538d83264e2e37f8388a7131b041a153138f0213e429546b184364c4a193c21b0a5905963588165064d4e1e410882a914f20a445353859132226c46a88bd0db61d543154cd1898212f466853838c1a18c23eec8bd0fb94e0626084bb0962298a9bfca6724334864643528f8b3a4a3a9bec16f09714dee27c89f4a6f3085c0c55377a6ea32242608a62a6eb12ec25e8a6aa6e71aac36b5371833e0742098c4c1194904b6098812d040d4dbe23d84b0a6db29ec27f89eaa6d7116c231536982aa07429b3c4210b79303e0b08163181d4b463c3821709824b429b2c3c70346081a983c1a3073544b68969306a4bb497433d534182ca4d029b1c2df26923f8a9b0c82910794ca69949198a6bf478c14a529b843a4a6a95bc703256d4c068f0883b07ad16fe45193008b7b16f429f85bea6bb452c07e530d83464c329adc273073547c63c5821b23e14c1698280fca6b3086c28b80ff0f7e1f143d3889b02e614b29abc47b096948be28b84bd02c648bc29647a98f521f4c0c153558ae61a8a9a9c04b04794d4610892daa66b4cd40df534f996613fc57b486b90d6226a9a6c235055e0d0a9a5c2b123754d160b29344a693049c16a534782de12da93ed27d0e5d4d1628d83c10d620ac419288250eb52e9e06c80d7174d49fe3c0927ea68707ac07f53418d620c9299fc8950a554cf600e8158a67706a410353398fbe06fa99bc06b01fd4cd63ef882e8fb713fc3ed533388f645e2998c0bb265f1ef4429532d84e2012c995c7a31009032e09d80caa6531694993c79d10954c96389827b07354c8e021922900554c869148080a63f1f4c41f83d6a63b164420b531b90f2226298cc261117a18ba98bd29d24e94c56109807501fd4c4e06c80fca6231894156530fa59e46628f8c60d01b247c2986c273244d4b5e0c992d6a617067c0d0802aa5af0ea496b5309834a075a983c33505b14c163e287e6a60708d41a05301917618c297fc19f029a075297ec52d24d6063297dc75f0ece1d1a97cc7bd116d4bde30091d0a5eb1aec3bc444b8c22112a979c66b0ef14bc63088294a5df1694976c79d0fe1) (ReplayFast.packedGroup 6 0xb7c18093d09b1b0a147598e7100764f6474e83c7079208cc3fb87f50f9e22a42a28eb70cce0b7400a802122fa06cc06845458ca61512467c24f078e0f2489d93bb2692193c16f8305119e35947248251045a1fd44548e711d6e0a143cd8eb2919f0f241e3934905be00fc46783c9078e4d2418282df055e36bc6c68dc51c861b3c73e4dc5807e4c3c4624d8d807e093c15e8d8c9b5f0f2401f83c726920b7c1278daf057b094415e4daf87920f1c9a4830505be4eec32782af0cfe36326c8c24f078e0f2412a924b007e36446d793489b23492c7098d4f007e093c12a83c7079236446e5866705ae36be16f8f349b234f646d7803f07b2093c2be83c707920f2c32993bf05be0b5416b80210aa209fc6c8918f0fda17241428dc49c27492c70993bf807e093c12a8f35a61e46b2042c015003a0212783c01500423bc608680d09c27492c01f824f0afa09549ec83c707920f2c16f830105aa0b5c08a80210c9e1544333827f1b0e384c783822f07b21fbc43887ed08f217242e984cb1e6a4fe4778524b855e0f1c1e4924b05be4d249e883011b41492e9ec8e9d07be3594127857d04aa0f1c1e483cb24960b549a482d7022a00846d0864f0aa200ec13f91ad1c021fbc43887ed08f217242e984cb1d664fe474b524b849e0954925822ca30301048c0524b9aca492c1428eb2a497093c12a857d0fe21e743fa88a91aca492c2d08625021a3ba2925c3c9277e3adc183924b1c914efe9ec8e9d0ca61e6c73852ef8b922caa911c4cd0861483e0dc93cca35346a42f84ee987960ab2707c5c90b8e383ca0f8ee8a3834704019802f1ac9470668d803919f13b362bd85a29d5b4be48b24e91900a1eec9e64e3381c2470270cc3c906f1376e3948dda9b1b0f24735913b1c31093e6c693fd049d35fe2a8827e9a4f04641e383c927b20b743338f069a1b024c04a8e01283e3a5a2edc033233247a403d43758d9a483a127c24f056715842b68eac849f36346bf824f275a50047668ead1a7a013401f83c90796091c124943f003615242bb8e33078e0f2c13f8e0f04663a1c3f7837f22b2215490883fb1dd2111421f424f9b1a0dd41598d7f049e176a684c5490c09093e6c68d090d8e0f241e593ad049215dc1278d0d04c21a646a44d0d807e3432127c3cb1b1a0f24124853f275a3adc68d869304c2093a684c6c707920f2c9d68249287e15dc6848d1b1c3e0984977941a9a1300fc6848d0d84621fc43ce92228bb736346bf8d270bb635fca1e8d09807e0f641e383c9079609841238249275a50fca15801b0a92343413f86551a1208cc3f788550fda174ca1745db9b1a176c6c68e91277e08c2748c7f10f3a3634a008e910af64f142d25427862e4eec18753c587921b341bc8e489a4f36341ba82b31afe4fb46c68eb70ae61a7c12785db84c250d2127cd8d28023a442bd85e907920f2c11687ef0fee1fc48ac87b10f3a16942d186250f0a18142a485d90bb6093c74b8e010092016c46b8d1b0c1e00c4693807aa77f00c4a1a53bb878e0f24787c12705b9349e9d4880911d1348634c86ee977f4eec58743759afe50045df83751d9a3a441ec803f275a3c3c6904375a77e349c9e283c917760dd473153c58eca1dcc15d86ee9a4f1d943b98d270dda4f12a11c03f287208c29e2c3c906e5350e026807c9a4f00fc1ed87650ee61bbc5f493ad1e1e35243668d12977f35fca0093c5177e00ec6bf940107b2349c7668d431e1f098411887f710a223b26a1d4012845349e6938f0f1a8650f412f93ad2772344a787c117284e0fb40be8f0ea84b00ec0bd825d27312efe6bf9401284a2efc035942d284e36fc1008773096e108c7878bd90936122c77e542d807e35fca008ecd04c20af25dfcbbf1a874eb469e4bbfa84a349ca0083c707920f2ca1e825f1a86091c12493ad0036152413f84231a120dfc5df5425a8024f1674893bf9d5a50d42bd83c904c200c411887f10f3a1694769c6c717760dd47244e258aa21a8a6bfc2df286e35fc70f8e0785ce39c26bfc2df1a4e0b9c1708d43007e4664a1293ad1a2d350e9d683c91a860dc47314d4384c2345a693d4371c664e8c13093ad1a190aee1e493c485670acc15d82df286e349c6a182ef1c65350e16f943728020f241e582ef1c49349e1778e1e857750041e582bb1d223ab42bd93ad1a360134130803104621fdc3f887b10f3a01ec9df85a285770acca1d86550576350c69382612745349ea008ed3285a50c469385c9283e381a6a1c2bb1afe509c6a154398fe21e749075427807e50e26bfc2bb0caa0f1c1e483cb287a09841238249275a50c400d85490b9209fc68442bb9e524eb469e82bb1afe509c939543ba87650fc719543ba87650fe1e383c9079650fc123543d807e0af6987823085670f1c1e483cb05660af4a1d943d287f007416e854b049150f61e483cb048d50eea0083c90796387c712ce25048e00fc02d8d0d28730984a105437878e0f241e582d705aa152c00e824ea7a30f1c1e48eb727a2387a15ec3c707923ab47978f291c660f6401f866705ae0b7418482df060e005408a80211b7e398c11987f70f9e21440a38145242606cc0bd8d7f01a2042469e42b3878e0f241e582bd1d5a3ca41ec93ad1a7a0aec6bf83eb1092214c3fc92730566091c124801b0a9215dc13f87ed0b92383a15dd4011d9a))) (q (q (ReplayFast.packedGroup 6 0x45f2a33c4c1197d04c62908130a8cb02e407a8080a8c7493436d5461a8c2518a098c1311941518606f852128c23c4aa31c7630a421dc478986ed1949518625f84c11941517e0b18217097a1e049368528a27b0db489e545d80ba47d2a2dcbe5157613ec5f15459a4b6123aa2bc5210a3e148c21e843b004251462a88484a41312343a149ed8a3e148c423c0af0bca110a1bbc66705b5037e06f871906ee514428f8513036627b424684871d62370c780803d108e046490454538a46515a06fd45328a21dac3b18a7b0e861a44a078f1281b7036c06f8798a8a729ec1bb873f28a5515e53f84bb1501514ea2889ed8ec61dc478986ed281d0dde1bb8a7b1e42147c1bb89ed03ea07f474481d70e520a14796525b8a42147ca184e358042007409391f51c6a15246728443099a3bb26f7c4fb14e528a6348837a86ef3c84a28876b0ec607d40fe851f0e8a1d1c92d837703ae4fe4776848b1e021a442668f13151612ec5464377a4b63ccc3b587630e8a28a4a2882030a421dc42918f130d22122c7808eb109363b4492b8def024e0d0c1bb4def8a46148492b8def02b2010c6a0939784a64e5a92dce891e4207d40fe8dc303aa06ec4f54f338ed61d8c34f8744951f496c3404a298ed61d8c51487451e421d8c3b88a290dde3ccc733945328aa2a3c549545589f229eaa29c51f0ec61dc451486ef1e66399c5468a8f8d9e3c4a514cf210a3e514c51494550d3e27b64f69457151613fc547545789f613f454a5455a8a628a40fa81fd145f05540ea4a299e42514428f8a2b145213e45188691145e12ec78954539cce0bcc74454518a4229c2978c0e125e1513e2908ca0a89b148428f8c9f09f2329a9afd4470a554826904814090ff131443f884aa37f1e3c8df80e10c224d7aa25d29707ad51263c59201288f4a2c319544581761e7e3dc879ea86f1e341e85297a52e210290cc6c70a42130490c4cfd9b06157ca1b8cfd2745510e457885107cd33f66c1825504c2355467e944180b650fe021943b82220202a1cc129090950de6a98d83007a157c8cc88530ff2358c17d8cfe97df12fc5f75435867e238aa18c3e523d535b66b692571aa950be28f8523285b176421d542b80ba104aa0fc715035e0e6aa03c3af0752290aa00c5c7038315940e0537ba49a1b5a4f6c9ed26f627ba9fbc7950de94c9e99385a2a7db501c4eb53eb8b1636429edc29923b1488e04a9222905320a41c453c58b1210529dfc32905a94df623b800b07f94cde36584c2a61f0bfc0db917ca497152c126518985f606dc8ba82329e6b176421f4efd8d96167a735c5e50881386e976822e9c2714ec2194dc58b8e36746df91890be136fe04a80ba9b5f0f7c08f80910f31367604a85c7085d36562bd804d07f53646194824c9b1b15f49a94d878af616926bac32905b135be3b3875f1ac31a743a14d578d864df241ac233077220d43f94d33806e00c47a1481584f206ac1ca4813902614cc11687ef22b2204469948138582204c40a87f50455353e6ab8bff05ce3582699c2c1057e14ec006827099eb01dc67a8d3317fe0b9c1768d9c9a6715b401f8d951c360bec9f54d2d8f1e14aa693c56d19ff00fc1194cf580ee359470f824f1b4233d418d8e4907920dc41bc8699062933d608b82ed00760a1475982810ace39c4700823306fe1fbc40882be99cb048432e847899c700341624bff8ada4fb246dc84511b52b0e408883291b31e2436b88db119f21141eb48178f120f5a26ec44f014a137c21e4373878e0f245fc8bff075e2b0a15ecac518060e845fe4177875e4f6a0a2c41b0b6901de157824f00ee15b42b593d11d6e0b7c18383091c923684128803b092a4cdc3fb87cf028a05fc751407789ba233c6c88077007e4f641278177102e33d477e82bd06020dcc12888d886e70c04a1e42bd807e093c79788391cc60dcc15e45bb8a96150c2dd47d980824fda328c015004203421b9c3c707920b7c17a82d70cce39aa0e0d1991cb217c20bbc8171b7d02668cc928308ed01de4678077021a353a03bc24f0132094407a84dd007e233c17a82310fee1fd43e787b1115201dc1b98177092a093c01f80f504a20bd411887f70f6201dc3e781c10289125608a8d268383041c0bf8d3282ef4f641e383c9020e34b408c865322fa051433f868102ee0d641b581c107522fe20e0c67527b20abc1e383c906b20dac5fc8193092a13dc0e087d9104e0e249c686510d010dce127803f04a20bd411887f70f9e4f646b78119028a05fc6ba409989ba00fc4678d9127b20dcc0868ce51ade353c6ad80991072361a04cc301013208c21b9c24f04a60dcc6a7810719fd0dce01f93d906e633946b78d5b1072361c18088d98132232a41cc3c7079223621b9c24f04a60dcc180883886e7041c1b948d98cce0c1c16b43738792344c6a48d3d0dd20c1c1b94839849e094c01f93d90466041c67180991a5913764678d9127b20abc1278ced1aca3a746d0803b1b5e363479a8e13013208c41298dc48133194c08c83df049e0ef43f787f70fea21c43e788a908ee11e48be81450cfe1a0425f86ab02c61bf427e819504161df436d913d11b2012c41c81ed0f32026426e4e1381ea00ec6b28e13049d3cd607a82af1b5e00ec12793d11d6e0c1c7248e1384a208c43fb87b100ee37160838d1a80ef012c0bd80769b5f) (ReplayFast.packedGroup 6 0x495c6d44d419b9a037c3b187711b721bb43658d411b072bdc27d8cb29a83147c6564cc78a42323c9ba8c88997f14ec29a937c8fcb1484291857d0af619ee6ef92571d29172e02d83290532091a29bc7e50236037c3b187710dda14dc74d8ebb1d4e1b2c33d8ddf197e172c7534cbf8afa1b2c2ae83dd099a3a846c18cbf0c9e14f43ce8a8d84aa169233dcebb1d4e1b2c2ae83dd0a42147c29192571d2a15ec2e584cd1d420f948f58d831c4632fc32787ed118e0bbc33f45cb8a42147c6638cd5097a2a3229bc11b0fca037c2af80392332214c3fc85cb0a6e1b2c33d8255235a0bbca2c8e2e8cf7037c29085231bd2495c33d85cf1bd2203c695cd3704c201342af852308ca03d42ed45378a6e34aa2e7c5210a4637a492b8ec68b97037c2e5857d0af6370a2e5c0df1e3a00e42af91991092456c77a8d4110961e7442987b310aa0f6469586d10d92123c6c1854b0b960fc43f685cf1bee19ec90c880f1a9a33de1308d42901f010c02d80868cf7510421145cf8a3e46aca3484bb097e109c54545cb99ee1fec06f85210a2a148c6e18edb0fda174c2e585cf0eb6203c20891f5083a01246a6825b0b4601ec902823a8a6f157c29b857d0af6370c01c85210a46466442788a90cf61c9c6fccdd924ae39da6e1c5210a4637dc92b8eda9a5700e42af83d91a563bd48cc884922b635043f685c70ba63ce41418e16997f14842918427198632fc25e94529b07148428f94389a83148428f853b0c9e488ca1c8f089a5700e42af9199109e22a4645848e99d7049c16d4c8b8abe148428f83e523d604a4242864f0cf619fc39388d185de38723f2c11b01be148428f8f270aba1f9475588d11df60f948f58e311e1a195436582ef24bd234608d846f091d218e07a862508d11f9601c8eaa8a074a2c318411b81be046c6de8dad012a36942af80392332214c3de80bf037a367a23cc561233d046e06f848b0236140c04984791e1a3bec7738eab07be174c2af803923322124429915910e21f9440d8e310242197423b800f0fda126c024857723ea3b2a23cc0df0916046c281809303fa1dac4318edf1dc63a6c2af803923322124429887111a214ec64584791c51322e2458edf07be3b8c2908523024211dc007849b00923afc20992571bc6012c20e8d2a91a321c48ac83df01261f9440d8e290242197423b800f0fda126c024857723ea3afa431c5d311a23a84266922310ce218c403887519ca388c3f2881a91a3174c2af8039233221248ac915b24461f9440d8e2b1cf60dfc908481b8cce049c18482da8fcb0df490e45038ed607f47028e091c1638342af8039099a4664424887119ca37e423cc667024e0c241cd82da8237122c290851f0506140c08d8ea71d423a6c23c8eaa82370f64909811b01bd140e290851f1dde3c9478b8f0508f3133464f8ca9097a29ca238c1bd017d046e01b85611092214c8ad88710f7a1fe467f822f04be09541308471012a02fc05d80f50a063a0c73d84cd023511c673c82e708e1046e33a8ce5023611c66f18e531c52047e194913a8237339404a842d017e10c405d853b01ea083406c84790236047c2388503837a34ec9238dec88e31454675830310361f9206fc4711b06518406f85031b8612348be8f208a073a2406fceb10ada11c46c180390a06370c06f8e112331037e4688eb108e2360c01c946101be147c2438f011e2604640be91991a8221244388475097a126c645841d1da1384623885031e42370c7588d830072214c3de8e67017e384404a946a8a07234475884711b0600e4a3080df091612347808f211e260fa44248853109e21c43de888f017e140c00684bd08e93a262388e891b0523462388d8328c23bb4790848d1b862344744c1b71d11234675884711b0600e446883e910a61ef49f04eed9d6211c46c1803911a20fa442987bd012a51842668f010916461c6e148d19dda2344a2b8f0099e7214c3de80be91a311c46c18eed13da38440498eb100720f64a3080df19e614549fc8f21091a370c789817902e60464a178f2d07de212442987990f7a024c01c9191017e02ec0ce870311a2035444353f988e2360c758803907d2214c3de84711b0627b470880931d6200e405f917d837a3a22733c4711b063ac401c920e9c6b4f3499783ee88e311c47894ca78a3e148c8e544719c6a3c847338471289e148c28f91cb1dda14447589461091a370c01e84871e02037c67985210a2a51cc64f8ca7192a212426b917c88e3148c28f8e351e42472c77680df28c212346e1817d1a823ac401e84871e020f6425e849b050a3b44796805d23ea15942e38577233232a442484710fd9399ea3080df1cce1a44a0781309ccf38d4790851f0a2538d6a30851f0a4651cc4248871286a4fe4a38848b008a3c0424d8e671da238d40ac53f981be50d425e9473109e223c27b81f503fa06cc281850903aa518428f848b1e023a2426687291dda4fe47965435a8e62124438915b28c2147ca38848b1e0251d49fc8eed099a11d4239800d0a7610c2733d46104061dc4184830b0d3250d473354759e5a13dc3b587630a423a243a38729194d51ce6f98eb0a8e3147c27b84910a4251843328485003a037c6e1817d1a8251be020946d82120202a35c9ed1dd951a6029858307f545f610b83df023205cc06d87e311424c4a547c653151e)) (q (ReplayFast.packedGroup 6 0x14bc6f3849b088e21cc43a8857109e0ff40009198888f173c6f3849b0b321f046f18dd71aaa046c08c847708ea195c38084d70b9e1f046f1852f1bbe157c2cc811b006a4664424885507ee111c1fe804f00a2212c3ce83f1084633a429184611be3044423444618a42328429785150c4a11842cf89c90da2086c9014dd78b9e0fc42cc84230212126c6ef855f0f82378c67483db0a5e148428a852307ce2124425885522b61e741fe83f7197e0024028804f088e1fb421886570e02135c23489c91942189410d859f03da1b444524dcf9ba64f746fb47c18b32375ca178df10ab627b46e7942f1be217246538d550126046c01a87c11bbd375e2cc8ca71aaa046c6f689ed1b9e377c2af803d2332329c4298d550f7a483a6e4c0411ad1354e6fb86cb1bd1349612388ed85320e6a3f2c85b0fed173e3f28d2504c21584290851f0b32173c21788ed1b920f948f5848b1bae370c33d82ef287923b61ef867b0fca349401888ed1aa6214a33dc5210a4619ea2e7cdf90b9d38260188e289bf31f94692803104c21584290852302fa4f246eb925b1b9204649d782fb1bf1354e3fc8e288fcb354c3f28e769bc3044429184648fcb354c2b08e95007e466442987f904660bec3f24dd1807646226a9c41d1aa536b608c8dd09adb016ca3747e59bc216646b6452f8b3215dc2be857b0a5e3494a2e8de10fca35b608d842f0b9635b23f2c57d0af614bc6928e090aee378417682f51bae38446d6452f84c214ba29cc32905b200746c8452f806214e429788ed0fc914be297939e9baf14842918dd69c6f09841184e27803a0932708c05b1b2138269f787e49baf389c92b8dd29b9314842918de724ae3b0a692c5210a46349492b8d069b5b14842918e4f24ae375a6c9c261283535b629085231ad91eae3fd87aa9b1f0a0c1514d538a42148ca154d03808a1dac0fe8127103600ac051839a99ff012c9cc4cfd8a422fbe67e8bef145533f625d84c1144d339e08d828519f9172e0839246885f046c6a9842f050a3722217c5cb085d229e28f8523014a110a2e5c5c70b9236b44f68d92885f037c08d8d530a42147c2178db307ca47ac6cb8da50b9615841f3884922b238241ec87ed10a61fe42b0828119fe364c15b9210885f046c6a980df1b4a10bc2e5cca71b5910be01f83df0ac23824673851523322124429884d22b2456c3f687f91166196c32b865d1b2e172c6c9809d2422235c2178431046617c480583a7033a0e243088629114d172e2b0822f04be09541308d9b1b1e172c6814d47821a11a2685c55b282d335e66b8b0299fb33f46b447c1a0161c643e04cf3a472484a431c3d925de3964909411b8236037c6798d0b10c637247088d4728ae3c12708c5210a4615f42bd8e109a8f351c2b0851f0a4638dc2e0843a9a8f024c01b85610a3e148c3da87ef045e11e4714825505be351c6f88043248e03d405b81b3087a399e01081589c6f0f7c8ac87ed243a1974329837d1c6e206c79c48638236037c4318e09006e158428f8523087a10ec00d85491cce189415391d91b1e09546524e678a4611a407a8111054a47646818d8f1c0b012c8a148639a16172408d803701be158428f8523087a004c0108863045e49cc714825505be381473385f10c4a11a48cc80f510a61ef4a1948638b92148c3fb87f30f7622cca1988630be1381645a87bb234e4f3266bccd709f6336a685c11b13da364c4f680df006e158468587f710a246647024d0b806e15841178e2904aa342ca208dce9c17016ca1d4cf3a85e046a652d419045d322609381588f83147c28981b30f4333cc8cc45a590220b0208dc11b0b4a382c3d08e790ee21d8c3768ca50b8e00dc06f855b091214842918e83045e38a43e082551a6235346838d3724ae1b2c692842309363222741c3dd0fde1fdc42891991d423aec3f286530fd91f060358ca50b8e02541ee803701be156c27b822f24e60954733919928022124429884d0b36456c3f687bd1166402c6ce84311b7e02fc37e8677041a0ec43e04e79823612342d24e679a3e51046ef47a1806e329424680df1dea39e42448edf0ca6156c392927705fa1e8211dc57d0096096c11d4e298ac2469270bc561045d329606f87630a421dc42468f390dda329478b4e119dae495c6f84e0b82361694244848d006e037c2b08e0b1dea3aec04a919910a61ef43fc80bb045e03d412a82611bee491c6a64e0b806e037c2b08e0b1c22466442987f908f2234617e88d09c23037c2b08e0b1d363a843f28e2307ba197417784790fde1fb42e982831c09382e06f876b03fa496c093848d05060e6c2b080371c161fbc3fb885123323a6c75d8ea10fca38141ee86530ba61fb2705c0370ac208bc23c8e0b04be095416f8e6f277e37da705c0370ac208bc23c825f04aa0b7c17e82d51c8e0ca46ec4db9843a1e3c1eb8da9a38644c22d2c11b0b4a36e406f83f10a4236a436386cb1b9a121c6d9849b026229c26d4cda50072037c2af919910961e7470485230b3e189423184691a8304442114ca58d9632922d2cda501be36a46d680390abe046c291852124ae363c704919910961e746a087191c16372439f82551b9a16943658db89c172134459855f22c9350608d851f03ea07f4059853783a2144a08dc0b303ea07f408d85371b7a074c6a04e098a42148c2be857b1b1e) (q (ReplayFast.packedGroup 6 0x276e2c285870ef127662c593da92e714344b9499d8d5a0c924c8c273283d262e295886b089925ce23d8971834a13c2209c0650825243e0fb81f103a524362ea856f0aad23c60308206914f0bec1739000910f0dbc124480f849e09541288e628f67353c6b24753a5e60b6a32dc52301ce081a32bc90d121e155a2e7c6c7281e32842608a7081b712ec06d4537931612f44c8430385620c0a26cc5e5015e143c22044c98c32155a263c0d726ba4802251c78f11e1127e06c860d089911263c886ec888f147c99d44298d321bca06dc78726e5026601d8301151d021e290851f0a6d01e62908aee8017173c1ed852f0b32021c2af800b023610bc673848b00f202646bc8f171df238bc01f865d285217042e388a71dc5026603c8599001610bc245811b010e157c2e780db1ab235cc32e8121093600fc04c40db80f21664005842f0916173c043805107e2036c2e5842281b7166421780db0b9e0144407855f007e4664424885310e21ecc67b8d311a1e04c624d8dd481b7157c06d92192886157c297859f0c4a148c086846a81b7173c02883f10b3225ca03cc599001610bc08d808700a244ec194807901b6157c2978d5f007e097c369932881b7173c04385990016339c217805122760ca424580790abe14bc65380db1caa39a4729803f0936171c8cc884910aa456c1fe8009086213342468e6081b71664043800b085e014489d832900f21b4c2af852f007e097c99440798abe397401f825f2741002e00580db010e157c03c849f1c5d01e606d80870abe496c77c811907da0bec73f400b81b6014403c805b00d6021c2e7855f007a4664427888110a61f4442488550222002c24d813109921b4c2248447085238ac24fc11705da0fb2214c4470852045423083ec889339540408015085104c60288087007a173c2af919910a61f4406d849b0892127c25d8130889305240a082df022a045c2148e2b0cce0b6417a83291ca904c604385cf0abe00f48cc884b0f3a14bc2cf878b01b601e4424885500a2147c108813103ce013c455844901b2128c27f84fb13b61a444ec44a38a56128c44a888509b104c6108806b0a2a04c42958895113622143e280ff0946065426d87530f4d128e28f899c826304dc27b8491026210a2005c5cf0a5e148428f83fd098e1314005804f0da2050410884a30a6f13ec64f44a38a4214ac44d87c501fe266a214c5210a3e0fd6332848481b7014403c85210a3e036c33284850263005470540db80f2021c2af803d00a2036c77c81191ada35e48c48e7e81b701e4043855f007a4664425879d0a5e036c25f859f0c4a148c6f840db80f2021c2908ca10abe00f48cc884b0f3a14bc260859f0c4a04dc24880db021207d40fe851f02621a4429b40db8a4611a203cc0870abe00f48cc88530ff21f4409b807901b613dc24885210a3e0f948f583f51a6e38bc1768e3687eb147c3328521090a04541f291eb02fa343c17681470376346206dc07901b6121c786817d1a75036e03c85cf07e2166421180870abe00f48cc884b0f3a212443888550a420fd40be8d310936046406d8c8687eb34ac2e740db842e0fc429785150ee24e040be84bd0b3e34c467083f708ee18343c586570cb6498a03cc5cf07e2166421180870abe00f48cc88530f661f4442480510ec614843b8851f0a46298c5328a6114ce25c46418079022a046408b8ef91c564dd433386f50d3235d203cc3f507b614540a080db0f3208440ca8429110e33c469b8ef900f2128c05a9304910f145424f849b19de221c26c4c8394ce147c532852114c600f48cc88530fa219d42438665090a3c3408a937507da0504348927d14d925c609b85210a3e13dc27d84910282199408a8484810f173c1f885210a3e16647538971010e347c211817d14c62994533849b26ea3a84348848714da13e475540878a42147c0438ea10cca121400a8e0b00a1021e4b881190ac200ec04391891ce9021e6e48d69010e01424b8cea70b9e01441f88599023610bc6b4848b1d42126c2468eab12e225ce6b6842292e3148428f8c85099a329c74d47c18cce1a8a380c03b22ea08c2223c307088d118617682fb1c39111e3b581fd0cce0ca416c82d7003a3492043c05b28d901466f48ddf088e173c29787630ee216642af803f00a2046c2178d55010e379c24586ed1aa6331a043c3db0a42126c4b889732332212442a8871197e0ff43f680490ca619746fb8d031ba5014601f855f088e173c67483db0a5e148428a852323322124429884f1096215443887d1115222043ce80871bda1c043e08de7093611d46418c8707fa036c02884610282487c368819504221e9c99f47c18a42147c1f291eb090e373a380c5210a3e046408b8de72862374a230c4470a5e148c90c859f0c4a118a043c4470a4231dc27b803f0b9e157c8cc88530fa204dc22385210a3e126c6f383e523d6374c24b8665090a005400e808703763762043c117028205f40438d06888f173c1f885210a3e16643e08de31bbe108c2af844707ca47ac6e9803f2332214c42787bd1152118421793dd1bee121c3328ded090a005400e87011aaa02540dc94648e03147c223852107ca47ac6e985cf1bbe157c2cc803f2332213c4548461085e4f746fb8665090a00741f88423002a51b2230c489091637b46fb8d531915111e6ef855f0b9e) (ReplayFast.packedGroup 6 0x520e5a08aa907422cca9afc78b26bd520662184a3191950bea178c7ea8ff2d445a684c113fd51f63498448a8f7156c2b29118a8f31d843b7944e9eab00ec7aa54778ace08c2758c56d1d6151d67ce910f21e200cc64192cf1a1d1a7634e8574a653177c31152d7a5ae4ca2950c78b288d4a5e3c69297254121ae435844aa6f71e2c10b92d2a6534dec994423d8f1208f41eb5473843a08545335471843a0854488546d8f1a0f5a62ecc5d097e295aa35c56d274551963c686309e2f1da43b08f16a5174a2c31752e9a5d249d2a31c155062d51863c592d2a8bb08743c7852d23864a6a316c78d0c5951660be9006a8af1d843b794538d261bbaa27c6930de150d6949929ea85f130452f4ae595ca13044f4537787c2108a96bd37b042a083c4f74acba5ae0e8c1d78acaa5af30dc1d08afea33704cc2494c3b84e64c1a398c6ff03261cc23f0c273059a493a398c7e10e612c169a8919b25ad120e0d48482959f2c141d183af159d2c1658283a11875394e3c38e529baf1e1c25d8dd701b5207e40f899c90631ddc3ba85df04fe4ddc05382068eb70f04356834d05621d6c412883126e7267476bc1e5071126f628587408db30e9c60b423d91b61b62029c053047926960b18ed726e5268e0aa81d89053268c4d283a91379207e414881ea85316343115425874a0e9c570539f8f124e7a5d2c0d901ae2e92a11c04101a1268e1d183af1345506e2ea860498371bf460d4ad989f22b62a0bd00705da420aa07c21d0a594fe630185568e5722e439540c18f0e1aac25d80c0a5870b1c961839887ff014c1ff40838082020a4c5c781131510362068068a7eb464c8bc461d8ede18742644bad897a2eb25d5c4c1097e2eaa9eec129091d4f6e8c9881b09214f2600b802301a14efe2028068a75f00449fa53ad859219ca9d0c14b03a14e7e3be8c6c8e9b00dc3a6482d917a20b29bbc0ab26ed4e6656d8c1d075231b29a7c4fb189933266648af9199b0e8c5644cc991120e8461a4a91a69e32ea542cccd19922a145484cc9898212fc6644a8589762a12241c48309e94e3633382d8957f2afc5e88c1f074a2b729c0c7870f1231a29bfc0e500d1462e02680312315418e026804b20c54df623f84b4a6f70874108821713cd4dde2ef827ea6eb298499a535d81ca05ac034530f8a7e4c3a9a3c2e921114cfe6388add0752307a99dd0b9200e0bc48414c6795c213ec6335335a6ee4dfa36ed1a50db92b461cf83ab075a2b42994ca5704162b6a993c01b04fd39763338e5ca437486c2c68422a61f150431152fd89fa32a255fd2fd157e0e845e252fd87560e7c56652ef8bba10fa96fc0a1013e081a916c2c7245a4b0e0fb833ea57b463c2474e5da31e124a1f2c3e51cb94ac60b7918f068549f627c8be2a4f30d1419e526d8a1606c2931c69f0e85497e1138342a4a321b4421524d8b0a16e291cc54b0aa2188a917c35d17d13c5e34f8f1695872b0c1dc5223867e0cf40b591d8811707dc0455219880212c2909c04502b1483e1638398a3eb088c113833ca3d7493436c472f91c21cba8f4c5850b6d46b665f83a903264cd23d6c0310f5a382230ec40122f9132630e84c8a34f19d424951a587ca0f84258518f844e0f943388556a3130b2419f5187883201941a1474d8ace08ba36ed149096d1b6636e874d0db145f623e84b0a2eb11f48bc516b81e6081a898c21702c244c28b4c6fd032a1cbc3f0c7e1037d455637f8386a28b046438051438a1e4aba3cfc79f017d44c69368526a25b0b1c8c6500b82de0d0a79cc7610ede1bb2796d2510a552da625e8b689e43087c32d488989fe0ebc4444f178a221d12789c2c7245a07dc1a14f0582c226721e9c78f07a53c063c5852c8a4b1e2c2924ef5a2c205c2777c7770eea1dbc1a18eed871a081a76fc6a10ae93b5e8b4818a9da31ca439290de87ff160c1ff4ecb8062382402687ac9d8f05bc1a04ec3807e08c2758c0371d6250ca75fc037017a3ac655b822e9ac300ec117418d8ed21d846b04189831a077c0c44e8986022ffa3edc7810fb5333666c8a97097a3332741c36d14b139e6031824c9cd3464c1a14b6794162ddc25f8b669cbb11fc0154e5980ce4762717c0631c5d395602585da9ca719e49bd852c9bf32dc46fc8b428daf1df433c86d69c9f016c02c83429c6f1e1c10b84c10a59216e3fe885b235538be197824c9c5708746fc4e29817a4cbc1f34e11824e0b62444d131238622226fcc78f25d222226f4c12d09090306a31852c817b030400180bc883f107c02e93c49bcf10840444de3a3d20faa6ebd24d0a5918ae44d88bd0c551eae09582d8847700cc025823b0f5601ea6e9c21f03a1373e22891d69b93017420a4d8d8caa045c1624d79a64e46626b9c5430a7e0ca46c8801d05b91d2e111874a9ad30f648c7435785f20d5a6afc21725f9356610b922e9aab159480547b380ee1eca6a9c55f2845353e17a94249a67018c8964d318f1a4af2695c21925851f6e1d387da9a4b4eb48b5490d8b0a2432263c21b098d343e2b08e369a0f00dc1174d0386164ee267bc035261d33c601c919899df15948b24ce984324b7a673c21b24f1338612d8d8c998f00fc6994cbf87524e32653c20f2561322e1ec921291131e3c4444c858a3e4512641c55f07d52a3e049915494cb15a48cc4a6389be1102530c6c3268d))))) (q (q (q (ReplayFast.packedGroup 6 0x4cda6b4d3e910aa35a2a79c51d0a3253caa80c4891ae153fe2448ef6a9fb466494184738ca6146428d8472a9f3146428b94f8a9f7029401554f98e46140243ec87110f953de4408858a9eb147428c85c7085513160be84c4a7d3147428d93e8a9e7025421654f1a2b6222aa77c2851b1153b6094802aa9d701341fc54e985be2ffaa73d159013609c40cb879885871974161407b805e01ea98dc7f91c11129e780931b094d17be39285630bdd0f4607083d08b4b094418d822b10261fbc29d85a487a708741e954e58d0a1a3c264513d87921ae43bc4e6b842601d489e465b815e39aa256c4ad0cb516b603394e48b4f16b42d385569367288c03a89b2a9cb165420a54e38d7e12da9e0c56b278127a6551807513d1538633686690ef112e635d87790cda12e2a6fc58b0499537652f89c700ea2d22331c6630cc21de2a6dc3670f1a4e3aa6cc14d02a603a2943c0e1250d4ba63c792e8a9af15bc2da52e9843a4ba2a6ac6b50d66155a3ebc3670fad4fe62fe93f8a6f308649bc54d38d5612fc36d54d18d6e1bb2a67c4f7094553362d993f6a71f086403a9379a71e03fa3ebc07526f21f5c93a54cb8b56532a193c78b064d532e2d891da8e831e443a054c98eaa18caa63c36b24e953160118440a9871a1422454c187920de440754bf8d6e12da9a2c347268952f62c887788c63038431854bb93b616d2614cc15185152e611182a2a96f086494f52dda5ba0d0a1fac49707ea1242a5ac21907a930a6623839f185118c6307863110120a5a1e8c61108960f4414b5173a71e03f209fd173027d3b5e306929e847b0da411e481f83e607e40668dd3274205449c841df8bc210ea0eec1df03ba207a192c83f107620844138ed7064952ce3ae87670de152c634894af8a221d222d7c5a90b5e476a9fad3f5231939a60b78a6122f2396473454ad8d3e1d22a52c6930e91526e348844891cf16b42d391da87a321b4406400b8016037a0a4c78d11ce0f420a1c149000a050aa44c56f0a92175c8f985b6953f0e8c54f539986ce0d3c51d4c1995ae30641d48c5aa04f2a845a383a9165d2c0e1d18b0295972b2c9cc42a18542409a9cfc78b0f0231c257eccd319b613f457e523596ea13f455440998ad60262699c12b1a6509e613c9234a7031e1c9cf4f058f0a4e021acc3591e0945f635d917ca58f1844963537780662992687c0311a1d450e38491429d8f1b0c7634e598b2a39626e7c5dd1b9d486e9bb921aa9071a7c18b52a1a5423c02a40d0d504aa411aa3cc637291150f6a1e8cb68caf526ca3c865718a551e61b4836d14a5515e3c38528a87b32c42608a768fff360c656465786ce29e229bc6570a6e246232bc657122212fc4c44657898212ec32b426584ca1ffc41f52b1a5622a9295dcc5118620e8457a52b196620e8459d528da56245e23f0c7e12441462687591891ecd2d965b98b65097e28222c2c5850c45498e2008a608a9b04442a65189a2060954829506783161f5c1e7502780b6525a7f8c1f709e12236446884c9fcb02b427481b09f97299c0db8a929ecf15b4a1e4b69a0a209548774a939fe209548134a679f9609547f2454d85561532292c3691525140e3c585030a491dd61d08c2e8b1f3d9c130825320cd15363b4876124c62da43ba948914ce118c310858f0a9a3da22c7c6031ed218843b78223292e163c26480632311299e5b483450bd21da43b086070d3e1d1427b8a6729024a34620947328514a3610b8b4e96d32da43b4876124c5163e2c782488c5b18b4a364c5f897a317a7a4ca53097a312a602cc0506aa295a6fccc0706aa29625b4c2a516d217543b7947d0b0a37e262ed04304a63df25b4c5d51e912d4662e8c6a969f1e2c94686308eeb1da43b0877524c5283659c8b5106d627fa3bac77525765224a2b8b4e940b2da450684bb14092da62608b68a8535294a3652bb8baa1dd4a3c8f498c0647a415294288eeb1da43b092630eea1dbca44947d1e91233ea32878d042a233c4614f498eea2d3e2f48607169d3c5e163924e8eeb1da43b087750b0a474c3a185d5054a37e622f862296cf055c023462b8f1618ac29547758ed21d84931876f28fa0a942ea87770ed21dd43b0845f26f6188c9188f170d3e17a43b487610e8a13dc1a286070ede0de496b8f1314c237e45b38f4916822aa4a4192ba9e93128c4fe84c1168937e66fc948328c236e45a14f3d9e92096479e54ab94022cec1a88b249ed752ac12e82511ed552ae7c58253209952a67da82551ec9529e59d84a316b5528ea51906904a63eeaa51c26104aa3daa9bdc58d08aa188a5a7cb4d169e27fca3f937a8c5b4a4c316529fa94a4a7a6fcd4a31bf152969499464a8270274a0954a3a946518455454a3a8c24aec5a04f679ece09547dc54a184a63f32827c25d04a6413aa4fcf3d04aa3d22825d04b06f152765ab84bd1401526e5008b5f06d62cea967d2cf1be550a6211845f2851525618b904b86520c527b4d04b292a097c1288f68a92b52547c4504b84ba0984129904aa93315842b3856d223d525e2c791d8a92b09547ae549384aa50228e7c033239d0636301818c8477096c11d54918caa1a026a9c6cd1aa5523e424915b086152363298680a917522c7cd82551ebd522e129826120a9299e53384a314a108f62ce823ca9131614a43c56f0b7152167c28253208d) (ReplayFast.packedGroup 6 0x2a6054845308792ade32585bc956b162c8a64a97889e10524f6c2ef05fa0c047ff499d933a0bb417d9094933b4084173900492d34a7407d490b86a250a246ec5f522a24842469c2611d95125624a8004918b2ad45689425158d11c604a8470892b39f424a8e2d11630b9c5ff4495878e0f2424a8f1917fe0b7c18093491b69125603b856d078e19d440d8db5092a374473e4877814a3bc241cc52125e920ae97982dc8fc3150c302418d831a1f82412c49714c6124a411c29d23b12076257841883c315b46784101808653b207dc0fb03c2040240cc785107e210446a88bd29921b6a409c3c302c21f8a403c1f707311fae06c93a48fcb1af41a0834305920dea3e5c04b0abe176a3bed28b2401003e1d3800e8eb70a140eb471f86d249d236bc23701ae183c47486d5a59a03fa33cc6930de5197e307878b288e0c9a2e8c5490aa20b6c91145cd860a0dea2e5c96512c200aa2d2c90b120e00aa2d1c5a3245e29e22d1c35f06d628920c4c189042a4c7a2bcc7830f1232ea161c121058514c62b0822c88eb4c3ca0d43df8fca51a21e6c5d908810ef677a820681734cbc05c43b58ada158486240b7806e08cc55b80b6870f15bc18e860486e70da47414359952e0d9c637431f86ce50a218ec5490a8216da162c54f0a8e16da160c5530a8e181215fc22529710ace8bc9140851b298472c8ec684731ae419f41b5a6160742002ce710b460b7c12783c707960014700941d05060a0474b8eb31aca171c2b392731a1a00dc95487f70e321c943dd8eb70af202fc6d081b307520c2c184837306b23922002c5a305be093c1e383c9000a0dfc70f93d700ee3a7401b81b51d6e20e440d8e491b42094411587f70f9e36b475141b5800a0dfc70f8077006e0f241e393d71d3a168c16f88c50fee1f3c67b8da1060a049c72484751d4500162d183c70792001470f93d700ee3a7401b81b5060a20e41598da11d6e1fdc3e78cf6836b0f241e380051c3e4f5c74e83df00ee00dc68685a305be093c67683bd1c92094411587ef0fee1fd48ac87bb106e09ac138828d0516174415f8239063e0c743d18daf022a0b743338eb7058206d40f688a5079a1c7c1da42c1877202dc1d9871f0432480a15fc24f1c9209441e383c9163d00162d182df049e0afc0028e4904a20c6c11685311025001615f85a30796001445882b3006e00c46b28cf51a360a14083830b1d660ab475b85c90c4a17ba159c5a305be0f2411988c505664f7c75b40058b460b7c40883870a6214ec119800505890afe2d182df049e1fbc8ac8811057e39241c385cb0a760b14160800d046e09aa15fc31b0b4a001415f45cb8fde172c1c3c81122b2168c16f921d04e233d4006830b070e0b122e5c7ef1022168c16f824f0a7617342e885c905820c841e38b2f1d6633b41de85cb0c8e2cd22e5c78d0b7d168e2d18e070b46093c1e493b91c92094418d8b0e8b470f1c1e48e1f27a201dc9a482d7006e368432783011da64f022bcc035036e02fa2adc57d0b4511d61e383c905aa0c249dd8eb70c9e540a235c3c707920c1416a43878caa3ada1acc31b1c3d0c9610a8219133d0c8e9fc8742860717242fa41dd81261e62028ceab060615b40ee8d3b0646189402883eb109a22cc3208f25232e0a047064051864618940ee8d3b0ada00fc06f80510a5e506470443238606148c6a341dd8ada00fc18181dd01be0144297822f0fe21e742d186250a46042423441dd8606148c084842103b90c0e6be8037060634ec191805108420c0c6f08d3a86473aac6be80370ada08bc3fb885119e10c0e6be803706063c9c2b583231dce0c9411787f710a2466475543259d5627b470680930ad600dc192834da6620faa192c523006e0c94028432386063c9c2b58d7d006e148c04a832300a23aac1f588530f7a02ec192c0f50c9611a2191d46b1d550c0e6be8eab006e15b49d1805104a609746f68e610b1607a632591d283bb192c235405181be098412a8d3b0016014479381dd03d20c049e086cb1e1907a66de811b0b9635f20eec6550ca638c492d8efa80ab15841308e0925da361a007c34d05621ab437f877d0cf20c9440e81dd1032234c47088dd06061b5c36a872d0076156c191882b197e46ec1c4838703ce07940f48197033617244ce875b10462094313857906b2098412a800f02821f2c45985f0801f130425f8969001e216442b887500aa14f2007c00f10ee1fac02ac4750cbd003e403800f04de015430883f686b300ec65243238cf21bfc3be82b1069a207435688d30daa0c940ee88dd10420c8c1ac825513f907761a682b103b9207640e882726e5470e19391c328d9549e35b84b0aa4b1a543438556aa47087c06681d6835306b40d454fb808253eaa90c5730c09547e3868557086a13caa87c1af0e2a0e628dac6b72369236e46d86d48ccb0f8c2b9950e8cc3198c3328661040212d20d4c1a90055547630b924ca98b53142ab551b83f213d2962c1af25893b762448edc8e1b1c343888556aa3311ec65455178ad233c2a7ec56929f9545614c8e58aa270a9472c55118bae1764276550f8bb2155aa86c03929e6217c8cc550b85fa2ffa219c51d0a3202742e98432a9e353d4a7894f8aa131e54a68550790aa4fa476255059e0612246e351ffa3fe39ca99bc7f711064cdaa81c6cf27814cde752851b0a2e)) (q (ReplayFast.packedGroup 6 0x89400b802711ea0aac8388944804f036c94d883b0f1e145c1118927057e0a2c113903d051e33dc1128941249e0f1414480270a9e005c4ac8975070a228c35286ab244625fc1b78159120e254409e8fee928b08744a282bea0ff250415f8289044e153c27b92fb0e92488c34f8a2881b7145c113822319ee250415f83c512c2087494d883f108623540f6815b06760d0c1a2875f0ece1ae496a84f70e8a19d406d49459252183c94f40db92ea036c4bf492792c208944a0910d277625141d0891b073e24740118225002e24a449390718bd23f3e7788286924f0afc30789270f1e0874a1492d3069e14dc48f4945844a089c836822320720afc14485470a9e257c1568935128a094412a8f7120e241f408385b723a63f3c363907f006e4f0e17793c292bf089488689408e3f089c11192750e3e0d144b7895ea777089c1128941249e25624c3c841117a210c3e382bf044a51949d28ce89307146c28c898692cf0444a454905a8e2259c10b89049283250415f828927e60ab415f898312b225849e888fb0f064d04695884301661f1c9dd806b11254fce15582bf0512151c2a98225055a18149f2c10d050d4f464c183a312b14f260aa837a92070d9c1a78902a777088c11282870c82522c49a4941844a25041438227044a0e540d18023002e3bc29dcc039279925062a3855312814e962f480b3050d2516111822504a640e215fc945054a0afa9d1c59d0c65253634c95088a6f155411385470aa6088c2a78cf7129a0dbc29b494d844e088c67b85550a8e154c2a7896f0a6d24664b78918925b24b41a7894ca71f0d14113830f0d26238a9c3c6910de50afe4a282bf08d20a9c4a2495b81b24de247cc9270742256a47bc8f911ee0e8447a504da09a0954870537d842a0d9c91d5373843251b29b0c3690b3a48ea793cf27293d4d2e7e382531e7d3b5e10c8ed6a6830e8ca5a533f86ce4e3a15fc0f10c420afa886c601050e0aac9e45091a21a0bbc8485331842601d40c1531fa0ae094c7cf530f844e089492752f58c360a8a976c78926f146b62ce92e0905f484437986b906e114a61058cbf09fe20bc8d6889d02fe14a20c6c0190319112600c86910ece532c22452e1843a183491d52cd839e4aa605292c0951b15f42b08a8ca53b1ad42cb528d97b6128c5e4528b875a2be293fc51307e949ae27f84a2a4d3006438787130b4d499e0198d5497ab0ea45ea52558c8e0a1a91dc78d289548be2b78604a43b086c97052118f2a4fea901c79128a5469635c83408a531e0429445cb8066172a8b5c70b248545461409306a25b1d9c3a24efb842a51b21a9c35324e9378e43888c729192606935945692f7086c934472b875249521f0c72b112d006600c83e092ef2ffc861487d86b6128a32ec3af25a9048690f849b0242197443e84768b4b118c23680e781ce116a014c78326f100963c686328033378c00c8976803f183431540198052007c01280190b4a3bec4bd84c113013b0e5ff8f8e9bc700a400f8025003225ec25e85a48daf084c03a86d6837f083c0ca81be978f09747b34ad1a6c232fa4c7c1fd0ef126162b68ec292df1ae419e49658ff6014a4a5c1a3072925261798d26928f123481249418c8e181249ecbc715a1245e246952287c3245c08883e0922f48ec1f04807858e0cf419d8767100d0f861f0896e92270bdc7b345cb9bc601f21f1c791289d0f862e583e10846192c1f1898f12821e3ca0788a1108a49d41b3891687c70f842118599128e0f8c15285cb127a252c3c691cd1186211448988fd842a0d9ca3643e3928e259447e83e10846192c156893d07c6261406c94db1225251e3c58947281e172a4a3c78b07c2108c2cc864b113622f4319860f0c1a251c22f82a51291251e23483e3128d014e2c180528ba702742e9948ea2571d9c3a1500b843603f24cec9ed13393cd6198824c9e4f0984a504f25a296480278cd4a30b1e1ca4a454e6b8f0a16747354f0d858e0c3a77dc6b72349172e014801f004a00642e543e38c420f841f180f108b53bd60fb81f103a93bb6078912a8faf12f43eb4ee78b665422444c88916b52f1e1d788c495a323145688bc69da70dbc8964ecb85fa26725fbcbc517a22fdc1d183d29d6f1cf439b87789d67113c79a4889954a22245b04eab89fe084493f4ea38b221adc9f24b2186ba0d2c5904e9d8baa175c3bc4e97a5be45aa748c6c325193a0e17b82f3220d39f619a8eec9ce30c2c1bd4e618e721cf424b4e498d724e4a61cc7910de92c0e34b8574959b4cfc5818acd075e30e2581c3a1160538962a08e2498bf296462f8c689c6333dc09991789c5b1adc9be4e1f8ede1d8437a4e0d8d0a1a3c2ab4e0794ba0e9c5214e018762308a5b2caa9155613044ef4a05940a2d926f6cb5b140213045af4de18b221adc20c4dd1991600e49984dbd89be144a6dac51309be124a241c4830a2536861f0840722ea155a6c3c16f0831338e1bf8ce304e12196a09886511ad35f639f95209acb1adc25a4d4784e60a8a6a1c21109f614aa69dc7a51be5346e08785b721a9136e44281e709b53436a9294d08287499c0a14cf78d86402a678ce91158133b613d8713073932961d382b126964e1c9a04b358302350a587c04b161d0ace1599256961f095c9f94ac787e2108a232c4650556118a272c5e109ca1102229c44f0b59) (q (ReplayFast.packedGroup 6 0x32a427e8af293cb26f457c84f915e126f627d84ff195d263e28f896192c22faa4c6c51f28b526261808f088cab19546e682ef1b2d195618082ed1c7d021e32986551d42496c7114079810e01e24c3d40713ca0e8c4f34983802647b234bc04126411a2634b86890aad25fe748897d9cb229824bac973150212ec53e4973897a519a340c6550ac61c942e48681118e45644088ce28ba7174c6f9496ba83e0b7235dc6bb02d212ca4b3c5710dd21f024b0d27d17c91ede42088bd0efe183c95c93a90f6e18ca4afc7b527992576a68875d12e525663c5863292af0834147495588f612ca3dbc5ed0c1e086c06b878b0a2e0f14421883b113a1f1c8f083270a5603fc07e9205052e1c6c017825b012615f445186c90f6d014e0b0816300a523c603288f092a716c42d5855692a306bc38a920e89031a2c240848e929f0b6c7f1494591422114a63482f8b6620ba4a1c0ef00552506499827b1ade155a49fc0cf018e23fa045c47b26ae142c045493b843649ea35dc4b114c21aec16c4939854e507249ac56710a621343fc88b31a4e0c0c16f87191c49216e2a7858b0b1201a4015405390b6014a47ac58b044623d22c6c58d2979006600c8e0c926700649fc493180323432080c019020124be00c9524925b0064a7d432380320c8a495c0192a3d1c3600c870c835300640d441b5803206d2494c01929b1249e00c930a903f006440f49238032532a473c01911cd248600c94d4923f0064964491d803253922d7c0190b5d169e00c85a68c3b006430e44c980321322486c0191219246e00c939092330064910491580324c8a062c019018917fe00c85fe8c270064309474b80321d2a46fc01911bd244600c91f6920b00648bd49038032476a480c019228d23fe00c91488057006401545578032155a47dc6b91cd123e65f78be891ef19b4270848491eb00648b785e32a4923ce39185f2903b095480747ad842a419a3a7c6991dcd12b625693c48e633f1c12a8fdc8e3f07ec4c742b18a860ac2330c783268116fe1b491ac804b183c01245538a42198229bc7091379143e10e91c288d700fc8c143858f1e503a1c1c59110390c9610e832487031acca6143538f1e4e7a190c12708d503a600c8289057e03a218dc3a90e610ae61088f2c8563152c72e428f89fa45a2134c2610f5905261cf942481bb067c9d0402381de4efa00bc01701ba250415f82250556180414380b312f223ec4b0878f1a55005e01193bb002e250415f83c5044e088c1128149019a0ae414391430bd20a3c499893f125e24ec307878d19ee09a428c870312720d4c4a1428f8292255406e8023002e03341118269058a259a134c0171282089c11186b90686144489c4149a7760afc18d8269004603d406e80170366250411382230a9e03340a48237207a3f2415880b70ac215ac82a91d520ad052600b8023019a089414385e90632037415f8933127e183c0a48347051e24b218dc0232776037400b8941057e0f141138223044a40e48368dff046e0c8418d8933127e50dc15c860f0f1a20ec8a188a30e0624ea1a9c6ab0b7d0376482801701ba03344a08225050e17a41558227249e0afc4ac896112fa0e7c3079429051e254215cc0191282005c2aa85470aa6153c89b94c50a1e548a147c0171282089c1118345061e1cfc9c79139067503764a082bf078a089401193bb11f6035c06e828f04320ae428c819d0c020a1c05993051202089c111816102c624bc67b8938857303744a080230f26005c97b893a851f24cc06ec0dd12c10a2e28892fa81bb089c11180dd068a0d9c1b489191205037647d82bf0046089406e927510861f1c67480b324a9037647d82bf1282008c11280dd12ae08dc3008287016633a410c87bf0f8a478442088e90e9e0f5a06ec023277623ec4a08793002e18048e880dd033a263206ec227044633dc4c18219057e035c4a083c5044a180414380b3260a089c1118cf71312058c48840278f164872011c2bf05120ab200bc96112be008c00b8227044a250492782bf11f20a2c01382870bd20374494860f121623fa06ec3a112b1009e00b802707424eea013c10d002e089c1128941249e24841cf891d057e257c494860f11f202cc01188f7050a261c263835309ee5294495402392c2005c4938227044a250492782bf078a088c47c851705161e3c01180271242247c4948381073e183c48e85371e02225445088a3108a1a9493c9274804f089c1128941249e005c47c80230f1e0a2c15f83a10756254c4ae894f0c1e14dc01385e925a5009e11382251282493c00b83a10756253c29b88f9050e009c27b94ac804f02cc15f895d044e088c2638db911ee0d14083896f12620b147b44023844a25043008017044e493c11180231242247c48d839f20fe247429b8db9068a0da44b7892a804708944a08601002e089c92783a10756254c498894f20fe1c7c29b8da8802f009c4aa93bb12f20a2c28b892712820afc1e28227044608941c2903d0706005c307828f00464a6c42181ed02c2443448a402392be25aa00bc961044e088c1c2903d0572249c15f826912f2008c112801711ea035c06e8fcf04460a147e4803711e6511247ad29b23c60a5a1c2c2bf046e24d2145c21d0422248a06dc6b92935009e4bc8027044e08944a0924f12b2064c492402792c20afc06d80d70046) (ReplayFast.packedGroup 6 0x1dc429180df17da32f453f84bf19861bc4376836f083e4a1474a8ddf28d22164454856b0cfd037e08c800b1d76021c025811b0ec61dc428f85230842107406f86ed1d2a1574365819d19aa1704213843b1d3506761ed867f118e23343f6888307e6130a08cc00b00961d8c3b8811908421bb208cc04b0842002c75d80870236148429180df0aba1b2c33f88c90f3a263c08c8973150104660058ebb01be1b2c0258521023204444eb4119809601ac03c80d9127501462c187ec8017012c2908ea703ea4cd4210852103fa3a9c03c8051091a369401d84871d42046408d80df001614bc2b08255033a08c49d88bef0fde12fc18388711baa388a0fac07900a207f42468da50dd207d20fecea71c9a14840fe933506c6037c005825914090d8e210804a83fb1a6403c8051090e3a84025811b0ec614843b8852319fa2fa437a841f1d2a126c513842117b107d606f852f0016046c363819c809707d402581fd04ba046c1b181811ece3aec025825d02363d9c2b5939b19fe013433d43638096097408d8f671d4d07f6025825d02363d9c753807900a2121c025825d0062046c6c18f6702363a840fe8da50f5e1f346d641fd961e2cd433d404b809607f2101c7f10f3a3b320fecea71a6e00c40fe87f710a20fa20fec11b1a4d012e02581f59a1e347a025c8ed0096080c4c6811b03fa2344025811b0a4207d41b18a8683eb012c08d81f506c705f46c541fd91da080c025898d03fa12fc1b181f5823601e4028852103ea121c502825317fe14521b1c07900a212241858f0909360d8a0fec04b131a046c29081fd150605f4468811b1b1507f6260804b131a365c03c80510ed614840fe81f5090e1a7c1838a89073229241f683a314a90fb608d8e751cf6367c2b6926483eb046c75d8dcd092615b41f6925b03e9365e08d88d1861623424c6c11b0a4223e2101c8ed0096046c290820311f11456750849b0cf5080e476811b0062080c06f852f0d960984a0442039b2e012c0aa83050cea01e4028876b04061d8c3b8851f06f20d0c2c5898d0a29366e14c82869b2f469c33a807900a2122492d83149b172ffc6d24d638a8616da025c6c70236012c37480311ac6343c04393c09ac7046c468cbff1d75012e3b187710dda23440be804a9a9b2f645114c3f987e12f45284bd9823614845ec84bd17b5343e08d8bfe99ff00c41298cfe8097046c06f800b0096343a476c11b17fe393237bc64b2491168e92483428a2b1d0c28944cda5660a9c9244461a862124a217c253045d0d8e75d8d4d272e370a025c6f70095046e03c805102360d8c23082fb085d118608d83630016037c12a946b1ce90d8e08d83630dd20b7c1bd411b8b463a3c08d8f1d08c238fc26683630a463aec01f8d9b11da353420f8edb07d2212442a85151bce37da476c5a31d1e046c17d8dcd08c238fc1b182df0ed607f412988ed1bed046e17d84611c7e373416f807900a2046c6cb8d8a9a330984a3545a385fa39fc17e8d1908c238741808d9f099a0d8c16f807900a2148c2d18043083e322473b81cf1ac639d401b83e91092215428a8dd91bcf016c9f545a385fa39d417e84611c3a0d8c6f383290b45379ea0883628b47168ca35404b8062012c129807c9a33118470e83011b3e049c16f807900a2046c6b181cf242523b6194915d11da4d22266c4cd1e120bf473d44cd80f201442378487091213321b1c3631a3239bc17e8e469a33360c68c446185ce11824d0c6e906f5234603c8051085f12342174461855e1184468499b933e266c25d89a091a30abc4684db380224cf2468c8d11b06367a1b1c3451a32360c1a28db306c20d6c1b187710ec61bc452d4db3868a34646c182f71b3751ac75d4d97808a073c6444d8380f212340284d199a32366c1798d9e9a330bd417d8e4699c704446f34caf89361454a058dd4995b0aac0444c9f993e0d841ad8a50993f27fc1ae8b3897c7010c0ac48d191a23a3c1738e3e954f162c2dc4a2f9d5a11c24c7c52f1df9110ea288442931b190490349898dd22ada3adc4f9154d050e01e81428e070a8c156465584aa51aa2d1cdd904a6346228ac49b2355133628f85210caa50c44c48db2878315ac177949083eb045c71f419d8076524a03cc51f033a01e42d183c10ed61d8c27b874703ea07f43ad407989ee06741e085150ed61d8c3a286750e8e147c291942d145e07d40fe889f0e0613340ea8079131a338c6c147038a42147c64f8cad17c514563b585211b2d0f060ce84f703ea07f428f89e5289a075409b8d0d097a085c0b183c1030e1f4c44c83851bfd0f0628f819d1a1a28bc4c7835d1bfd067627b876b03ea07f40ce8c2f078232bc8a881d687831dac3b181fd244e0a0c3a3419d945e2f941e0819d13990f0628f8ca90e06148c64c85211942080c3b882ab054a32c45cf8c4f16b61834070839f0f1a0d6c9a29437182220ec8f08827052e4d348dd419d8a46326406c851f195206741e08a2f17ca14846508515189e2d6c1cf821906b60f3c42181ed02c629d2517c4f703ea07f47998a2f195d32b633a869119c632b26f7d34f15a9168e6f789ea86cb168c6298a5306ca2f2a266c48b1dc6133477c49cb93a613e44e54dff989a13e462a4da996c213e45ac4d97913e50526b7c16327293436a2a8a7299c7085c1b28dd6995f147c53ec9e5196a)))) (q (q (ReplayFast.packedGroup 6 0x1ccc11840c9931e4762061c0c3019200aa990cbff21d53cd60d28f34a63b083c1eb509b9cb23da22ffc3810d22526c3b386b50bfe426a985c36725d14bde3b48746a5e70cb418a52df829605440155065a95209841299064a5b7016c94e4f3583f61c7c0d18f349ebf09741288f5ea5a74b4c12f825d1f354b4e85a82611ef948c6918825f04a24152964cf5304a63fba942c24f04a2093c1298d12a4fb47bc7bf527ba1aa09847c24f6584ba09447b25279846a092421dc24f087545ee487815324393c762c68f1c92fb25f467b4a51a2f629441b48a6aa4cb411412d8f7ea4b7367c929524d96a62d3427f8aa2a463410c12a90b4a453005c0eb81d90086249a910cf9904c2442290ec1f70162240205cc03901720782907c39b034e321c1cb520d879224040158207025e0d0a901c31524c20b72605cb4706aa302a8fbcf8704c2436a8f9d1e123c52ca65048b4106a22ca28f6cf49189d419e8338b4096d72dac50784bd16e9370e28a8dc2a3c708dc94351db89f631ea25cc4b929c6155a8d6c55f23593a6e35f8e9aa3a3411412a90c49113222459d51c3878e081a8dfc01700321d0a3a0c6910e8146ee154812d092546e64808378a35b510c2cf4e558ada094c72a51a786da0d9c56f5183881200aa8bdc36d06ce31128b7c4bd18ed45a61e485571d1e148c911516797ca36e45e54b5596762d6c5aa91bf161125fe1e486c312fe178c11845258a4a295a8b0cb3925d22d325a5cb4d13fe12f45a5515196b6517459d514998f6320457184ff228f31ec96a8c3ca28728045ad8b5f128a2cea89ec16f0d860b1c1a148f791ee124a4fac98713e944360348926a1371e4c3a14cc58cde0c3a5d8ccc508962ec283fcc3d25d231ea609ce8f067d2ff66088c1317fa2c1456250718bc2116a836c5e70aad419e4fe84bd167d2ebe389870f12a5285e50b8bab175d379e2c5898f1bcd3a563c286da873b0e743878e94a097029422d4cd78cc61d8c2494afb99ae13fc27c8afaa0731dbc3b086f0a05f1624a714ea7878e08c41f48ea6a0531dcc10084b69f9f053c0154f598ece3d627e4c9210dd92b6627f8ad89eb3179c7474f3590561c5a799c5970aad3cb633193549e3b002c20b4f09931e091a77ec21f03a53be674782309c572ce47158b4c9dc71ae41b792029ca7086c7294edb954a2c145984b2d86a22cb275dc43b04993ade1108379065e081a35dc1db0d75318e6318c6c9d5b175c753c70f0aad20e641c86bf0aad3a8627f8aba9d3b426c176902898c7297425e8c629d37101c2cb4e9788ba495a4cbc217132d3a5638985569d230f2c2c691e69c8f391c7ac817f1f6d3a3e36086bd0aad266e9f6899a9cff1c340d484f29cfb0a2415f861f0c3624bc79c4e7b8bc208c273bc6e10dce08c2620c523227d30fe61f8c409cdf005c4818df69c7f38fc70ec1811c3912be03284ae8d9b39bc36691110d9e440a366c6cd0da6441a73ac9210ddd39be85c90b50d9642c272ecdf70ece480a726c5931e69391e0c0817b205d38fe7a98e2382fe3e5a70ec17b203538367be9459216137fe11a824f0a460cdc41585569bef1a4c6f4c7910e85379e12689271202081a6efc7670eba1bba6ecc1cd038e081a6ead04b06f53736165802a9b8705c41034da5a1720c048034d798af635e26a9c2f71aa50b4e16985569b3f24841f94d978e72198a6bcc55f1af1042e9fb86f30ae62482081c10b0206081a2dac37705ae059c2da4d8b8a9a0fca6c1c0b1005535d613d85e692cb0c644b24d4d825605c22dad1a50682161c2da4d37a2e2504a692c5670ad640d268fc0371b7d343ea7b84c299fb22042614cd5925e07d2661c38d050d321e29182d8981b1d943b986f097df18ec9264bed8e5217ca46ec5c911b9099613283d697b31c342794b97872609fa59ac3c724d208c2025c09500952a1e8c992a328612a0615585bc835706ac524c1a7005512be257931c944f15bc9ea486b90d64d424a2c9451c6d276e21a87112a36116a4ebc0e90545263e031805f040d263609986711ae925ce9c481670909037e1e583c901be093a4acc8ff02a6243a48ac0ab040d237e46f922e9223081c493836291eb1adc37a48f18ace08b2476c0d904361f1445e92db12b1002e00588f091a3002c990469780161a5a466c00b11e91636005858c9193002c74b482b80163a723e6c00b1d6d1ebe0058e7c877b002c1de4779801620aa25cc00b09711d4e00587528ee3002ca5d476b80164b7a3b1c00b29c1198e00586628e97002ca44467f801644f233dc00b13b514be005920c8a47002c979452180164d92096c00b0259147e00589148a2b002c914443b801648c2213c00b1a49107e005874a882b002c8f943f3801624421f6c00b22dd0fa600591b886c7002c8b342a980164582118c00b0ef1081e005820683fb002ca708de883eb2484378419d8016070c8b34119801623c420a40878abe4662042c64b26cd002e687800a80f3016c959400b80163a9a025d273006e4f4a005c00b0ec614843b88087266a1bc403c876300161dc42908087266a1bb402586f102320dbc9428ddf010a0224291942b1d2a147c6438c0d169a126c11b8ea1172e1214154811b8a96150c2dc4079868a01e429084a3187d046608d8d4c81bf303411b8b96810f04640058ebb010e012c08d87630a42) (ReplayFast.packedGroup 6 0x491c9fd94d504ee3a3a799c919054609dc7478f32a9ab48dc4c180170086491c182890101d24b72468c0430396071446850e992c243a26e1c12d1fca370a919c54924664bd205bc1bd016d2ace307860d15654a2e9458bcb15760ebc5f549c99332273425e89c8a997095482f54c9860a0ac2945d28b18aa0ec456a528b87564a2a874ca2517c22f9425e91668faf26d45e58a2517c22f943eb8b168587422c16190e895bf2b3c56f54c79f8608caa62d52129871e5c4154a5594aa12ec52d4e3583ee38d28c4d415166f2cdc8c444e3892e138c24954bd88f6370aa5dd48f04fd52e634c8496a3870bec69347158922125c1fa8a8723261c548e14f598ede3d629a2c2db24721d4a956c0e1255904ae09593449d373a6c48149058e6610ec4824bf18d721bb24fcc70b0cf50d1e4fc834713f91bbe3b987650ddd26de0d289b6964304f415c49b9a91e24ba4dbc50d1df90d861b08b20932b26e44ca84bd136d28b65f98a2d097a2fc2a5ac2412539514689a944aa7534ea4a2854ab96264ba458c54a997b64ba45e45451944a0d9c5e551c3a80a5234228843ca0ff45bc83f51358926125c41284df28a1111e1e48901088e081c0cf8512a0e34e343338a35825e04ac8e182d68ce32fa458a859d17b9138e2718484899339ec22044358086020402b8059246e2f8c923801706e2501435c8e4f086a1a5434384c925b641c473b4435a97e15d479c86ed253a116c89a848f0ce2121421a918e86930d841ad834914692dae5b583ad20cd52862ee85e1082a0c72a4fc7910ddd4ea61b0835b14a51e963d28df29cf7177473d52619c4a548270dc21f24c12a365468c9f8ac2386a5c5d3a9193e2e2c5e44ebb8cfe3aea5cecb9d097a2e7aa4ec60f0c5945be8b78c7aa92704a45f1519b824e466aa48d49d16b5523e2f185df1ced5236a028e76a7970c049e554898a22123aa05c3c90d7220aa684c53f1a1118d6373940a897318d425c54718c0639d27e1c03f1f85519e5818fc8a81b51949174a6b8f2239d2467cc9114d6233c62252ef889e50346e44ef98f221d126bfc3c91df129061b3834f14812d0e5ff90c50d964322388c381126510f6977843f087a1c4473b4b2d8bfa3a3c528c54d0f990a8672682a10461282e5968c0a871b0e346bf82dc86e72cc459d83a316c10d661ac8a0b14a22d0a1acc37306b151962a485410b711a2634490389f8700dc01d8fc2a8b3310c9748c8ca8af068c9a754558ece1d743764d638cb6543ca0e47a58f4a51a259ec54b1ac52c9e5018b2706a22cf2a29c3a31665513e47b8414964b2c2459d8b5d1402242c5924f35843e07640e881fb0f9a3cd257fcaff29554b6e00b808125b6155aa26c0170cca512e7768468a22f2ffc88b5447969231fc2ce8c7c96ef1d9c3b4859694a30dac5bb4a0d94a22832a22ce8f123d510e65d8c53075e2bdaa1bcaf519720ebc62847e18aa21f8291bc015246d50ae61992bb0b3a4ac2a12d415021d400ea1282fb05ce400aa12d09305da4072a08cbe102c62892a07cbff2231502e370882b125d50262498315026625ac2425407858e0e5a9fdc9830086020448f85cd1c9d38d60f881d0966b1e5459a4d6f897a35ba340c2eb0d01242e10a890a836b005c0da44278ebe109a46fc5d711bd38b62b383028903142c240418da61e06324edc0391c690ac62a882b0859b1c3c16646198c32276a4b3c30712cd05a60b48e2c870701941c153f9802e155a21dc23508750d36019834ca70b1e149c2490b8c1e242a947c785251d1ebe1e487ae9cd31b0c734474b8baa1d2a9f9c1cd038e1a5a9f6cb89167608dc6014ba397462ac41d48b84a7a70bec17e901285a703cc90641a7834e0b4a9e8d41f28614e869eb827b231d41b600b906ca35f4f5c2494edb8926125c286848496a73b6c5ad4affa35e2d4a55ecaff27420eb41d78abca7834f0452b8bcf06c22d029e0d3c106ba0d6c50453c194560d9c58c4b8b86ce288a060cb8b01822e429dfcc5509fe2b529d8c33f23ea2402292c5252761304e609822306754eee1b58aa09113195c4444c6b86d20d9c50c45258a4a0d9c1b68c6aa7632d045b9836b14114ea664f8b14a7432f3c1d88ada95ff2bfc63683ab17e94e7e28984e309254e6e27a848917b1089e19d8341044e3a3a48fd1f5123d4e5ea3590c0a72b2ffc860534d9b3e006460642d3802e0b4c1cd43e5940a1b7425a840907c94d1609782069c030d9c4c38e00a49b49345a683d316712cde59b8aca859b0b341cb4edb9db62d82582ca75148e29ec58289eaa04f36fc97c919c96a7294c1a78a389237005c48d4aa395462d4c1d78b3899932c5c1d68b60966f33249a64a9f966e2a7a605cc0b14b938061b39345149d2cb65968a0e966f409c1d783a1166d2a7e5568a9f1541229e453901b05da423a06fc0df16990b4e13d82d30731139e273851297ab2f545de41498292380287bd0f71f314e4647f84b4a71f087c28681d6a0db184c8365365842e294a600c01711ce1ba49214b8796722e1c11b8c00a69f02ac13f534d982e2b541d48c54a693124409683f491ef23dc24b4ab995722f241d78bde89c3138424950f7a212015487b5345874227d21f0c78107c214aa8b7d16f14bd4d061578cbe907320e41185323892a4c8a99ec7930e8d109e11187671d1e109a991c9211f92)) (q (ReplayFast.packedGroup 6 0x2ae60e792c0881b03bc206416182c22ae28d4c039038133266648b3a9f97191c7e5518983fe4872494c1f31252074a6f7d2e91bdd446697892991c6d077e983941f03bd438617582ff1ff91d6e5898b2f074e2d1a2fdc4ff0eb5042e32085fb02152a265448a9509762a6a86cca6f258e284a6e6cc53189e1304529427984f237341cb42cb84f20e5c165839b005607dc0fc80689f9743643258fcb054e438432b50d99f960a9c72c864b21b243547c290d72182432c019947b133e5082873d0c504c23dfa86cc64b1f960a9c87087e521b24cd2870c7951c3e485c33f9278a1b33f2c325842320db0a9c72c50238ca2484a7e5d0231f961e543258e1f242e19fc81bc3490de5408e7e5864b20463da43ca864b0dea1adca4850239ed24e5a7e7c0cf018e247a5accb5b16762a945ac84fb09453f363b580d09f97192c7e3cf6922853c3e4b78346977f159c8d48232905320a44e94b31977e03423edcb1716622a945b087db16b5302e1878f0f062d2efe052827d0bcd19f6530867c88fb11f424943498d320d1e1a48347177d2b3ea3590aa94bb005c1e38ea70ece41b4291839693eb2b2c4c384c10411261e4c389f514ba0e845274a41a06e094c7b74209959e0822505cc0b1482282a38bc5e30e2d10462d684109d071a7c1b246e79d061b9a7b2c7670d6641b279ec40900d13c167828f3e9e6709447b04f0584c23f7274ecbff21893a5e92b8e9125e939e607792b29c9f19ec2ab4dc39eca5212209ce8f068110467638411082616441a04d8f8c42363a4cfd27b04be267a6c7c0f105452b7e56f8f3d04c6095c7e64cfd9d2e108a66ed42f18f5336603a89cc8d8b08c42c686c499973a3c19e4bf5a44645725e1c55f0aca43825d9c5710b6d2cde4a98b038bbe178c1f64aeb94c222b256fcfdd1e7e096c7e34ad39bee1d9c1f14a1d83f20a8a4eec84f0d9633f2341ccdd097e332a33ece79096d14ce34185330cf91f0e07d87c3266127560ab8fce934b13e4989893b112a079c4429280933f09747da436197d22c6426089f6868f0d841a343498692267c510834f1439267e1b38355176523964c792b28ba34acc00e85d0915b450473c94be904b01bc3cc4811a2f2450425884b30b2639e2405c6b927ed1f9614682471cb209240b694e28fab183ca3047158b1216e2097c12f07351b9e85882fd21b11b6609582da8ce7507c8e444519f962da221eca9f159a53b42ce8208876751b41eb8f0519b10e4e36c8c5486332f0c1d18bf485870e7c1d68c3485432ebc1cb420995be30841d48c7282c32bac62383b115a503ce07983c906e20de434c80f307920de408887730796022490882ac81e703cc1bd81610d3e1a843468e7105be0444044841d06f229846718435293210f422e864d054e19cc1048bff08a10826140869f060e19d416f8319246e260c1a2806b00b64ad4150854904fe0df44a8839307ea49fc243936909ee06cc1048bff298e1fbc3fa8811106e0b0c1dc83b309461e0ca6d89dd133627544d2899e8ce70b7c0888089083a29845ff82871ada338c228d4152232450a21ec1110112107400b8ce3055a11a43f28f32886b191c684944d05590586079837b05be0444044841d06f229844c1801719c60d140b0924727f60554a6a87670c8e490c9608edf050e3a3c13d918882c30444044841d01e60de4530923711ee0dec4c181610c7a1934979823082c3514415640f38222022420e923719c603cc37086e70d321a1c34a837102c2010c91e94111c9e0ab41bb863d07d24b6a0b0c0f30dc21a641b8843519c604440448983246e10745308161055a18f4a46845d087a191c31286910dce1b1c00b8345050e26e4a5d8577236e0e3c8748451235a400a228d49920063a742cf88ad1166467487382fb204510d60888089083a298491b898319c601049f980810e2a393a0b0c69906e21a5400b82a71cfa52d4228948d0e1a0fd2079c1110112107491b898319c63ce40798371105e2984156846928a203c49238d8f086903ce67181110112515420e8983002e0d1416f836f01e604dc91e924702aa4b0402c8221297e19cc15686470c9a490c143946704ce09ec59b811101120ab422e92d700d62d545828bfd139205845ce818301ae08dc148880b0fa919ce088923d00ae0c14021836f19c60224a2a8f39083a005c153951b11ca11a414182771dda2c0c49092db1b8619ca079cce302220224a2a8f39083a48dc4c18825055a117432695092486335c2718edb044252f428a80f2904b0444153846928a203c477686b726de209432d9232a9b3458c1434f3381e23ccc14354d586f60de40888ce3055a5364a6a82830ae93cce14c8f32aa3f1a4ca2a8df6a7e7260c02093f301a1114615684691dda11442728e76a233416412a9118aa37044491b8ce300860c2c92380e91e720a8aa81c29f068553ee6408c3d075e2b8a622cc450b3a310aa7bcc3518aa0e8457c4aeb875a0eac57554bd892652e4289939f297931b660e83a718d930a61cf83ad1b7230da60acc1518522f7aa76ca9f159a16745674c31986231441d18cb8a823020402d923701d21ba400b89191cee0a8c2f192da8faf50443eb54e58f124c0497854e1989e30bc1d18cb4a9b7128c5d293788fcb35b415692371306005c0208281120203a43f28919054553661568379002e) (q (ReplayFast.packedGroup 6 0x54c0a689271b0506c611091bb040e138c1b18013005a06c426587d725b64a2c4e48fd1177215b48cc884910a6456c3de87f920f602d421690fd21f642346c98f928667055419944ab81d6116a094c37906f60f24255812908da041408982a50182342490384630fc20b7c0798017050a17a41a2862302aa374c023892709d605541e491bb1db6525420646238a264ccc99a82f9119e503c2ce945889570304094837b050a12aa275c307298a25f4198951a8957268c8a44455a516522a1e6ca9b09fe27ca094c3cd018204a41c3845f054a03cc142842306f60de472c8475070e115424391792a3511563f0879708aa05549798f3488ab0e1c28993332a350f360608129070e1f8415280f308aa4d5418384231cb20f3222ac12901820e1c07982a50846125c72c837b060a0f361bc8cf72a3504a6060838702510cce06e92028457283c50384f9141103ae0758942825303cc21180c105061e5c15683cb0252324492c824b2282479414e8e4d298a08c41bd8315298e139c75b4129855a0f2c0608797025215cc1158767298908ae15683cb01e6108c00b8283192249646bf8e4d105504a615680f308460a0c2478497025208ac3b4833313ae055c1bd43338cda04a415683cb002e0a0c1428595053a38bc2348401090a13ac6c1820702a60882115c2ad079603043cb80f308460a0c115876f0cd212ac3628e91065a0cc419992dc845703cc21182ad079603043cb823108aa11a206fc0172a46054c49340c18182188c231846d054a044c082905b0bfa180c0798285088a005c3c886911f92547438a811b08b6037c3b687370e1246ec24783cd090a02b453081d706e20b7c63d8ae318f213ec11540df8f220d1444f84150cfe13dc06f505b802e17f43018921293608d4127951d0b16496a828cbcb15aa0e9460b4e6ba0a2094c7c747119b661062311c0c1002e1e4434888bf0e22112444f85fd0c06248414186231cd63f96a338c909cd7005c648892127fa38bc7358d9f0652538a311c01701821e4434888bf1266193c22487110d8e17f438c80f3050a03d4152845f0c46105400291c124ba5352735d3fd22ba0a7c6cf42d185a2493a060c0c10d3e0dea6f7c4bb16ad03061bd80c10e7a1cdc2fe860301e60a0c6f78e6b238a3242735c46d002e52ea6f7c01716cf2cb41bc40c18c0603cc14182850bd244b424b8157029e0c149278def0b3247148f485bd13ae030464843df998e15ac11993c7078108ae5ff905b222a3e94663825307be08aa060c497060a268c16f8017068a117c96b837912fa0d0c5b38425018239ac99040c1950a18bc46088c310da2114a368b5112ea4ab40604def8506125c182814f02ae0a144d1912d091e0b7c30180f3002e0d147f2846d08d2108c9f98401080a113c73f8dee9cd753b497487749bdf2d64a0a8e6b1bde445a7f2d24f1346005c1528113020a15341bc940512fa4dac7f28207065e546e8a1941520c94dae5b383431cb2108c9b553d1a7a2464a488c01703b244e48998153271209144884e6b939a32c453a8ca11cd632caa81cc3d07562b8aa76cc5117121f54627512d8ebe44b2a71c3712a060ab2585c60f0c1a2c2aa6dc43b12652e1e95284b481bf093c06f84a3170d4976532856924b953561278e551a911c562b78714a98f0f2414e832f0397072c0e282069ef33de4129903e9ec33d8412a8fa6a97b011c0da54bb884635fc64854b5a8d63f7aa46d46b00092cb61e486031659521605888fe80d3106c0344f7384a63dca648c2ad1733363c23448cf9732324430788cea8f7296c54d83af13e5519e11a824f14a21f3414f82aca1e711a46c1c40508ae113c6c14d7fa282092c6bf4bb58cf6481a511ca2316f62f745e4890b1769422e00b860312061d125dcd08b05de43ca337c66f260d2dfe5e78bb916fe28ac4858bf28723081c1c886d8a8c324041a14fe9836e3fa240cc8191df551462b6856b0ac2448274dc7691d35488691090eda8d643b22d1ce8f0b45329665282ac98db514461bcc6d075a0e7c61b5369a6d251b2a29ca1f14620e8c510545186322f3aa26cb7528a62d02a17c60f285150862ce862ea823117c57654078b3a47329fdc1a509dd4e162ce9384a0c30ab465284689f573eac1299060a0b33e8c1299058a7e7108c2018468a14b07649128ceaa12342948485369a52618ba4b5c01705060a1418a8493092e0ac49eb9409240625ac2898933244e07dc920474b8e9648ba83dd3cd017e025483d53318926076c4ce47a981ae1ea288ecbff2239429617e82e721494b6e96d82fd05ce428a96dd10705de423a952c7670ede1dcc41c4a35946a0b62652cd8f22823bb251dca3b15062a545258ca515154526a7d9148a53302bc1c7827ea4f70da44f94775989e1dd4579524d8e26501a2f0c5e123ad48f60e681c7119148ce5888a9d07422c4a27ac70d09e93c760fc82051e392a8e285865a85f32a8c92642e58b92171c83d42e385c60be41728ffe85c7408417190948233002c103811901d600aa053c00b040e029c0154915814e2452872c1270ea53b46333896e97f33b44872872721b928ce519836706aa2fe2519ca43069e28ca38bc38f0e2d487644a826725493d9635a8f64966b1e5400b8b350ea510360b6840c96cf07fc5b3921c998b3314605504b813e412a8d6c2fd2191) (ReplayFast.packedGroup 6 0x48844de8e17a96a41ec3de87bb10a61fdc6f98e1721dd06c60d884a3182d393634587330e72536a717c2f3235938ae55f8ceb1fc507ee2fe873d28e106760fd819c96ef4d8c55f492da75e24b24dec9bd16ed1c3e387839883bf458c0ef438d81560e32713c41d25dd386e0d2938e96b31afc5ac4e078bca4a626ffc0cd1c350f961f2947e91db18344764de78f224c8a444cded111137961118de68b6b199c2da4da58e1a4e6a256c1ff22f507be2568de4833b07bc0ce4941a61e2502191c0170645364e3c891be8bff005c2ff4d838c12182c3f64d7f957e38447f14c6d9d5a4c1a635c1f703fe521260ccbad037a06ec7df4bd381264f345e9826e97ef004c7334bd582a60534015412f85b204bc16b41d583aa067c0d28484975b401c85981b91fa92ea60938e110cde0b524d8d189067d03b606080ec8fb744cc89c910d03ad19ae2a586bd244503b6335848102aa03b2335c31709030304240441f846a093c20f448189020d943ed838717d22f9c58b859d1d39120607687db0fc212047f18ceb03460a0c971922f050a0a0c0768fe3024e32449238153175912063ed838706ca03b414281d909ee0a0c55f8be90bd20b4436684691922120463684a317ee19ac4d84481a60e252c240919b11ed2d0e5f58bcb07462f0255fcbcd27a636923edc0c1157e0d9430182830fb60b446488be9248e49245a1899e8fb70ab455f80ed261a3f8c0a987da97231d7c9524abf81da0a14216466b8b3a1df2270d09b0845109e23483918836116a13ccc6b172103b606080ed072211a47f182790f2e342418b8283055a363c1e58621084e389c643442787963f8c3cb83370462125c2708512872309e406080ed062e2fa41c380c125161b3213cc2ad01da180c2fe83cb050609e423486211b1e109c3e6849684f3180c14282830796030407683170442005c1c88fe308d203c4095804726620ac413c4481a4c6076c4084391862e0b441c8899f2492370a1c8c31717d20d945a1924919210b461b2836129550b3694592d281db0ab433580ed01820b343f08797070e0b444c88513091e0baca4984850442108c8c683911d8d0b466758ba8859b0a0c55f866b01da030400b85fd0c063a3c6d99271059a24cc1208c90859b0f2459e82d1090245d490d87cd059a123ca188fe2957f03b41b2466b81da0a0c6d9927122da3242166cbe90a962cf45a186cd1a3652ac2ce8abe81db0ab4076865701820c3c16382c9024e0b7c00b82cd1a121e5c0ab82830cd6043c4fa897797fe42aa335c9191bfe275a166c0ed01820c3c1648127002e055c13cc60312662464120828313ad03b615688e301820b7c07687e1070e302c14189910a2606340878b43152225da0c6d3d520c103b60ab80c1061e049c00b80ed050619ac166818d04f224cc12189d68cd70c3c60593d70cd63f942474bcd85ea0bcc17b90209773007c5e64bb79a124f5473f4bad802e43cc21143918792092c19a8337053a0e42171c2e326752eae86f90d30d96436a5d4cfe302521b345f44b77a5fa32d25acc4070961242e5128bb717962df44858be6964707cc78e4abd834202c2559c4491df12a6e591802a949f530c30244ab895611a250ccb770aad285e1e382d4835306a427a492d802e19444964a15891e0bac24244bb942e285425d8a18942b285c5d58bac8ee31ccc39c877085d74f7424b42e985d6441c81882e92145283e247919325b528265ff8fa485d70bac17f82f1211d0bae80082eb2035003e617800f196912ee25d84c11429281e182950e93e74cbc64149e583ae48949a7426b86fe09aa4b9d46b204925ae2a5943112e5250e06380cf005524f60229213191204941ca4927a426408c09181250205233e40a9460885b14440ec4405880a10b2462c1f903e6074244fc45708451f6e8c9881b291232223a5d19b068519b6195832d07230e4438f82068c6b18d433647118c1a183c60c8ab3075e2ea2362c3f1093d19b617e8fbd04a641aa31ac2fd04c209547b644eb97fe43ba199ce07073e0eb452741b1874e0e7c631414984aa3d32094c6c5118a24f40a440c183620304a0681b1025203040798283050a1f8423682a5022613ac34c836f06664522275c46d020a044c2318d09002e18d41a294551e724edc2758669260e0dc447d8c1529162d2c715466985f20584a4544eba37609248ec8e5914c2004400d898f08b644d42ec913706c506c606081b105be13ac3a58bff000913ae09481b106de03cc21191410d324edca2a80c105060a142f483450fc232441528113020a46ec199896b25ae0c141cb84eb15962b345d1860f169e50a49df44eb884645042f4948b164906c609480c101e6005c0d884eb1a121f8433486eb12a6502c1b8466988be0a9400b8283084619a431ad4050c6919a6082811328aa4edc8dd8669260e0dc447d82db0d72461a334c3450cda19a455e86c5283e279422a84a316251b1649e8bd5118919a6a4586691626533c58c466da76e0d141b8866d0db2507c22a8b588cdb33dc388899c8cd3522c9108b1d163213fc54e4623a9161f6a275c1b1050632420d8c0c101e608d412781b1054a39643a58422836304a406080f305060a14156829d046a093c00b83451a121f843a584690c6a38bc2119259088a51548da844f23ca0e5c0d8842d092e267428690e8885b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab413a936710b5239e00b89231bed1d1e39d87350cc6393a2d7c5110c021e4c00b874711ce16bc55b419f83f2067c42d4c9181123f2a446c88d2331242e5bb890a83af075c0d08bf28fb7005c3ed41038246040a647d3b925f20c0a2d3c5a728a9323682b82ef207928d61bd866d97e20dc20a8c151008d18de3368a348a73150c29f85388bf31e4c2b887330bf218dc6cb8e4e990f107423640a78556029a633c36707ad20661b5881893031e2c948928e830f130410b8981030d317e0e78926988b106c9e24c37a3ea0cf4614c6670aad303e1e488e296eb4ea459d8a0106ba2c5a599c9231bd12b5e2e48270952b3c3c1b24a4ba07247a23d0c0390f41007e00f8ad693df0d9c4f78a9515a2292a554cb7516662aa4568cad1194d3016a1a8024976f0094949929a95d32ba4627821514e92ba610e936495cb00146ad8eb11bf52a5e34f85368ec31d8497b4a498b12106c54b4559806215623cbc10d08d90bc61788d8c89d318040604331866209221c6cae515d102ae055821f0556033415281d91bfe374c71a8379062a0cb414388310e3e14443cb40ab8556005c1c6810d06f20a940828113062a0b1c194832b065a0a1c0238207106202ac38f8a490f2e2edc274438d854a0aac1c64a238556288a5fec2ab12152f5e23d8a7c979f2f5c5158215179d2fce00b8bd487bf0f7c84b491b843e075c0a5815112352fae7ac8342976f10245db4bd7842e0874510404ba24e012c7f34bd199324bc45cf4bb791fe4dfa5d1c2ab18bd1f3624b8493237614346ec88ff09091c5e29187170461151e2de94650a8e15bca3c940d12421f325cbd2d51795246e48d81ca905f20bc8b047698ec21da43a14b6b8ace4a9c3a644178b1a105a5a9ccf727121062025c04b22490e361c68b48962316ac9948414961b375c5a24b0584be09747d341fb8e7e07ea1c6cc7f172a511c61e8c7d15c6183c1b4838c8e3f02ac38f85e3172d153ea818bd68a8f153c2a385b895b315b48914a578446019c01541f583ea47da527c01712063be2524d25f241913ae80184ea94330b9c17e8f7a942f2fac7508be48f031e0496a8b3a905320a45a649cb84a241724e2d14715c6476c63c43df85de0f7a4dec4491bd125fe5af91511bde2d6a3adc75f0ece482497d44e98d3e0c543ad849688871ba4a2740ad815a13a422148c997a2128c5f948c599664a3c64c478195522c345a0878116e120be41492e9188920a6647859d19190e36107923a8257081c095838c8f53005c1cc8ced14311e0630792968e970c9446243c3864a0f0c10989c48deb2c4c96a8b1889cf23449384393a36e0cb4a8740a7814e20bc1bd42c385860e4a1e1c325118a295a1c1c7810a5903b656c8c66814f029c0ab8155060a1174153864b044203cca02842320da03b47e6838324220f0c1bc40ed814e0c1432580f3084641b415380ed06de0f0e4be951a81db00b405382a7050e099c32580f3084641b4a02857502aa0884326845d026e0d1400b83792a3e3b9c9088921117e106413d800b031e1bd496b8b0516a62ff4607948b078620a45d1818d0f51029e016864b0aea18f4326845d054e125c00b80f3280a108c66b906d014e0a0418a80ed065a0cac118874b1d36139c204923c89cf08849d784e7119103b61bc8ee72811029e016864b0aea18f432682a70926029c71a80ed062a0a1ca1889bd248225fa053c0f3008e192c211906d0c9a18f4a02802d0aea124c24b801704420a1c18a919b137a0cb419582310e96029c74d84e6937b0de445f93a0936343bc890909921021a0488f48f7804211fc9c846bb94c21aea3a5c3c9046223dc0b3874a932f1aac72948c58436265a3ebca17190d1d6e249850b2992466c24246f58a2e146c28e8cbc8d1b13fc4e945a98b5216542114135890e04d2322c395102a292231cc9cb1399165e5dd8e428aa708c42cb870c87a72f2c1e98be48903053420f44059ea6098480e418d930e01d4414402d805a042e32380c081db14344d1402d8c8e0a0c142802d080a03b42b9869f002e0ab43468919070e0f2c527818d0c0a4f540859061249a450c96989f5133d06361568155118a0c340c68337054510d62fe8d9e880b00b434c90390852190415680170b6216ac58885d9269a4f52166d399180907d612e825f1f7106c649086f50b5633520d4d2d3159d042e20e8434805b07d4016810b0c8a180431c864126aa3cb42a994c1140a1252085c02d03ea498414180171c9a3242016c017021607d434882ad079607d42b982832a421f84a0d93d50bae0fb401688f52816329474b8434805b00b40fa82850fae1d7c016848103ea15cca0d82ad079654842eb83ed27aa1f8468482850506005c27b8487192210d4830881124b2107402381a91362144c4de81b3059a10144cf92d3036230da202cacf0eb62dac61442cd9e760bcc9d48e16805b07d42b9941b055a0f2ca9085d707da12349ea87e1050a0a0c00b843508d21074016840505991f5e0ec82210fc2342415683cb0ae60a141418017086a11a4648841d00ce10048f38047176e4d22240c1f50fc210d423484010fad07d63238481002e399c2fe86030f2207d2733c4810de616c49ea82ad1623106ca254a9b96222c741d18b12937b0b3c54d489fa3124692016c89f0846005c24584052a2208841b1802d2516) (ReplayFast.packedGroup 6 0x53dc26c89a90aee2bdc3ba8791097e1a4c15592bb15aa1adca6883e30b320d14970941115c515de2bb8ad489b32b542d084bf02ee53dc00b84d90c0617f408585f592420f8a26ccad50bea05dca7b84bf09b22b4a2fac17729ee12fc00b8611294a17d472e46118f221a4c30185fd021639d22fac4f7068a128c3ba45afa67e27aa26ccad501ea12fc0bb94f7021616bc3ba846d11ce13622d7cad502ee53dc60085a1986615de4f5894515e514ee35c83e289b330cc4a289ea897f414425f8ac9073e2aea25fc3a107562f0207ec3a501fa30ca1d2cad5182e0e945e5817729ee005c3498775097e37dc9218ef9257617a427b86030bfa2484a3e859909b21df44e144d9965a29441e593ed049d12fe61e817729ee084600b844881fb12fc3ba82ab138605dca7b860115aa0a9c5c480fd1892117461e40fd81ae1e1c108861101fa02cc0de8287243a14aa07ec0d701fa1f1444d8e3714a512fe95d87750d8e305c4b1817729ee4ac4a1584bf0cea294c6e686571c6e4e1444c88950bd2158c46a88850e923a5427b86a90d4e46842e392b70a16313225fc6c728561dd43638a530cae16ba0bbc177199a2b52252d2171c3e3aea233d31b10a50a7615580c084d3175c1f642039f9616f20bac6410e29015602a90410a76094c12a8f7b19c6429a04dc44508cd025e0338a4880f7013403d407980b6460202ac055012e429c2c582a7054a03dc854856700f23dec018809b2332427204dc097214e162c02a82a7054a03dc85480791ef6026c7e98031053241bc2e48567051238ec424885322b21fe446b826f04664284046899d008a4aa40e481c3053903de01694868137025c2fa90a6812f025c07b8f7b04c20154152809b215200b41878fe31629026e07b8f7b00aa0a6483782891c121fbc8ac809704c21724136837d212a0c3c7f18a9b166648ca04bc0f71ef609842b08055053241bc1448e3d1c720a9c70480c10fde42a48ac85c909b209bc004809b012e15641348213260a05d485140f78b32015415382a501ee42a4085802d061e3f8c0f6c6f30ce103de02a82a500b60a64837828901e64224040804100863f4c80282f523f9015602a8f7b00f3044492387b880ab080c03c90a71c7a38e42bb85a11c121fbc42a8261006215841ed857b009a234c02a88471b2a4ecc07c80f70f0a183435584bf02c607b446088a5270617143f686fb16d507b643d81ed1b5e12922bbc079214e38243f78855006238f471c8fd3050a0a04854906f0b92396484f83db009a234c4238d952766539c10980d902c64c12101c079214e15dc7bd82030b43396484f457780f2429c48e908904be158495a8d6d0aee3f4c68387f10f3a168436990a2923b01e48538e59213e080c0798f7a8f7326743dc42038ac209841018e08908f1584130804d0ab101e603c82df0f732ffc84e407980f23f4c959801d213a200c20f8db280f301e47bd85f58f7217d485484d9100a21446f9909c8f731ee49da4803933a2ffa3dcc5f52152159c15287b9012a024c8508d6320dd1ee607a834d21391366144829909b117d6320853b04ba0304844453ba8d64272284c5892299141e2ed800906991366547906e828705f40a144cf8126200c3dc88b3158202fc1d48302896b120490944a189420ec41d78b1289432a741d68aa088ef1bfc1d48eaa85172ccc48e842d0e3206cc1458e5b21ae395c8608565096a3f6401c8b2509b2433486981d9091632148688c8b13b62124429884f109a41d443887bd111e22cc42380bf017a141c28485f50be6113c0068327099e1e2c29d86092196225423b84a1114512d648e828b218210b486b8719050241d401f847f8b923552145c42d096a033406780c70516144400b92fb0dba4e4423f802b00ba10247e5846c851710b414580df187250524b4c96926e512d6599842d01be144497d913903b230e424584b528292cce21694ae89b31c640d98b25219a13646479074964b025467792f925cd0b8e1718b0da1c24d1c8094ab3889e108a48ec91d085a52bc3488364923b144448e4923802e24fc71a491da95a10b6216807f251124163c8890514d510b6300807f08da24740aa807f019a0a0c30080df018217f430180170a22548c89b8465088a10b4238c921187110b61b2944721b6433c7ee90b51f1241dc0188d3708e101fe01680cd085a00b4066821f124601fc2889228924700b4066821f0c02037c06085fd0c0617a415289230e7e1ce43999139244a206c60992791ed22c92491c02d019a03d430080df0182005c0d985111346514455983652286439c7148f04923b033421648f7a5d2086c58647479ed22c5a2d7ce37098247aa255c0fd20160f0a192c6dd11ee460a0eac32507ad037e06f828501be033c06685af002e52bc2b881d5039e1d84348831d0b6e16240a6848b190a472425541d58b5e037c06694af1dd2075400b86df0f2211b42348923123a08c20eac5af01be0334a578ee90ae2005c18e8b3d23d216dc92487470b0e16240678017018e1b7459981d509212cce06681f30e070a043814a4f8ebe44aa42dc01716650a7614e8de481bf037c2b78571295d037e2d78511085a44cc89c8153029a329c08880df0036216c2db91d5149d329e2888ca70d2252bc89684e92725329e2168511029a054c89c91330b5e16f42db802d050e)) (q (ReplayFast.packedGroup 6 0x372c2cb90350ade17d414f85ef04d517d68e2858b290e088c2cc83450492221c1948283133a0a845e28bbd179e52745bc45978b1617a42fa8249065240ac6928ce31eb600c42cb45f98bd234946718f5b0062162c12483292056165e2cb88530ff240847658d268beb17a46718f5b1b960a2414c829f04d63fec2e480311a4a09b48ac87ef04660b7c2f78539133917be2c582230b6e16e45d7841484d70a647fd829f0512372c2f280550bde0a647fd8fc501260a24810826b100a21447e2858b054a0a9c07b9035191640aa2f7cce31eb600c44ce8285206a34942e4823323f209b22f2c32927d635cc00e87790dd6192492445a186fe40822cbd199205515660c0825d0ab11616457855390a237ca279c29905122a3c7fd433384b651aa041c33328a5016604187d900ae01646ec44d9846a093c9d7805f00c63762263cafb15f90cf692b833c892b17243948d548797492418e8cca87834eec555433b8f2a1bc215dd0b12106410c8578caf2159081639283c080ef0434774864b0c4a08143b6876501660a143a1800500ee125415d82df1a4e1fcc45983cb1e5e3a1c19d85ef1e510f2e1278255079512561e383c9101e1bbc5bb830f1536165a1e5c561049e15f4a0c4205840a340c14ec80f291908161e493df040a044407a8495049e4a140668005007e11ac3fb87b11caa344c607824f078e0f241a38b0f0d262a7c68b420587960814374829d1f960ab214ec2050dd20a72102c2051ce20a72102ce71049e08d43bb82051f961c0a19dce0f1e510a76022827b01034ebc040427b822209ec00b8043011202044c1802d00b20a1c0e481c30d2e3ba43b98ce3101e4fdc1f2849484f7005c0218281091a044467191390112491c4c1841d04f60a748d2833b14c25114184836528490a7689d8281091a04446718089248e260c20e827b2272005c26c82ad04fe18f432683c703460e64331848b053a1ea425984c689b30a04246811119c60224923841d04f60a9c1398111130609fc14d83cb091a44e4923881b0676022420e913319c6005c6f8845b0cb6122c4b884b30ece1d7490b8553098f238ca12427b850244e4899828304ce170413b85e50bbe09ec156845b1036189419d8aff16aa1cc48e891a9209912fe088802c88fb2fe485c90b30e4642da21fc5730bf21dc221ac56522ad0d865cb8be485d736a45ad42e3a33a02549e7429da4d2485a11dc25f23a102c614d8584815b0ed4a358f7f1c0a411203fc285055603042fe829d0f220aac8e2856f002e02c42098b3d0b6e1d9403f818708be044c0828e6105d6123c8178207015a50e4951941501fa2ddc99040b185560a743c88b3d05060a943ae823b00fe17f40c381f7244e117c73080b109e610fc5fb82df01fa25da058c1ff03ee005c2f482ab285a2854058828d02da2754485429d830e17a484587450a96162c3858709054a0a747638a14853b2ddc6628bfc847701fc2fe856f002e0a740d8823a853b01fc2fe879104774b5c00b856f0b3217a415582a50506471429288e306ca0d647638413062e055c8c4862f08be1094460889d10da3c0425d844b12e908067b9903a830f0a7439e82010ade061c00b82ab0bfa06c49244201802e1cdc39e8187087624cc30185fd04760aac22f82a5087649e491c9168830f1cf430180170bfa0a740d881870e6e044415582a505060b8c18b814f02ae2cb418782cb04022cf416e42e38bd20aac6a08bb5167a0f246bf8bfc8477180c2fe80170e7a28d47e48b66830f0a7400b8111086a4e1c0c383170403153439e80170e6e03d424485fd0c062cb447182011ed228147c290d5208e1f2c8604201970e080441c4187853a005c21a93870e7a144427b811106ca08ec09b84891ed217f43019397159e28141b08b65170e0eac0ad8b4113fa061c5a2423b853a005c21a938706ca144408882ab01ea124c11d83c7049e398c6898e4327b2096c58692328477180c2fe8493002e1cf439b858d1266463c66b847d05c64dec47c82891f0a4354823823b218110d6155856f0b12292c9038c0d08690e96291863686d700dca194331806e095454641ab8356489a196c32d06ce0db4610432d949a0da452142bd8ece1d7c21d8330846f26ac58c8b1b098e2c1a0bbc75f065a1f5a07ec4d902ee0e8407e417782ee291a0c4c02d0b4105de1b584d9097e05dca7b80172562062415e83790d261e441d283a1184a26f445f86030bfa00b44908d8b0796093c11b8b8483134ac425f836b06de30cc07e862d0eea13641d085f506d60d14260818913820aac95d85bf08be30aa0c4c075031206ec6dc462d89b203f41d08c2486d712fc0bb94f70d3e0daa2fac78901f90dae26c80fd074218b40bb94f70e9213dc2fa8c330d4e27049588c1706d61e2426c820b00ea0f5c421889d0f8e1aa495d82a711262e12354d201185d1a9e15582a50bea50ac95892bb1866305c1b5878909b2082c5c283d7107e20ec41088d523c2454ca6982bd051a30b2316c5f51866305c1b58c2509b2082c0bb94f70bd2180495d8611170a183ca15862c8c230a9401645f589b212fc0bb94f7002e0e941d08c250b42180c2fe85f48b431a4c42d8e5c89b313644d489eb0b422bbc0bb94f70aee2bdc3ba84bd097e1a4c2a68ae3092a1e4400b89bd089222fc30185fd1bce105466a45a182ee) (ReplayFast.packedGroup 6 0x1aec353913f0236117c0958305026e0d146a68db313ca13dc3d987d70e2e51245ad47d7933226ec4e689c922611ece53b8cb11972517c6514717a892304453a86d7173d0c8600286eb060a1054872870b06411a9e19583291dde20c2190c005060a049c0bb832121ca0e4c38b4673800a18ec59a4655800a09cc14d90e48417085c1058af2801f32cc608800f17c916b64808afe87731adc9ab41dd83ba257a1bfc015059e4ec2001c37f05ce159c39485c9077220cc41b91590fea09c400182328b2b0bec01d88348b0b4ffc8bc9256880b1904134c0050e7e15c413442b785ce467a136ccd916b507a680a8405203a07a47a98655007e01ec80f85650ce609b42a4919928d62ffc4248853109a097c8ad87bd1166401c15b829913060a0413f93ab1f820ca4a8789ed0b0a110480c45858b8e1aa46778d1f012a18a4218895725cd0ade0f48f530caa35b403d828684db101480e8585202e15ec0f48f530caa4ad414482991ff201ec80f85c9007e101480e81e91ea6195402d856507b24664a358bff1092097c8ac8d0b200e09b46c882b71ffd16160f48f530caa165472c841d0b0a16b4a8a8289203211144328ff88cab3fbc2028655203910160f48ce31ea507a60f4806b080a51aa0f4c06b28d6097496490070b1607a42c5880317fe0ca49f582df0492007429c82a7053e1f5c37592488ce701ec80f80f5055640542b2803f054a04447a98673202e234c8c5901d04ba4b24803858b22ba474c19481ed1baa3ffc36393c28ce704447a982a5202a03d472c8e551fdd01ee03d901d01123d4c70487f710a2320c80a4089822200b4044407b99c640542b682851f863f0432080c1200e15bc7a9825d045e1fdc3d886730b162a9c07b841b01ea01ec80b46739ea640547f786a72035141e14f92b284d335f41c3941b04d10cc634c9462863728c41d789e286274e7418d88e1026e209c9a0831280d31084034429d850e0434156424f8ce60a1a0f0c56719fd01de2b38558800b01dc0f080050216203ca35407783c20a741988d3d000a3ca4127882100ed0cc614e81e1000a093c11a83311ed251aa198ce1900ee093c3638330853b03cc0f0829c80ef01dc3d943c984b6141a0f0c1e10fda001412793bd104633e20f0c3c9108e4f7c41c8005277a345c68989490fee21440f04847907200149de8d172a16352241cc005049e208e129946a9043094c40ec56d007e08bc40bc7f710a2322a3f6c0b300ef01dc67a47e3a7fa239221dc7350e7610ea3ecc58b17e91f3640e8fec8f971e3498e47b98d764f42178c72505e11ea622791d685e30dfc178478388ca029c234477d89be196a054c1cd014a137c9f380a90aa21f32178cac305e11dde3bb81bb03723f823bbcfe922111dd610788168ee721248bf477193d2269a028c3db00a11db61978f088ecb1a444de475d880e108a3a5c78b03262c823a2c0170a26112434881871bd11d0e30782968e7b1e149d1473786de4692398c2b503b9020608480808ddf04349d745338c7a11b2092c7250a65040e09281030ca10c861908c408357005c0d540b18bbe02c20c3c73f030d1aae03b8c5e8d5315948ce46a780662c3a324c21518cd18de35e93ac833b07e40ce41778ede05da2c2c41d0b0918b602f882287871d2c1e1460193462442165c0170595111e00a8446876749d41d945d18ba245722dac5710b6917f600b88ce878f0f1c90744b9a05212e20f7c00b03dd17e603b89268543005c15042c385862d0a2fac89523c222841e287e3052e056c98145ef86de0a322f2cf5f18b912862508b47163a0eac556447198322eb47ed81b720190be65c582f880ff1804060807e845303f4a45407f845201fc0168471054a0a142168111270e179459d8aa516b637b46dc90b1037a3f622f2cf69133e1f94a0a447196ea195c7718afe80ff08a40168283050a044407a860100fe1ccc39c869f0d222ed45ba928515c908a627485e5169230f43008285050611c42a78c7f0b7a0da483b8e9d1fba431404983ab04521e822a7c4e90bca25b430086030bfa1e442f78a6b01be16e408d80fd0a9e509c4fc45ef89d21794349828b0a9d11c630084e912da180c2fe859908e2511a2f2cc3d05162b8c107860118fa17a494f85e5050630f43008c7d0f1a0a2c571820f07aa210445e896d0c0617f42f48d310c5e2e542cc8d8f120a511a2f2c60d18e913ce34a85b10de509ae135878d0f0632e2135cc510efe31520f6d02b28d607b48198ce304d63d6a0f6d02b28d62ffc130825f04aa3d6c8098ff503da4eac194899c83db40ac2f281ed206a15942f78fc5233221248ac84f28bdf17d46718f5b04d617ba2fad0330bea3d6c2f782551ada3fd22facd192055179601f902a84d7094c12e8ff504d6404a2c2c44f1b91141e2af850683db16140f681111eb603048098bcd062e09744fb8181206107b60f68f5b0bca09742f7d46b205517962c280c1202507b62c280c1005a2afc18b8ce3206616140f645a1a82645c41b54597a38e24aa2c2d02b28d6165c2c282611eb516162d085852059168620e8cac8b0b40ac67190330ac218942d085851d991686671903304be03cc80945978c9640ca135c26b054e165a135c58b04920ca402a85f9206a1904141826b0b423fea2cbcdcb053e0a647fd826b06fa17942d0805484d7))) (q (q (ReplayFast.packedGroup 6 0x3bac29dc0a91259000619980971ace00046a8803d1aee078c6c084bf19c633ea25fc51b0a2e4ddc0be887e882353d442f83ee80030ccca808333012e11bc000847310ea213c9bb928919f50cce19983ff8a2e31ea1fcc7f911950e9e28c851b0a2e546465043758a3a146c1ff4333816e0ccc75a8039074e3b5478a80b7012e078c5328f2b1092108442a84108667025c2b1851d0a360ccc210841b06ea3a9468e8e93009a0fe442e88590ff221d4440802f0a36145c26184730d9e3a7c72582331a0e094c16f82ef1bba263471043758666106c04b85630a32145c01c837507de5434427888f0a763af4a7c84bf1d9114ee01c83ef109a22cc4248855012e158ca8683750666108428e851b07f20fdc2e980090a6a34a43d08d55165606cc38c8dbd1a710cce04b85630a3a146428d851706663abc01c8375074e0fbca868ecf10922134775885511660fdc29a8b2b1e3e12fe26f8ca88667025c1998039074e0fbc0f1950710910cce04b851b0a2e12fc68e841d1d260ccc75244bf812e4cdc70444539e22146c28b84c51b8110462e98d44874f0dd404b85692a1a00e405b851d0a32106c5328411109e3cac775888f29f2113c1d38f1e8823025c2b4950d007202dc28e851914ca078c4278f151dc2223ca7c844f1e160e9e26f8c9686eb025c01c94fd016e3c0c1f7884910aa0dd4760841b1dfe078c77b4375a7d2174c77f84211a5d000628e851b1ae253f42398001006621cc67d8857083a0fe46b543338d96343c9f4431f9c0610cc74c422f822233ea0f1c51b0a2e078a116cb9126dd078e4ee8a64816f02dc016864708d902de2f4822f016e0a1414182ab01ea17a40608111045a11940f1837528f21c5407341e38a2e4f0429282ab0eae078c5948b7116823c3494f853b289908b628e8e511bfa16846ae40b7855617a4060822f012e0a1407a8283066602dc088822c816f37f46ae8e451cbe024c2b582fd016d08b62ec82ab0eae146428b822d06ea166491785bd1df21c246698a8b26fa3192116c0f5050a025c1d3822d063e34746a98d3e874f176415585190a2e48bc2de8ef90e122db218fd451231608b6a2880970a3a0bdc11687f7063e21446b595171d250cce15582850bd2025c28b822f0a8e044466383331cca34541308b4c86670aac2a3856b05ee08cc3f787f70fe22154428879d06660dd612f825d1a7d0cce15585470a3a0c7c19985d31d26320c76743339a3a34fc1ba8d22863f113c2088b26845f0aac3ab851d03c6145c22f8cc114fe315c18f8b62812f025c79b94ef097e3bcc1d38d4b012e3cdc75c822f1db2174c42e87f90c8e4614060825d1cd908be1d38d4b045e025c79b84531d66113c6fa801b278a0ccc79844bf9d720e9c6a5822f012e3cdca79886122b6191c42b88490ba6320c76c87151e610e9e944822f812e3cdc11784bf1a9508be1178f3104c251ac75c422f812e3cdc210841b0c7e352c75c8ed91e3603042b6804d0ab239b204bc3a71d72025c76c8d3b0ba5025e1178d891d720e9c2b3946b2a1a094c1308ef31bea025c798422f9d724b3c11745d38a3a146ca75422f9d720e9c01885670a3204341178d2704a6097416f8df51cda0a0470a8e8d23860b9c2e981ed00aa3bcc954832917510e9e6a583a71b123ae47468ce31e624b3c3a691c304aa07b4a208df4874f3ae42158ef3014a389c76c82811d1a38542e4803f0ace147428d919917fe355442483a722b2215456b800907f110ae28e85190b8e10ac8ad88491be524ce22f802c92571bfc60d4927868e08e41b2491d884211b248dc3450cae2bfc35c94cc922b0d1432b8331275124465368367188d242e1558df905560d9c1a78a3c920b44bc14f84148bab51ac7bf4019a072175400c941a83a30a04a2b81d091cf4dcc928849e827f00ec09f8232843308648b948e58f221124118433b82361acc19d48e1a7ee0ab23c4c00b27891dd63c488db0ee910fe00b843e91a72d149748b728477474411d89ca91a3094412f90688edb426412a903e800b00143b640ab800a02aa054c0050151040e0028102919f0014790443f800a10fa02cc00500b1129600284a4919b001448d4417800a105a1d2c0050749151e0028546915f001458848a5800a26e2273c00509cd032600280c8888700142214893800a3f32300c0050c01072e00281ca90f700146ec4119800a046236cc0050db1219600288d0908f001458144c9800a132241cc005294120d6002948e906700149a24831800a362a415c0051cf5208e0028e76904300144c741fd800a07f2005c00500151a5e0028696901f0014466458d800a16320f7c00503dd200e002882a877b00141de4779800a1de23a9c0050ea51dae002876a8ec700143b14663800a198a33dc0050cf514be002852e8a470014291412d800a04b228fc0050a3d14560028514882b001420a43f3800a0fca1f6c00507d90d8e0028362855300141544231800a08c2103c005040d1fb601682868faf044493847b3a6ae11ec7f8471780ba4602353c005044a2cda344c00524721d8a339c005122a09fa32ad2d51745173630d868888b305ac605432194a601d459d41779306508a095c5cd024e0c140bb86730dd619540958113055904ae00282830b9a1ba41908769024e0c140bb86730162177c30386eb0caa0a042cc937b08b2) (ReplayFast.packedGroup 6 0xde44be94610d4a236459f89ad11ee2d02053c307014d056620e8fca828f10747e5800b0556408c18580a680cb0aac0a3804500ca11740d893af0ca2378490894cd061605620d8c147001707240e1800b002e031c5ea40658c961e54155814700ca005c37693f70616408c0e481c30016119422b82a91285019600b86b5082e01949d741478362192c3ca82ab0a0a0b4c3b386b70dc2105c2578b23028e125a169c2810c7a192c2ff81b120da141438b8795002e1bb434c8695080e3a9c205928b05a5102e00b84651296103c1b882cf1285101e32587950dda1a642ff81b120da141438b8017080e119406380cf08ae0dc4a30890110f64f6a203c12905a7522c5a441b1a0da06c420687950c7a117420e82ab002e3f2c3c186e10d321a5475382a7018e033c1b888fb28c2106400e8752836310343ca845d083a005c29f85490b5222fc203840b03621ea434c82d309222a1c77a8b5306e10b4e35a81cd0556005c15380c7019e0b4c1b8440d88ba107431e864b050a1e5415593af0ca20a048368de10bfe140411892110d321a54206840724fe507c0948622881b005c52e870d0252144c53e948b21d9019e033805d08121032282d3f71d463f2a280c82b0f51105e3b386b7082d13b63f28f688873113c21c86dc899308c438684c889bb4e0436d4135826a0c521edc3d907b6444a262c0311ea9130e0678046897f26a434689cc88f33694a1c447384361e1c03a84c106da4a849688d5f0eb207ac0f29358881b10342324453860e28a221fc1110846044c082845f0016361c10344339ed202b2217c5710cf616e2215c01d0ef110468a5832687ff0a2415f891887f32d4452a84bd09823182000c0010be90e9e000915e86eb0004409433380021f9a18fc0010f4d0bfe00088a285e31b14476422f9bbe3be2116c457040d078e60a894b02c1051e43d93ae828b15c433185568233029471340b78ae216240a2406580ca007402281c30392046204bc43f0e660fb203cc017121a01e42a485871a12051c399823080f324342b894d700f2155a007c031085d000628c85171952025c00083ff090e146c28b8ca10a3a32642008d570c3225e4000850b22fa549c11689550d421eaca87800e812f0e9c04b84908153193411840978152025c000851b0a2e123424584ed09de1d9c0fb9357194102a628c85171951025e04b80010a32145c24580a9016e113c25884b30ece07dc2788ca8828f15cc39c86430c09040e2c5863f290d04062278464816f147428b8c988153146c28b8ca081470bec23c40998ae2142204bc48d000101e62eb83ec800301e405180330132000405180972a163a0204cc0970ad24664427888f016e146428b80990a021c9c74540a38666359c04b80b71d6a000475494f11d321c8c05485190a2e040428281b32552028a080c097016e3ad403c88910ff247fa051c001092d01e6054801700020ccc05b80970a32145c03c8d671d6a3aa468e872329e23a6449681b3014614146d183f91121028e28c85170366070c0e485050a2a222c8ad8871014611cc0808e9e80f3051c0548017000202dc0818f231a7201e46dd803f08223b9405292a9038607240a6851e80f302dc0008f23012e00f42088ee5014a389c7648d691e3e108403c8deb06ea21543b94103820602dc04b803f01323c52081c0b7012e040c6a2803f03c6338c7954103812e15a40814147812e15a40008333016e36146bd8103a9f2223c42783e6815302a40868333045d02a600083330152040a04cc569013102a601980a8820704346b340a9821a025c2b48333016e36146bd8099911a53e2000c5190a36145c00081031d4a02a40a38da30132042468e817d151611ec54140998132000404b81031d4a051c6d1851b0a2e232c3f787f722b6220c0519423098a3472051c0a501460c7a0a3c4890153025c05b81031d6a3a7c329847310e2231c3cd8e728133040c04b80b71d6a158c0008519039e368c739872505fe026474f8de322ed02660818097000239cc0e78da3016e3ad417f81b30132380c1788e21019e031c0668017038e073405481331d3200ac21984d9001621846ee8e9310ae0dd204cc2ff0e4a147428c803b24ee02643f787f70fea3a7c8ad87cf11521df40a3879b1d32003470941038002025c081842b1a6a00cc2298db70a7653f48bf8ef71092137c42a91cb0ba6113c76244539a6a00cc04b94fd29fd10ae081800109ba10aca7486aa885710ac04b84c308a634a425f8daa898700cc01e8d0088a70aac04b851b0a2e078ca7e8a65109e220426186cf0a8e12fc2298db11b3220e49f344dd8206000421584dd1a524b342a3cd01012e00f40f18d3f0a36145c8bf94fd1092213c69788551102137c9f384c32396150436386cf089e345469183751a0a185422e883889bb025c0199377097e2124a7e88550ba6151c2ac8dab09ba36c22acd2cd1db910ae04b80b7085600cc25f841129fa5412215c0b7085635122a3cebd259a369a29dc0b71e2a36dc770803d0821040e05b85471e2a000408480170082025c0818db7007a53f42088ef70a763b82081c0410205151e00080410a8e040e0e7810329d205622a3c547016e371c2ac842b1b5515660008109002e010449680a90925151e04b80010212005c02080b7026e00f4a7e81e300b210847958eff0822)) (q (ReplayFast.packedGroup 6 0xb4141811100ce450c0fa899f25a602b44fa941f14f902b606689a280f712ec1fc942f1509019e016818700f60304033802d08be0a0c27b85e90a261f841608d09091a1224056856f144e1c3424192c525ae03240e58977054a03720e5c02d0182044403d806709120a0c2898d09091a0b04056856f144e13d420d81f712aa06b40c792c50e1a120c3f0890d0b32117c27b85e9240e007e00f826881930b7c4a7401fa5ae04dc06481cb05be302c4ea830f0cfe08fc157877b01ba4c8400f89ef18c630741898ada803f0ae496a801f15b909a654f8acf0192072c60589d5047e1e020e5c2db124d03269bf91a513aa0d1a056c6f301ea0444211845f05663da4056836511c60b7ca0f9179153e2814990407b8182019c016845f0506032439f8513283e10142438111084603d41598f69015a2a7c5008e1d1c4601ea064c02d00ce117c06092d7050613dc2f486110226041455f83170396144c3f08d09283e1b6406e939f12ee032454a41cb830e00b20e2c67b0b1a108a06ecacb159a1c4431585990de610f2033c067005a03041458d0905821f8415280cd043e117c14185e9020a0374a5986f3260e166420d8a27157a071471a9371297e3b6a0e2c4f7038a072c06482690db22a547f1896f11922f3c5bf84a3177109a622c92de81bb00b4082806701820a2c68482c10fc20a94066845f050615cc1348c6d091a087c08880f51c6a121c2148d650846138436c9257152a02b2033c02d01820a2c08882a5019a087c22f80f509ee17a41679261080a123406e9245098613842118a57036a02b403383590a4a28145858502859f0304016828b054a342427b9207059e37fc55f831717d20d945e586cd09460c62167c21f022203d40e2843f09c2032447180ac856f0974859410983f224a202cc2770559003e80483c7001e404402c863f04d20f0a02cd00f0abe01647df800f202202247a88c8310a61fe41308d0680b30adc007c0591ea2003c167900e801f01647a883c7001e3efc086900728d6094c7f684d913b23fdc2e48bff24ce0eb419089c280b30f1c0078fbf02120cf4807842100b10cf60078fbf0082382c2cc833c880f1074080400f801e3d44671800f1ea2401c01c8565078e37cca358bff116221343e682df157e3ff426781110cce3fdc14c92b50a7e164c21d88e10d45003e059800e813703d404d407980f21a2c3f043c7878e0f92007cfbf0bd200dc804946b07de2ffc00b826104a6214c55f900f1fda1fe432585712492401c1438847001d0f9623881d904150f1e8069009050a404414090071fee00fc24a42b7850a4042007c567005e003c93b82b71fda07b47fe858b18510f0e55f8bfe867b40243e6946a85a717040e042cf8066119c1f7400f8ace003a166c6df10560512123d18d0832164419e4245859a2ca20ebc7350e7608c2061c21f25fe005c06181d703b108662e7926319b9082e2bb8af3048a2bd43c589eb154a082c46188450c922b52105c20b15ee2bcc1228247059e27ac25e8aef15c6086449286b7068a2bd43c586330b32526c16984a315a9082e1058ae3048a2bd43069410843316c434a80c10ae9082e5528245135227ac123834500ea082c10c8ad4841727ac03a8af3048a2bd457b82cf097a2bbc35b8ae3041624949319219158a11bc23d86d715e22ac44d2862111ca2be2167c247068a2bcc9748ad4848f0b3c56a89eb048a2bd45798247158a0d4477d8843113a2b8c105878b15ee249425e8aef0d6e13cc9c9852b05a713dc53e87b308f62d6438642cf859e2b52123cad5048e0b3e4f58af325d20d9c552424795e627ac105824515ea2bdc25e8aef15c629848bc933324c639241f8846f15e22bb457c8a7d0dfa1834989898b09b62252122cae3048a11745764245855626a406c8af315aa1e3c2d78aa4843326a457a878d12b62bb20d8c9fb06a22c7a0a7c6070b320aac63e8b4914be4df461e412f9a1a28ea032cdcf0991017e3ca814f0c9604bc336812f0c96019402f80f30845017e3258065025e18f402f929d029e0a9c0d8824506e106c61a2824714c241fa02fc12f0dc2192c34883450c7a0a9c0a780650f2a005c232904b00be06c48c086691692033c4a18371291651841678c148363412c370801701de116c34a84c880bf412c370801723b2092434a805e825f0a0432593f70d66485c0a786b9025e18f43ca83c70d6a0a14379869100ca0aac00b8171084601040d88b31125d06c613d834703620b0ca0b41b1858625da0b8c2ab1921056622d8eed1cf1053e32586990de6053c32587950d3253441b78281062a0564a0f846082b33ce43ca919b0ef1053e32587950d3253441b782ab008a05540a793af02e2051e1108892814f123c3b18a1480bf017c12284c908b5018603282ab083a106c22e814702b20184328906d06f60de4053869f0f05029e4449065291627d44a8913d24fd018606780c7083a0aac0ac802d068a051c22e841b00ca005c05981b106f20dec8dc828120da0a9c83280a7062a33dc5a9899b07f212ec0308edf0d3e035c674887b17d608643df8f19084a1e3c4348bb0814f01940ac80a706f506c60ac80cf018e019400b81b106f246e450286c307c906c60ac82d3014e06c2169c15900ca0dea0d8c2ab0786033c0638159068a051c0328017062a19d483682a711a6) (q (ReplayFast.packedGroup 6 0x1fc48389bc85ef0bdc48d8a5e85ef192c53a8a5f14a649d4421886d0f1e0aac4cc845d14de256c03582a7158e4362170c6b71dce1e5422483810d1e184c11842d998a6294c624911917110b461358ae914ee29d453d899914a6284c1d687b707a905de1ff9496820f041c0bb42cf801e0bec85b42cb850e1fb492942c18cb60a1a15cc37511410ade07e932085531a1c35341b1946606c459742a18fb225ba138c45f0b0a108a134c59707e90936094824b84e60a1a124c79508d108e634c8ce30de508be01d800e83db1ae4163880725860a943ec9216833b238c1a2903683334d6c1398a1c82eb0f8c3c886930ece161c19141458d72247a09fc1e905ea2eb209dc1e905ea505a098c5392491048e7b4947e80333d7c12e834525a6162c00b813b0ae200647ce8ec305be0bd417081e91eee199c40d913b066e048c2ab87130a5e04c200cc5710b1619048e288df00320fb209dc25d1f3e0bdc76141318b1615c400b86670aae0abc2b38bb323aa0fb47cb871310360ddc0f4811505ea05fc50f813f14422b4451841238b1615c400b86670aae17041a2876f04960ffc2ef85070bba1ee42e88f7100223e4c7cb8f9506fa4b8c04e828704e2067440281e90f9e0bd401d8dac821f04c49418df2813746941a3404f8ebe1d9c3b793070ea50136348822e806700cc7c2804f020e0a1486b8567009a1894860803f0c9635b4091404f80663e1408890b1021e0134312809b009e0a0c86b85671fb200dc091803318123e12091d0d5208e520464f855a821f00cc7c28043272a02ee17d800e813700cc6718f84809f00cc7c2811120ea013c04d86470099026e7ec90d70b9200dc0e090c0809f1894026c0331f0a2474236812321ae435464390cb0af643042af8469088a0f6c9ca8df31092212c42688550f3a22cc45583f70012013c0268629013627349bc8c4e813737cc42688b310a61ef4428803f21aa157c01992e9013638b483a82811fb242c43d080bb037a24ea04dd0d50c4e18a472b85eb0fd21bec35782ff112a0c9c4e1404d939e32c42cf89970be500ce019804d21ae0a0483a85c9218242c401893951aaa1b9c17d8729001e1234869404d850a00ce0358fd9009a026c019802c8137051486a804d0c82043c553904700d6370c860856d08d61fbc42a81752196462c04d9468809b435c03590c1272e370c12993951fb200bc1f7884d1166214c3de884910aa45640a290d50ace043c72b864b154e106c865804d027606641fd85350b0215fc93385f10efe0e9c38e90b08333433422283d1151e458c83a413ba2b60f6401785c7012a36fc3548cef1b3a4f84218879901f218348a783b10276066427e93391181045e08b932a80c3018421141cb8c8e007a0a2c59900d6267c9cb4123824600b2019d0c10ada3e1408782ab01ea0d3400485db0066370c553899e806704447c282ab01ea007c22f90d7218200cc0868fd907de214c3de94331b7e200483a4123821a044407a82a51fb243547c28423218239641e4904681ef159c86340638bee05142c58063049a07b407b833506224acc15282a713b2072c0f881f7044611b42d882391c920e744809245024508e60f680f70bee05142c58063049a0cd418889d9039607dc11185b11c920e740918ce3098507b62fb806303964acc153858b049a05bc19a80f7028a0c442cc88f91a35051603194df00c6141c2b88063028a1b94266414584720ce4118858b044605142f1882b02ce03dc031894303da462211cc5710446162c19c8231120605140fb833519da03dc0e585f7061a048a0f6cce3008d048e094897681ef162c03192b313b2048c0ff81f104460a9415380f703da2ecc143804512861a641b141ed80c627642c592b3054a0a9c07b822303e207fc2fb8123049a0cd4143804512860c3c1b141cb8b16018c95981ff04460a7c0e58571054a0a9c26685b90dca0b3421341cb8bee162c031824d066a3f8a0d6c48d03d1061e5298a7713321fac53741818f2214da0abcbe7179630145be40dd82f605f486940c9820e1a5a060c2d50cde0b62056ce590b1d01ee17d82fd03d9019e01d82fb1bb5007e03d80ad01820cc4016807b015a0b7c060807f1a120b043f08283022224cc03385e9050a1844089810508ea072c15480c90d7217bc91182af06120b1c37986f10ade106c3bd93d502ae227c8c48a15046a1f8c0d6818f003e03f4990897703020374554906683034db40c08ec281bb27bc62b8c690c622e3200fc6f30b3252cc96b80dd003e42ca064c1cb00fe01ec05680c11a120b043f08157030e03220e5c07b015a019ca5c4187805a0a0c08884290d320a9420d8baf1e1a092416540c98d32302a056c07b018200b403f8d0905821f84141811100ce02b406486f30ae65484332818714fa285ca88941f17b2122c094919303ee249ca0b418783ea128491040c980ce01fc01687e11a12030403d80ad05820a0c088841b245e24342eb82a507da03243dc848e819316641508fe30252285c7cc82b70f0102b60168111043e03341529133214a44e44938239049202b403480c2815b03d4219407b818200b403f87e10222019c2f480ad24c203241428611022601eca9190a5034a3f8c4b081f505a101ee1b292d7030e1b9c6bf828d00f5061e5f48a171755032603f8386815b01fc1c380c100fe) (ReplayFast.packedGroup 6 0x38fc706421998160b5a0fec2df1c55052e2c582ad05320b2a097c3690b3a4d841eb875511b503a6474932d0529026e3e280fa80cb238c1bc8032805b026c1b24023863a168a005c10d2792008c0e481c30192002c211805f08d9008e06380170386072402280e90dc6008c36e88ff083608b43c44023804603a437586e9018e073c0e18155091e00b410c92db03b62a1ca188dcf072500b637586e30dd2017c00b846d005a16c42d5885b00ca2f644b0911680470114063801701d21b8c0e7805f08da106c36e802d0dd2216c2d585b10dd616640e481c3019202cc09b834502aa4bfc2478bd5104211a403280231dda165c0758479150e056c48081fd0e1e181c0979091046e28244ca8a2d00ea5124515412f92c20bac31c812f00ea1f0a074c0c70392070c00b804506f646e40a5820701d24ed217bc46924c611b2178c46106290b463898d74803f0aac00f42c58b3a11ca15ac785280d0a160b68f3c800b07dc002418783ee061a137c0170ec90606348818084c700fc262423d80420dfa058c63b0161086616f8a0e83cb008422341a1858a0f2a0cfc21b1349066e468904c830f06840cf411d868a2a5208bc8cd1ba5039600b864481c70b7c6bf4073844a2292017d22d1e2e1b0435e8940804f26cc58a400794ea0864003936d14a629ec32e820a800f294c08e807304ce294c1df8a7505ee29dc10c8a7b0efe13dc6868007088a18348b192af27f64a8c37c847b148e29c41d1929b28ba210c41d886d104e0bfc1c5849d03ce1132003c21914f629d468684f700e6099c0d98ae914a60bdc48480070e521c6c94d884310761f1c41380270166268c51280e313320b444c88a470716079c0cd819701fe00bc05f8a01104a1ed2071c21914ea34340d284f72a45009e10c8a7b000e1c6c3948a751a1a069427b952314a629d494d883b104e210c3e3807304ce086453d82f714ee266425587b703ce045c509400794de01cc5298a75043229ec17b8a7701ca266400383a301c6291c0598273004e284a003c2f714de03944cc821914f629d468681a509ee294c53b877f253652dca2e883d10821edc3a888b9117a284c396862f0cea1b2c2cc8a7928aa25742788a7108de061c059855d14a629d494d883b104e20fc43c82f714ee182430587510eaa086453d8d0d09ee01cc13381b31212268c4c88a25148e19dc1c58d830a7a07940cd87b510ae12a400380be830f294c53a821914f60bdc53b929b0f6e284c41d8827296e1d4403982670efe4afc0f381178716264452340e594a629d410c8a7b047a4a6c42088bd107a22e46868ae905ee29dc3bf929f28ba18bc3a885990e5a19d43658a7912ba117c8b7407394ea086408b8073043e061c27b93091a1901ce0398ae914a629d410c8a7b05ee29dc4cc80e519ce2d3c25183ad0c1e2894509832315fd039617b899900e6045c5298a7514ee086453d877f09ee3434071929b296e517476b883d10821d4453788b9117a1cb431786750d96166453c86f328aa257407992af156645ba071c21914f613dc52983ad13462892039ca5315d229d417b8a77043229ec0398a6f0c1a038c4cc80d901ca1ca494d884310821f1c43691b305e25372072cae914a629d417b8a7709464d7c49d82631401038e10c8a7b022e294c53a890704de07e407180e5103e28941d692d509ee2f5477e426f843e0bdc0398a6f043229dc08b8a5314ea241c1528a13140238cc48a8a3924ea128c42184f71a1a21b40d2844b040e10942564073843229ec08b8a5314ea241c039818709ee343439481a528ba233c77e815308be45bc4ac843718d5061e529811d94ea280448a84a280e7086453d8a5314ea01cc1d683a30e52289452384a303460e541638afe80e70bdc4cc821914f629dc2f5811703662ba45298a750efe242494d8ce7108620ec3db84f71a1a1c6c3e38827142626445238a01134628940c3826f01fe01cc0378bd322aa0e2c08e819b0f3d09be0f3838b006e2f4a0c3d2bf01f6079c06a80d300620e2c9c5826f056a4caa08bca5314ea0bdc53b821914f61dfc48480b3050a17ac0668999030e0ce494d8d2b19ce4afc421883b1426343438d81e701aa034c3e388271b1e264407d8481148e00c40f4838b2716045c137433981660a1410c8a7b05ee03340c380c714a60eb41d18a25148e068ca0f9325072a11041638ca4830f266453a821914f60bdc53b8a6f030e1ac43948f24850b02cc5748a5314ea0bdc53b828514de18348f8929f047a2662142c0b314ea0bdc53b82851426009c0668998850b04346c780f114a629d448380c7019e120414284f710f616b42514285850a0ce4512833d15d2294c53a821914f629cc68686fd09460f841a28675062d0cf66c78d6d14020bdc4cc8a53043229ec53b8991148e0e8c3308f9d2632210219cc2f71332294c53a8a77043229ec3bf83ad253652dc41e8751117246f4396433784ce4e92191c21914f60e8c1d78a4704160c4e0d182c711dd08f610c8a7b075a0e8c1d78a25148e082c0aa8dfe8433294c17b8a7714020c4c53c86570b3a0c8c33a869f06f60a2c53a8ae9041616fc11e877514de1ab410c8a3886470c8c189865714a61d2427b84a314e90c8e2748a5305ee29dc18986570516082c3e58841117a29e450085e928410c4e1898a5e863318341d343138d22))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0f48301263d012605b82df004615c4024864b249201f4763807701ba072c67180e70916121c471809900c6003c0be812119fe411482181bb0285039e024864b00fa04d406e40b78092192c03e80dd026a03742b8801700fa012432580b7018645f493784690c3a008c0e592491d8e2eec245848725f612dc0ff870307c9030e03b8ce30092192c05b85712492008c2cc82a5022604340738a8501de030c008937f0fb6123471a40c381861234a5e40ef8976183c1fc92d7180a48ec17988e311f2201c34f89f481cf037408280770396338c024864b016e15c492480231d8e0a1407388e302b20262073cec72276123424580c3096212cc471876725f607dc15d839913e901f6024941500ef15c4024864b249202dc67180dd0396008c019807701ce370c07b9063006203bc3fb87b100fa05ec4a380dd19c6072c011803300ee192c2b88049249202dc07380f705e62f1a07bcfa305e62ffa077c2f300622614a3b911a81cf3e5c831910521d615946a781ac80ef008c01980dd0396338c024864b016e15c492480771f2e414c88290eb21ea418c12b85830aca0fac2e5884910a61fec3fc9353069623c203bc023006601247418023006615c4024807701de039a03bc0230ae2012432592490066005c07b8077100e019203bc5710046012401980170c96492407b80dd0396338c2cc8dc3061a124409993d71d8e50c403b89a31dea069408684130a9209a4234407780662b34104898712e62064723833300ee1ca4570413596b22eca090d04903c2437207bc7c11c4a03da073c64b0092008c2b881a111c5037e13a89d681bb012455b40c58036004ca1d4079891a003a024c64b009101de0bf80dd1f65012636f80232726037c024915d055a01dc03c86990046044404c80f50586410c72a90aa80f301241a4407781be0ab402486df0dca15c403b8bef0b7251948db85890d32044c0829071102a1104073846280ef005c06f82ad009215c42d58baf034e0fb403b8699271901de1cb845f0161012606f86df0dca008c8fa80790b56488c33386a712a6200c34c82ad0222117c0628baf264a4c1ca0f81f7234a476402487450d224a2c53e8076818b20cc2e88167068101de03b8f9880f31a6436f80230ae22a9c1a0816702d625bc372842f23ea037c2da838f055a031403c828681bf1b7c011857101be04d40908aa712de0d040ff82a304e6051a090c5710046037c090813587fe0a7c768412181be16ac09082a508d203c6078839082430a2415f86df0dca008c2b882cd10560a7c61b40df85120afc011813501be2ebc09040df99c6037a090c2cb07d9037e2b886df05120afc09a85ab01be0a9437281f9053e203ca6f88ad07da198c00e870d05ba1214a6f914100461b1c34c834700660264111800f02fa020c85790ad0242420a111cdb309021fb20fcc135054a0aa45cc4159801e052e0be8006828f1a642da4135854a11b2077c3090f8101de859910100ee442a06fc68507fe0fca011c135002e03bc3748571028e0aac08880df249216dc2c3858906f60b7c185837900464d740b380c5008e17f415b41478c9626841858307002e1ba42b892490b6e47a42c380f306f20ab401181ff0e060a8c13a804728c104d64c4841b0dd25054530837881df26843748ab7061603bc71a8017060e1ba42b8864b028d03be325810d0dd20c742b891e90836005c185830708d207e40a5850d2392116c0ff80ef026a250a0a5c0171dea051e011837881ef332c5dd40df88a6259a04ccf7f0132072c7c58df3109a22cc5ff80df1e7e0a047be8f6f05f617240078435091a3e1a06fc099007e072c7c58df310a61fe43de884910e2456442685650066037c07b8f6f1efa22c47ba86672276206c3538273051a505207bc137116619d4a1993cd232e0c0c2678ac1041a1dfc1be828f10363dd42458ce51f05037e00791c31ef903464ed8f6e813334442b885991efe00cc03c8f8b0aca192c5538f5d04061b9404c842f1f021be463e83e70d22212464088550efe46aca34849d063102161408f6e80c715b407b404d91f200ca00ac56f0ed2162c06f862d002a034418b864b00c60a9414c804d050e4aa421340638c9615bc042854100c5034600a856f010a150406f8d73062a17dc3258063054a0a641438045028d018e9599327053900562b780850a82005406892b30036192c13f829c802b150c04280df00c6005416d40638ade293c06f87d9054a0a641438063275e537a068c2a501be08842fb856f05320a1c042858b0c5a037c00a876b040e49b43a440638a861504111833f00c62e2c4a98364802b15bc00a8021003a4acc4ec82a501a20a1a042c58b0c5a1c2c2b785411b2645ac2de8a4f0ed21c64042841b0cfa05640a58287054a044c8ae87af0fb20dec16f9415223a2ffc1ef41598ade1504086828108d2093c0ac404d809a16f20fdc0d70051025e0378730809b0134a598de8809b1e44026948728f21ad404b86f0809b005c0fd804c870310b4a58437f84e6363a1b1d35104150cf695c820a83f307e497540798c8201e219cc307131902a6236853301510cce019817b027a3d9c7d1432393ce49ec4ef42cb8c3640e430f892e841f083c27d8d2c83131acc2aa85430a96527c1f988311cde0624a3c42958022006c11f891e846f03fc3e28332845b) (ReplayFast.packedGroup 6 0x408882ab0406046c553804b005a04740fb81f103fe1b6402494b30735012e00f8025055615bc5538599050617a4000811101ea04340258b5d13fe2d3459c821726d1012e0858c5d14824d2c073809300fe02e40d98160804b000408981050506007c085811101ea0a940258069159e009421940698002007c5c5404b8002042c0888f6925a60a9408981050506007c012c07f03c6058460a8d330a410006000869f021a0004012810b0e9213dc1a2801705560a1c15282670096117c4de94a7000e03b40d8814280970004012810b021a0a1c025874909ee293c1a2854d00d2044415585a52a2a02aca53948b01fa1c2c7898df706f102ae2cc82a50265012e0868001004a042c0ba810100960604160404b804a042c1a282df02222a041bc80ab26ea0c140254175804a042c22f94d8826b322c1f58f3e804b0004012810d054a04d40ba8749050e000455182ab0b7a00042a681110b4a39647e3417580fe000209ac2a5021a0094000801f0e920a1c27b826708be195c1558033228650f407681b0804b00040c481750049045e301869c81db128c16c40258cf20006034820b00022d840c784ff0cba2cec000c2a5031e01a415581170f16000401292d701da0ecc2518841117a2a444a2812f28420ad43918a1a81db1e2c96b93bf0a56226444d88d5117a03b462984c10b3a13743aa873c804b00040c78069004a4efc034818f022e000401292d70f1614ac44d88bd01da469c1b6827918e604d40d6832c81db284415a8a5a804b0da41b3947b079a4b52000c18f00d20094000836701da286c95c89e081db00940008367022e0d1403492d7031e183c9b681a526bd0006012806925ae045c0c7817b01da000460b820b026a001a000c60f068a4b5c3c58a0b15c2308c35c81931222117c62d93bf01c2000429540ed82f600941a28117031e01a408881b514161ae44a882c7100e03b43ec89110e8a07d20dad2d7277e06b6307837d0f1614ac9af889504b247844428743250e0a4c0f3826711d6507c9558c4c82f700941a2806925ae045c0c78aaf172628441aa8b81026a07b45c14135a6a2225c45c91df09fe0ea423b86ff0a521cac90a85ed00760d5a012c18f004a128c5c4818f022e0094251878b00d24b5c295889b117a22548f0813508be044407a860f239a2d3c086859904163154624886b23c64a1c9788c03046a02741b792651ba22b7a012c13500d2045c0c7811109ee4efc9b68a7d0d3249d49748497091e21045eb88bd173a00942cc842908460dbc5039141045104d60349148822f063c0348209036a063c034801f026a045c9df936d06ce1a6421492e92966106c0bd4117826a045c03481b525ae063c15581ad121625bc76382af058e2b3432a8214835b0aac2518c50826b045c22f801f002e04340c782ab036a0d4c03492d7068a0dbc09a81ad043e14ac2518895180e2e3c8f98c58843f16ac2d884c70e1a22bc14e41ad8222331c15580f529463c9c81381ad24ea210c44e8363197106b66388b8f15ba21ac62c4117836a0444a89842300d24b5c0c782ab0b56457457588870d72488c0f682af159a08540d681171745085656683530a5a517444a8c7115ba307c4138cbe84130aac6498ae714d2310c1b3926a8377089410488ae836b0aac111845f031e01a41ac81b5042a087c0dd4223831e0aac0348359036a085410f8c6f098200cc034818f05560d640da821f18de38dc44a91e118b2042c5c792f104ce0a7210fd26b128a2c0210acc71128a337a0dac2ab13e22a649358a5883632f4440488c4831f313c65a818f16b506962cc8428831f063c22f8c7a831f063c034800711fa20ec8f08367034a4b5c088820b19320ebc306923b054a2e7c8f192871822096c1b78f7c834b313c034818f0a4a4b5c155946d108222f40d2923b1052117c4628b5a834b18348a4845f1931063e1558cb0822f4b5427f820a81a33e2c7bf80d11e7d040e50583a3036103360888f6880d301a4066815503b213dc6ff81030a220dcca708915094630f2081c069019a05546e981a5031e076410f92451bfe005c0888151054a117c574800709ee0aac288826b06e630c4a708915094614ac62a8b89189224ac6268895078a183c070888505fe356494086a5189611bc9c84069819a05546e981a50222054410f81b5248a38d46ff8017020a0a940818049022e106c034800705e208b415e86dc8207088c066811102aa07a401d81b305be03d40814187a16a3df47ea81872155040ea3a81030429088e06681551c6a37fc088810b003e045c9698331228508565ff8fde820702f43dd87f70205061e4f980bc822f0aaca328111019a054410f82a5022e19cc0c39487053908265d792e4834325bc0d041f9899648d42fd84fb155907861308fea83770aac62141ad85562a6466784bd19b5069e5448cd10d0505f65ce8bd125e212f464a417b8556001c6288cb1094612f427b8ca30e82549c23d8caa82b304f41054147a5b652a2025c2ab01ea0a1c152882f1ac6012a0a1cc511742326c65b821529c904d656c80c3293104ce155800716922e5461e8c7d0243183c9be41038ace08ca07bc32908563642077c0fd03d1039e7bf81cb23de040c87340dd84c608ca05bc64b15721e5c234841b209501f61298c8c80f728647bb93c31f3d01de005921280c7)) (q (ReplayFast.packedGroup 6 0x2124426915b1166504c9f184d309a2456404e85650b8e50046778ad711ae183439080e1229e0e9c46088bb10da478441392c7052e4e2c32c8050815b02b40f4910302fe001a056c0a7068a4b4c03f40a7814e43ba055c1e91d1243ba053d46b288203cc918407fa8d643ba03dc7dd229d01a66598069139901ce03f828b195a01cc155806b0842029c01980ab000e3734153807b197627445d3802880f74e044a2807b139902ae0398cad0842029c01980170c8e18943ca88f5054e4fdc37986b5256a09ec1179491125e066c169823a814f18f43268365068e485c33f407f88ba32b203ec21b262e46ca03dc95b193101ce03982ab0c8e51041538d6d13060c3495a93ab050e1524163827e80e7055418b804908520a9c14580731d8e0aac035807a80e70c5c186866700920a9c1559237051632b400b864700d6238c16e81a3264a01f43af841d00e6248c76f84b880fb238c153828b195a0aac035841d00e6248c25b407b8cae01ce019899b07f2069c0fd84ba80d32e94976404d8392070c064404b8646469c1e0402d86a20592012c13b05e602ea009c0210026037a00fc15d02be1e8a002c2511ed900060008005021a386a000c005005a030c08981050002044401284232a26007c08e8667009a1b6200fc111005a030c01284232a26007c066804a804b007c00281b3005a030c08680250002044407a8b8b009a30540c3404d9bfe068c48b401f80020dec3638371068a001401680c3054a044c082810d004a04440258017003e013424381e5091a37fc1bb8e3500020dc48bc837b005a1b841a280c3054a04441a1827120fd013691282c3015a43da00fc00106e20dec002802d0226043400f84f70d0e4294300807327c9012e01282eb294d001600080252516001401680c302220a940898105021a009400f800127ca522c133804b05f201ec22f834716a9001601680c3022200141528025003e0004a89842305f24f94969837b106a4d3c0d789c4800b00b406182a50226041401280010222081c0269513000a108c17c816125a501360898105040e00b406182a5004a0004088804d02de0dc41a384ed09422b3a026c02d01860094000811108aa012e0128001094252448a8402d805a01a400083712a262984088804b0846013483f402d80fa000403483710096007c1bd8bf10ef601340168137054a044c082810d00f62d6c5008d6f16ad01f600f8111000201a41bd83710d72012c0898105021a009403e82070686330c161948a80fb00040348371009604441bd9455004a07dc195948b07320b0a03dc97d02de39a4661820680d30004025804d054a044401986f300d21f94091804b0002013437980331bda0444152804b09c101a602586f300020134a0a8032809b0d14379836480970a9400082ab009616f40268069068a0d1c08e86b90fb101a600082a5009a01a44be83710556012c2cc80251fc6288c5ee928d17b62f245ef8b7b0e522eda034c04d009600040a3804b22dd0136155804b023616f4000802d054a044c082810d003e044407a8e110db21ae466182070fc6056c0b7832b0de21dec0268033187e2d2c1df947307ae49f47b5934b10763744048808f063d01360008b8b00970004016801f08be106c02586bb27ca099c0958b75054a00941558033000e2ba413591ed260205f2025c0010b32012c1b8834708be0a9400f800105563f8c9f28267000e2d545f38bcb02422df2025c41b00020a94530804b1fc6013435c82a0809b0d94026404b88be000401682a5021a007c155837b00962fdc0dd82868097106c530801f00020dec37586b9009608c43638345021a16641528113002e4f9470d8baf0e3e029c3f184f70222043466382a5004a00041558ae9294e0b0c0ab807d00f5012e22f810d003e02c4143402d854a044c082802500020aac249812d092e13dc016834506f60dc403486eb00fe117c20d86890156298476d804b090901fe000802d06f601a43758371054a044c082814f00fe0e944be406981560a94000802d06e225f40348345092e13dc8b782e922cd01a60888001005a0dec1b886b9068a125c27b81050226124c09682a5004a108ca8980ab12fa0d0c0fb843f0a9625ac76d804baa1e03bc0948069009502ae000802d06e2125c2498113020a00948c9832b1bfe4e7c103402d892600b423d8497004a144c6ff80010222001c161822c805b00040558347001e00cc0828113092604b4152810d003e044401681b31db615440e8814b01a102ae0828113092604b4152810d051a00b44db8edb286219aa016c49709ee009400080ab0066003c01691ed00964a2c43e83d2815700045ba407f892e04140898493025a0094155811b029e138c76d81ef1b6a1692016d491006500960008025005a0dea012c02d004a00041b28111228600cca0a82a5018613b2016c691004b00040128365005a00941a28e48805b2bfc012c025005a117c61e4025804a007ca67874880d3000415580070416128c1b08c510e96305a016c001005a007c1bd826f08c900b614592d708ca009400f82ab002e1d244de84f72286128c6288c4918a637344c04025805a007c00082ab000e313c5f28cb104163bec1d588430fbe00943a4404b800e05645f2402d803e52ba012c4f717ca001c105813d037e142c654401f804a15bc00f82830216) (q (ReplayFast.packedGroup 6 0x3c040c487d50cbe066c44a88a100da01c48f0920511d21724049801f29ce02d44af401f86ea0c7c670801f0ff902d606b80e880a70fc4628860f0176035c1e28c4f0f16086c4b18007016a064478081890faa066c44a92d900da01c48f0920511d233c40ee8053032e0c7a0c8c00718a202ec6278f4914c2300c36b8b3a816b001c1f880bb01ae313c628878b0436258c05a8dcd1e921adc530936f180631346a18195057102d630780d7078a1e2c10d8f0103121f540cd889525b201c405a91e1240a23a42e48053063e03a60c9819101d106d61088740835f046c00c4147835e051a0a8c0750191051e348854f1bd21c14383814700fd033e067815082df16cc0b741b18c8e3d92078c62101e102660118098835f072c13741ad867616ea0d2c3210175068e5d2802883371044805418f9b1e03820c6c24101c106264bd8326830f191c0e5807e802f187c00b40ed8d6e03b20c0c2d505ae007492540ab8092125a00bc0170b99000600080aa813b000404e4069800201a20bfc017064902de00080b6804f0004013417b800208820bac00105ed05be00b82e082cb00041244109802e042202cc00100b1058600b843882bf0004136415d802e250a0adc0010fd9056600b92de82af00043b8414f80021c0a0a3c0170b4d050e00081d482770004273413380020632096c001097d04a6000889281d7005c075412380023292090c0011571047e00092a8823b0004432411b80025372089c001139104460009236821f005c5d7410d802e254a082c017127d040600092c081ff005c6d040f9802e24c207ac017124103be00b861c81db005c36e40e7802e240a070c001055900ae00b802a81bf00044d740db800226fa068c0011399033600089d0819700044c940c9800226d2061c00108d102ee00089c2815300044e940a783f22dbc2fd8b6c810f0984871401580920052002cf690092413c0028f8c80333e3c00c8f41014e021c969948b02163e7402880a725a6042c7ce948b00323d040008625066e02ac7b840878032029c01d80a90fee21447a08039010d006600c80a70176522c761828105be3e5c05c81e905da3ddc8f287b91f22108c35d8f95093631da05cc001017100667be8019017751ac7c740a7814e02ec7c7800100463e7c7448bff03d20b7c05c40bb8176029e7be80190186029a05dc0c91e823e3c08580230c963e747cf8c8b1d122ffc42481e905de2cf48ac80bb1eed03260648f8f000216cc3f682ad053251ac06685e481933e3c06580491f3e2adc06680c91ef903367a080491f3e00fc363800102164ed47ce881d27860a1c5ff8f77053204ac03140cb80923e7c01f8ab70d8e03247be93c31eee2ffc16f830103d2002c0228c888193006448940c392263e3a05dc30519d60df4560812b1ee102e6005902281630f6467940ad850e381c6b140ab85320ab2054c5611c12341c7a040a780923e7a04bc35b06be2d7a04ac6470e164cf2045cc3d18f6029c97480a9012e4cd436180950152025c145808a81530254054864b01b502a605384a309ee02a404a408b843a1e3c05383d7108622749748095266a0e34045820f18f102a632394ad06f5029e1a28a0d012f192c4054095812a283466e92e8812b1e5435c8095068a2e2c3258d20812b320425184f918f24ccc83f407f800211b203dc1e11e9501be0e7810680a3014401c807b20da01ba03dc0b3046a0a1c1338299174200044e780d7052220343e380ff0426001a037c64d0c7a00ec7c88d7903824b4c2e385c91f263dc449c865b05320af48db40519a3200ee03f80b1012e3e6c01d80b3015a42d4085910f00a24424877803907b2000405380ab00de322c5ff80f91092214c426915b0f7a22cc05490fb012a50046ce93e119de1e64306807b019502a60858287015e0a6427282bd015102c604b90ef291651aa055c001138d029e877803b015a42d4085910f1916213445988530f7a21248ad8bff28d6025c7cd805100720f6405390fb012a50046ce93e11b7e33bc306820d00de453c3cc88c10fbe032a053c0ad216a43bca3580512212025ca45842315664794159848909d5025e05680f32169014602881e921de029ca35948b012e41f4a8a80b101564442058d0ef007602b485a810b221e029ca35948b012e41f4645884d11660a64000931111e502ae87c90ef015a42d408f91032126043c24590fe812f029c02881e9007602b485a810b221e43bca35948b1f3600e42b283d90126218c40b911124e6047c8498c8b069a464404b8848814f014405381e880a313dc05690b50216443c01d90ef007215940598e850eee322c42987d10f7a20743d09129001a02440478141042601d407f87bf220605cc18f403b9fc2014405280ab09ca02b485a8001013a07a401d8dcf0216443c877828120fa0fbc23f8e8917fe1c6488882df2006208c49a87c123ae1ea429c844521f21e9482a40ab800202b485a8051013a02ac877849105022ffca3582df20060ce43dc8119291502ae05690b500a2000404e80ab2221027600592a880a343bc14080ad216a042c88780b103d2014401e90fb20fa0274744911107de2ffc23f94011092121c176877f22b2456c87f8ad711ae4f8c26b84d5071220b48e640b1815a42d4000800b29d2408a028d10920fa02b485a810b221e43ec742803d07de) (ReplayFast.packedGroup 6 0x5ec094805b077a12c403f8401008d016e014832f029d01560108511028e01541bd869f062901560a3817b02520cac1bc4021830e051ca56837b0041009e0149335114e009c3388fb48043014414581870e920124a56828100aa006c01080a1014a2fdc0d5929506ee0094a2d81f5162d01561458ef080a30a0402885110101014601480e1030e1d846b6801313ae053c77881f325fd013607385e727f1011e01480c2806f0b9c02a402f814e016a014c02f00a2013432580370c8e00a466e9415054e3b7c07983790d8629844be80ff060a0a1c13e804702fd00a6028804d0c9600a422e894d22dd00a6323804d0c960144a8f82a7005e00d4036834508ca00a43a78112805300a45cd81fb193900a606c807d005101b601a82a702361174003802f00a20134325834500da191c0af806924ea1e5441d86991dbe4784a8486ed02fa099c0d84069800e057c2608ded00ea0332028c2a7005e0dc4045802f06e20dec35c879500d20fa432580f300a21d7407c4051800e00bc02680f32922044c03a805080d300bc1b88e6900d200bc1bd8795009a192c1b88bf10d2203cc67e82c329165242034c02f06f61e54325837117e21a4407982c3035d014601b8cc7006a192c323949900da18940288fa11e863ea417185c700de2efa028cdf3109a22cc034825510a61ef401a864b00da00dc3238bff00a201ec7d893e100df0eac00c40518c9601b401b86470c4a46742f98f451ec60eb402840698c9601b432386251f7646747d74029805232d202fc151162d0136003802f068a00d4026803515d2001c017834500be0dec974807117ca0eb40a38cb480bf01b401780f305be00dc32386251f6e3d1c7d685c7241500be7e5807325121174210806b054e00d401793871236017c06881a31969017e037820a805f01cc1058035054e4a2422e806b005e017c034806f894649ac096807d1939017e48d9288805f00d4153928908ba1074039806b005e13dc04a80fd00de238c1b28a6100be0da44bf406f80e601ac944841d08ba0a9c01784f7012a03f438c84210c8e18940018bc307ce213445985f3216d00be01a802f094601a2017c03511c60d94530802f01fa25fc96a806e80bf017c3ff406f86d232ca036c06d00de11740b8406d80da01bc1a2845d00f21adc83f407980da0a9c3ca806f0c2e00dc32380ad046101c61e788430f8e4ba43d6934301a101b6037845d00d901be01b916324a9018650c801880bf191c3c98a96806f017c01b80f300bf192c7e5806100be01b6045837880cf0064130803a80b7128437a404da5d2057a01fc247228100ae01c802b006f01cc083402b8072030c6b68281031d000e0018ce30071000e01c80030366041c7eb802b001e06dc855402b8072000c0d981071fae00dc01590c2806f0ed404490c7020e3f5c85594410476341c3fa88a9091a12248648e2f0a8a42fa015c1bd2155000e01c83b500563f5c855800300de041c00781cd038e0bec28a815d1ada045411d8700800742ac14090730112431c1da90c521861ca400190851ada411411d857d006e046485d8107009a003c17d8595228a35841be90bf0fde25949eb4037a156431c8618729217a0f74033916511ba48ac00788b706fa193c40d87f903fa14c2015c0390112431c1da8037007e430c03690ab0e52016c0158a2f2179016e01c8089218e1ca401b83b5218a341c75f87f70fea1fcc3dd8837116602fc5f6808f0c524de41dd83b705f638bc173837d001e206c842402b815e0ed411d805b05324ad49d5941d0b260df411e85950056010c007406d81660224143403f807e0474105403fa18a0224863806d10ce217400780b3007e107485d8071088a0a1c01b9163215642f49f880a280e343142bd8033001e0fdc6ce8499093642f485f84df090e50c486486f306224f2a036c00f0ff2028c855403f8066003c85580370166022486383b5218a028c14387ef0fee1fcc42a915b0f7622cc6e290bd080e458c3be90bb088a42fc2bd940280733dfc01c81871f1500e601c806d1f0e00fc00c872908fe0212036c071007e3e346f988530ff249dc00c40398032159409a88530ff23cfc01c85d500da49dc002407181323e247bf848d001e006417d93ee80db3cfc0368625046a3dfc01c85652332212442991590f7a01c40008f6e80e32a3c1b593b901ae1d0c10686d480db3dfc00c806d17da46547c38f8d17fe0bec03c406d9efe154c45a405384c2417201acc3d034a001c05d8c4f043600d462491b30f8a226c71b8c5300a63d240618007017638dc62986b704364844a66816f0d3231541b8931326663132029c0bb189e086c0c383830a4e315427b81b4806b01b462780bb1676001c22e8c51058a314c0298b89034a086c0c3896300e23c040c48899113607ac06a80d30fa61f140c5818501f60d145ba8239006a3edc7d18c8b0aca21243d081390f3101c677680bb1676001c22e8c51058a314c0d28f49297e1adc931952702da11bc9b78c4d0cb6067c6c78c5529be526a036c45d18a202ec62781a51676001c10d818707e2106c200844f083a312c7a48fa31f6a3edc7d68163094e3c042b2859b0b8e1abc44d80b10135014e0368c4f000e02ec4b18c51003e30f47a4805310de127c6248401032101b600380bb01ae1f2498a8b3a803f183c06b83c50436)))) (q (q (ReplayFast.packedGroup 6 0x6e017806b003e0bcc00d401fa5120444019944117c603cc00f9230806700bc03581e905ea006a014d28902b60036006806b00374a240798032802f532c88f400d99c6097ca378d6d00ae00ec179802f068a00d4013807306d20d9c1a7876f002e0a5451f4003806a0164014802f16b6450c5b0800325722bfc105801b06e6517496a9491009a13dc00682ea8037001c1898ed32922006a009c089066a004c0ac4029800e00d41ae8003806a016403d80df16c22d6c287833d29222d24014800280372d6c49b801a80b3051c8a1402d86a200b49d39372809f3fcc1298f56808f055400fc1cb0012012400f8049029a00bc02a80e31fc60a1c02784811f9d007e004805100aa02146754009804e002414c806d008e16ac2d881cb003e0194013401f80ba012481c811f016e01442f392bc8013012421081470396002402c801e80e30664013401f95fe007a02cc0492072004c013804702420192004c0492072009c2d585b10d72002403e807300b101b60388047004e012402e90391876004c028812700da0b5435c8153123d01c60238027039612046cd406d82aa011a034c41f1b350196024805100b31084024903900ba011c2d585b100b2072c078806d02ca148a02cc147006a40e402e81cb00ca00bc6cd828700260164139865b01ea463c5bb8295044e07dc27884f717e609342f292d516b5019681c805d0396366c143819900b248fc8c7864f05920b7c0a380350d8e123c27b8065048a040c96a40658072529c93e91cf209d011e024803c8027004c013403f85020574060804f0529007e01c847d00e9006e03d80df003e2c22008cb0521cd000e001801b006a0e1445088450f1e019476383450285000e001803f02aa004427b80aa807f006c1bd836500d200ca00dc01109ee006c01784f7028e00d401f92e928ba0d6c664403f800600fc0a980aa807f000c2d881690d6e106c023917d01d603bc1c881610219006e0aa94b8802300d425183451d8e2bfa001c03500e20674251802709ee000c35b8e7d0102004c008817e800701c40ce837900063da4038808b0022006c204816d01da255401f408b89ee37b4040c02702d239f40ae801317e60762038c027006a3b1c53091751c620d1420484a302ba13dc08489a301020dec8d1810d1cfa020a014c027102211ec014858b00e2498c530823f188901c6456803e8053204423d8027053200a4931840100e200fc8da88ad084607dc0f881050a920314a208a6303a500fe5af84c1007d00a6408847b006a00a45af84c10196280c06c803f14c20fc447386d323b900fe01a837911c60a2c11584a28053009c01488ad2282090c21180f302ca1292014c381102211ec013829f030e00d45308029047e0bac2518345007e13cc21493f5231e077c168408982ce05ac0ae8e34802b005437b408584e6009a041cd47004d01b62d8810d07fe4b2a02fcd9b004d01461878fe3005d010e17a81e8807b2afc18b802f8192009c01e8147005e25840178a17179600f4028802f17ca086c3c58b7526e64ba441f87d300864de44b481eb0166001c27b8be5097a060c09b890f07722f82021c05f000d00f65e58be517d22514003402f80a22f9490088a1108a2f2c9b9836517ca01445e58ce724022284422803d26e60d14021899100ba30ec01788fd0635017690b80492965010e5e58051153623f4041403d97ca014490088a1108a2f2c0369372801b1adc9ab847b0f66003489c92190bc100ce0018038805700e40019288801b11ec1dc81f709dd00260ff862d0681000e02181cb00060b3c02e4003801201ac0018df310a61fe4021800f238625dc01d8049157d002603580030ada37cc425879d001200ac42688b310a61fe4021800f238600cc46585f30be2021429a85c30b8a167c36486d11c82003417f81b90e5d0026035803d0b3a166c20e802b00d6000c6f988530ff2010c00791c3109e220442488550ada00cc5ff8085215a0024857806b0006010c0078df310a61fe446591c3217201ac0018bff1be6214c3fc8043001e470c0198487027e39040064009a43e126c09e83fd00121e82042c043001e01ac0018df310a61fe48e18fd4807b01aca358002801b00f42b2919910a61ef43e8806b0f4202f40068091011e05040bc8173046d010e0e5804300bb01ac5ff80028087010ca1d805d018a510401982df0fae04ec13d8b331fc611f424781db0d7605140d3408184ee4bd203ac007015201d45b0402980520632000c029000101fe0148c7c80fb00a40d0407b80522d7203cc02902e90166014805880e700a40a740718052048a037c0290879016e014943680ab00a459e405180522f9a020c0290261009e01480e0804b0ca40c04021804201040c38147004a142ca56837b004d0136014807e804b00840228041004a520c0a3802786ca00e40348032804b00840228029028e0dec1bc869f02ea0bc2010c0550502008428886ef03563c1c43b805100b6123434f869b0d1601241bb8025004e05dc3a340278e761cd40c3814703ae013435f81c5004d016e02a80210a22014402d85f900da00e4007814b006501b60a3836480b700a40c3876900aa00842888ef1013e0a0443b8317091201fc061904b08060e4408b80e7009a18dc0914055805200842888ef10142027c377818700aa12343ad84890ed2) (ReplayFast.packedGroup 5 0x60048003050e000400f8023001a331c56c82330fee214400787f511522ffc0008005001a3de401582051f55003e006801900524ddc98f40098006001400682df001e02e400e802300120184129805f19190076007804300120b7c05c8287006a009c1bd839f075a09cc3488c34801f00144ce800f00460984801401384ba004a00dc00d04be098401c4017801a0064179803880270b9c843400f800a003400c82fb05ce3d3a004c00505fa00da002c009005e003c02480270006004c55b8055000a0a64020803d008e07f449e815a800b001400140138012003c01380050026003c0138009030e366c024803d024e12d2002c009001e061c0178049000a005c093804a802f00340314005801a179417e8004802714e40128905021e2ad2004c00900260de4006800f009200240858ad905be0c1406e87f51152000c01386c70dd6005c2d58bff00360a7c20a810f01ed006e00680291f56049401540178012004c0078305004e005c14f858b29be22b400e8442802f003c004801300920c1401391af06fe1192009c00f0092002408582df060a000c194836f17fe004c3a4850b00f20bc2009c029001a3eac015872520b201e40d34009804e003c024831705be004c00b8009008e015410c827302b6006c37794de802f004c013800d006a003c02482df156e06b40a3805d043230ec51b8c810072055c1d789768027000c0078049062e0b7c16380130012011c0198015002d00ce01a800d0065004e1638003004e003401a800f00920c5c16f8ab7028e40e435c8295030e004c019c03304ba04cc4bb4013824e01a40098736806700647008038801f00fc00780330005010e0068066806700bc0858027001a0dc4194948b05f618d40198127103601dc1254033801a00ca01fc003007e003c183802706f2515479c8305060e466c24982b127ae26449ad8071090a07dc8f294be807f003c16f8329003f2ffc021400f804e007c0078127030e013440d8273050e00fc909404d805e00d400686f3012e00e400192d305fa021a025c12b00ee0a1a021c04304a6014a021c00d1ec100ce0278261029100ae0068fa904a6417a014c00d1cd5006e001801797fe006a007c00d005e005c00782fb0351007e0018011a9d2004200dc00d24fa47bc7994011801a004200bc2f300850036001801b05be2ffc0069441002e009c014800d287e015ca20928900d60a6c01a80f3010600ac11d8009008e0cb41d0804a802f338c5b4400d803600340798316801b007c0068fc300360b7c94481cb009200cc11d84511526005c183876d0092299c93987f70f9e46c2019d289001a00040ad401fa9d2)) (q (ReplayFast.packedGroup 3 0x8d48a080150016033c063894b062a03b40118043084601fc64083a317f6291406d802d184d005600686ef29be45b4a7d8042800f000414080090006001c007c01f004600140068bff00523de40158fab0d020802003c0090002003c005802f000a0c54011800300861a7c140894b006a0de400394e100f25054985400f846a00041408009005e000c1a280050dde00d4013800f051216640118015062a2b642bc8045013a040496b80e5011a09945ff8031026643c4119907905ca47ea007c009005e00040018043001e1a7c33a803525ae15e402d812f2885003e3778281005e001418a804501ca00845ff806f1361) (q (ReplayFast.packedGroup 1 0xc0038001000a006c00b80130075001e0038001000a01240284007800600bc0088001801200bc00180010502001c0078035028e0dbc1408005001a) (ReplayFast.packedGroup 0 0x61c0038001000a000c0248fe28007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32186 : (runProg 6 (evenMask 217) (s32186,get4 s32186 0) p32186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h36 h38 h76 h82 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z7102 u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,(R (R Z5598 u36 36) u96 96),Z1796,Z1796⟩,⟨(R u86 Z2794 86),(R Z6310 u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3729,(R Z7450 u98 98),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5034 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2115 106),(R (R (R Z5760 u36 36) u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2990 u42 42),(R Z6519 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4054 u76 76) u84 84),(R (R Z7723 u94 94) u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1308 18),Z5190,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5959,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3136 63),Z6664,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z585,(R (R Z4616 u38 38) u102 102),Z585,Z585⟩,⟨Z1456,(R Z5432 u96 96),Z1456,Z1456⟩,⟨(R u49 Z2608 49),Z6091,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3267 63),Z6820,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7127 u94 94),(R u65 Z28 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4968 u76 76) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u104 Z1863 104),(R Z5661 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2852 127),(R Z6411 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,Z7611,(R u65 Z225 65)⟩,⟨Z1168,(R (R Z5062 u84 84) u96 96),Z1168,Z1168⟩,⟨Z2203,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2203,Z2203⟩,⟨(R u106 Z3011 106),(R Z6548 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4142,(R Z7767 u98 98),(R u1 Z426 1)⟩,⟨Z1356,(R (R Z5236 u84 84) u96 96),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5994,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3191,Z6692,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z646 79),(R Z4749 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R (R Z5478 u38 38) u102 102),Z1503,Z1503⟩,⟨Z2669,(R Z6130 u98 98),Z2669,Z2669⟩,⟨Z3324,(R Z6840 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,Z7331,(R u65 Z62 65)⟩,⟨Z961,(R Z4990 u76 76),Z961,Z961⟩,⟨(R Z1922 u102 102),(R (R (R Z5713 u36 36) u96 96) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2898 88),(R Z6449 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3831,(R (R Z7647 u98 98) u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1257 u17 17),Z5114,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2261,(R Z5832 u112 112),Z2261,Z2261⟩,⟨(R u127 Z3062 127),Z6579,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4244 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1392,(R (R (R Z5264 u84 84) u96 96) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2526 113),Z6020,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3224,(R Z6720 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z695,(R (R Z4840 u38 38) u102 102),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5523 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6159,Z2700,Z2700⟩,⟨Z3393,(R Z6890 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R Z7361 u98 98),(R u65 Z127 65)⟩,⟨(R u18 Z986 18),(R (R Z5013 u36 36) u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u104 Z2075 104),(R Z5741 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2940 113),Z6480,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,Z7685,(R u15 Z320 15)⟩,⟨(R u18 Z1290 18),(R Z5147 u96 96),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2327,Z5874,Z2327,Z2327⟩,⟨Z3101,(R Z6611 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1408,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1408,Z1408⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6058 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3250 127),(R Z6769 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4906 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5553 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z6260,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,(R Z6989 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R Z7108 u98 98),(R u1 Z8 1)⟩,⟨Z758,(R (R (R Z4933 u76 76) u84 84) u112 112),Z758,Z758⟩,⟨Z1800,(R Z5606 u96 96),Z1800,Z1800⟩,⟨(R u63 Z2808 63),Z6320,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,Z7577,(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R Z5046 u76 76),Z1129,Z1129⟩,⟨(R u106 Z2169 106),(R Z5777 u36 36),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2995,(R Z6524 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4087 u38 38) u76 76) u102 102),(R Z7727 u94 94),(R u104 Z392 104)⟩,⟨Z1324,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1324,Z1324⟩,⟨(R (R Z2374 u38 38) u42 42),Z5970,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3153 127),Z6672,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z589,(R Z4678 u112 112),Z589,Z589⟩,⟨Z1470,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2623 113),Z6099,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3271 63),Z6826,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7135 u98 98),(R u65 Z32 65)⟩,⟨(R u18 Z879 18),(R Z4974 u76 76),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1886,(R Z5671 u36 36),Z1886,Z1886⟩,⟨Z2870,Z6420,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z233 65),Z3774,Z7632,(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R (R Z5069 u84 84) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2215,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2215,Z2215⟩,⟨(R u63 Z3023 63),(R Z6555 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4178,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z5243 u84 84) u112 112),Z1369,Z1369⟩,⟨Z2477,Z5999,Z2477,Z2477⟩,⟨Z3197,Z6702,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4759 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5487,Z1510,Z1510⟩,⟨Z2679,Z6136,Z2679,Z2679⟩,⟨Z3345,(R Z6846 u98 98),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z7339,Z88⟩,⟨(R Z965 u84 84),(R Z4996 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1990,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1990,Z1990⟩,⟨(R u88 Z2903 88),(R Z6454 u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z284,Z3843,(R Z7651 u98 98),Z284⟩,⟨Z1265,(R (R Z5129 u38 38) u102 102),Z1265,Z1265⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5857 u112 112),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3079,Z6587,Z3079,Z3079⟩⟩,⟨⟨(R Z485 u42 42),Z4340,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1396,(R (R (R (R Z5268 u36 36) u38 38) u84 84) u102 102),Z1396,Z1396⟩,⟨(R u113 Z2530 113),Z6026,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3228 u94 94),Z6728,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z708,(R (R Z4870 u38 38) u102 102),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5532 u36 36) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),Z6164,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3399,(R Z6921 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z7395,Z139⟩,⟨Z1037,(R (R Z5018 u36 36) u76 76),Z1037,Z1037⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z5747 u96 96) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2952 113),Z6488,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R (R Z7691 u94 94) u98 98),(R u79 Z340 79)⟩,⟨Z1294,(R Z5155 u36 36),Z1294,Z1294⟩,⟨Z2339,Z5890,Z2339,Z2339⟩,⟨Z3112,Z6618,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4539 u96 96) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,(R Z5301 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2549 49),(R Z6064 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3254 127),Z6776,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4911 u36 36) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5557 u38 38) u102 102),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2753,(R Z6276 u108 108),Z2753,Z2753⟩,⟨Z3464,Z7031,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,Z7116,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R Z4955 u76 76) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1812,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1812,Z1812⟩,⟨(R u63 Z2826 63),Z6340,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3749,(R Z7584 u94 94),(R u1 Z199 1)⟩,⟨(R Z1150 u24 24),(R (R Z5051 u76 76) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z5786 u36 36),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u106 Z3003 106),(R Z6534 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4106 u76 76) u112 112),(R Z7731 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1337 u94 94),(R Z5223 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2393 106),Z5981,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3164 127),(R Z6679 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4714 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1492,(R Z5462 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2634 113),Z6110,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3291 127),(R Z6830 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3596,(R Z7166 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4978 u76 76),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1896 u38 38),(R (R Z5677 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6436,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z3810,(R (R Z7638 u94 94) u108 108),Z244⟩,⟨Z1236,(R (R Z5093 u38 38) u102 102),Z1236,Z1236⟩,⟨(R Z2236 u108 108),(R (R (R Z5811 u38 38) u102 102) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6560 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4206 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1376,Z1376⟩,⟨(R u49 Z2510 49),Z6008,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3201,Z6707,Z3201,Z3201⟩⟩,⟨⟨Z669,(R Z4815 u96 96),Z669,Z669⟩,⟨Z1519,(R Z5505 u112 112),Z1519,Z1519⟩,⟨Z2687,Z6147,Z2687,Z2687⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R (R Z7343 u94 94) u98 98),(R u1 Z103 1)⟩,⟨(R u18 Z972 18),(R (R (R Z5002 u36 36) u76 76) u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u104 Z2006 104),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2917 49),Z6463,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3854,(R Z7673 u108 108),(R Z295 u102 102)⟩,⟨Z1274,Z5137,Z1274,Z1274⟩,⟨Z2303,Z5862,Z2303,Z2303⟩,⟨Z3088,Z6592,Z3088,Z3088⟩⟩,⟨⟨Z502,(R (R Z4386 u38 38) u102 102),Z502,Z502⟩,⟨Z1400,(R (R Z5275 u36 36) u84 84),Z1400,Z1400⟩,⟨(R u113 Z2534 113),Z6031,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),Z6736,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4874 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1628 u24 24),(R Z5539 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2718 49),Z6242,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3420,(R Z6960 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3697,(R Z7423 u94 94),Z152⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5023 u38 38) u76 76) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2095,(R Z5751 u96 96),Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R (R Z7695 u94 94) u98 98),(R u79 Z346 79)⟩,⟨Z1298,(R (R Z5160 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2344,(R Z5934 u108 108),Z2344,Z2344⟩,⟨(R Z3120 u108 108),Z6626,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4566 u36 36),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5307 u84 84) u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2569 113),Z6079,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3258 127),(R Z6782 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4918 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5574,Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z6288,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3489,(R Z7058 u98 98),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R Z7120 u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4964 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R Z5655 u96 96),Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6402,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3760,(R Z7594 u98 98),(R u1 Z207 1)⟩,⟨(R u88 Z1156 88),(R Z5055 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2189,Z2189⟩,⟨(R u106 Z3007 106),(R Z6539 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4114 u76 76),(R (R Z7760 u98 98) u108 108),(R u1 Z415 1)⟩,⟨Z1341,(R (R Z5231 u84 84) u112 112),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5988 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,(R Z6686 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1496 u94 94),(R Z5471 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2647,Z6123,Z2647,Z2647⟩,⟨Z3317,(R Z6835 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7296 u94 94),(R u1 Z42 1)⟩,⟨Z934,(R (R (R Z4982 u38 38) u76 76) u102 102),Z934,Z934⟩,⟨Z1913,Z5706,Z1913,Z1913⟩,⟨(R u88 Z2889 88),Z6445,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z269 u38 38),Z3823,(R Z7642 u94 94),(R Z269 u38 38)⟩,⟨Z1247,(R Z5105 u36 36),Z1247,Z1247⟩,⟨Z2241,(R (R Z5815 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R Z6567 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,(R Z4230 u84 84),Z460,Z460⟩,⟨Z1387,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1387,Z1387⟩,⟨(R u49 Z2516 49),Z6015,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3214,Z6712,Z3214,Z3214⟩⟩,⟨⟨Z689,(R Z4822 u112 112),Z689,Z689⟩,⟨(R Z1525 u22 22),(R Z5517 u112 112),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2696 u84 84),(R Z6152 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3375,Z6878,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R (R Z7357 u98 98) u108 108),(R u65 Z116 65)⟩,⟨Z979,(R (R Z5009 u76 76) u96 96),Z979,Z979⟩,⟨(R u104 Z2013 104),(R Z5729 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2927 49),(R Z6474 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3863,(R Z7681 u108 108),(R u15 Z309 15)⟩,⟨Z1285,(R Z5143 u96 96),Z1285,Z1285⟩,⟨Z2317,(R Z5869 u112 112),Z2317,Z2317⟩,⟨Z3095,Z6599,Z3095,Z3095⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4478 u38 38) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1404,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1404,Z1404⟩,⟨Z2541,Z6052,Z2541,Z2541⟩,⟨(R u63 Z3245 63),Z6746,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4896,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5545 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6252 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3451,(R Z6977 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3719,(R (R Z7434 u94 94) u98 98),(R Z163 u36 36)⟩,⟨(R u86 Z1057 86),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2108 u42 42),(R (R (R Z5756 u36 36) u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,(R Z6504 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z364,(R Z4006 u96 96),(R Z7702 u94 94),Z364⟩,⟨Z1304,(R (R Z5164 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2351,Z5954,Z2351,Z2351⟩,⟨Z3124,(R Z6656 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z578,(R (R (R Z4606 u38 38) u102 102) u112 112),Z578,Z578⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5419,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2595 49),(R Z6084 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3263 127),(R Z6808 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4924 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R Z5587 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2781,Z6300,Z2781,Z2781⟩,⟨Z3496,(R Z7071 u94 94),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7104,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R Z4929 u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1797,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1797,Z1797⟩,⟨(R u86 Z2797 86),(R Z6311 u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z189 u76 76),Z3730,(R Z7567 u94 94),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5043 u76 76) u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2116 106),(R Z5762 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2991 u42 42),(R Z6520 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4070 u76 76),(R (R Z7724 u94 94) u108 108),(R u88 Z382 88)⟩,⟨Z1311,Z5191,Z1311,Z1311⟩,⟨(R (R Z2370 u38 38) u42 42),Z5960,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),Z6667,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,(R (R Z4618 u38 38) u102 102),Z586,Z586⟩,⟨Z1464,(R Z5443 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2610 49),Z6092,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3268 63),Z6823,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R Z7129 u98 98),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4969 u36 36) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5662 u96 96),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2855,(R Z6412 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R Z7626 u108 108),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z5063 u36 36) u84 84),Z1181,Z1181⟩,⟨Z2204,(R (R Z5804 u38 38) u102 102),Z2204,Z2204⟩,⟨Z3013,(R (R Z6550 u98 98) u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z434 65),(R Z4146 u96 96),(R Z7768 u98 98),(R u65 Z434 65)⟩,⟨Z1363,(R (R Z5237 u36 36) u84 84),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5995,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,Z6695,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4756,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5480 u38 38) u102 102),Z1504,Z1504⟩,⟨(R Z2670 u36 36),(R Z6131 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3325,(R (R Z6843 u98 98) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R Z7332 u94 94),(R u65 Z63 65)⟩,⟨Z962,(R (R Z4991 u76 76) u96 96),Z962,Z962⟩,⟨Z1923,(R (R Z5714 u36 36) u96 96),Z1923,Z1923⟩,⟨(R u104 Z2899 104),(R Z6450 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z275,Z3832,(R Z7648 u98 98),Z275⟩,⟨(R Z1259 u17 17),Z5115,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5833 u112 112),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3063 127),Z6580,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4246 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1393,(R (R Z5265 u84 84) u96 96),Z1393,Z1393⟩,⟨(R u113 Z2527 113),Z6022,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3225 u94 94),(R Z6721 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z702,(R (R (R Z4850 u38 38) u96 96) u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5528 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2701 49),Z6160,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3394,(R Z6891 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R Z7365 u108 108),(R u65 Z128 65)⟩,⟨Z990,(R (R Z5015 u36 36) u76 76),Z990,Z990⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5742 u96 96),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u113 Z2943 113),Z6482,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,Z7686,(R u79 Z328 79)⟩,⟨Z1291,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1291,Z1291⟩,⟨Z2328,Z5875,Z2328,Z2328⟩,⟨Z3106,(R Z6612 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1409,(R (R Z5288 u84 84) u112 112),Z1409,Z1409⟩,⟨(R u49 Z2546 49),(R Z6060 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),Z6771,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4907 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5554 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6264,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,(R Z6991 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R Z7113 u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z4934 u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1801,(R Z5607 u96 96),Z1801,Z1801⟩,⟨(R u63 Z2811 63),Z6328,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3742,(R (R Z7578 u94 94) u98 98),(R (R Z193 u76 76) u84 84)⟩,⟨Z1141,(R (R Z5047 u76 76) u112 112),Z1141,Z1141⟩,⟨(R u106 Z2172 106),(R (R Z5779 u36 36) u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2997 106),(R Z6527 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7728 u94 94),(R u88 Z393 88)⟩,⟨Z1330,(R Z5214 u84 84),Z1330,Z1330⟩,⟨(R u106 Z2380 106),Z5972,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3154 127),(R Z6675 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z590,Z4686,Z590,Z590⟩,⟨Z1471,(R Z5458 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2624 113),Z6100,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3272 63),Z6827,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7136 u98 98),(R u65 Z34 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z4975 u76 76) u112 112),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R Z1892 u38 38),(R (R Z5672 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u40 40),Z6428,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R (R Z7633 u94 94) u98 98),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5071 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2229,(R (R Z5808 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z6556 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4182,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z5245 u84 84),Z1370,Z1370⟩,⟨(R Z2478 u40 40),Z6000,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3198,Z6703,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),(R Z4770 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,(R Z5495 u112 112),Z1512,Z1512⟩,⟨Z2681,Z6139,Z2681,Z2681⟩,⟨Z3351,(R Z6847 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7340,(R u1 Z91 1)⟩,⟨(R Z966 u84 84),(R (R Z4998 u76 76) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2001 u40 40),(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6455 u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u86 Z285 86),Z3847,(R Z7655 u108 108),(R u86 Z285 86)⟩,⟨Z1267,(R Z5134 u112 112),Z1267,Z1267⟩,⟨Z2295,(R Z5859 u112 112),Z2295,Z2295⟩,⟨Z3085,Z6588,Z3085,Z3085⟩⟩,⟨⟨Z491,(R Z4356 u112 112),Z491,Z491⟩,⟨Z1397,(R (R Z5271 u36 36) u84 84),Z1397,Z1397⟩,⟨(R u113 Z2531 113),Z6027,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3229 u94 94),Z6729,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z710,(R (R Z4871 u38 38) u102 102),Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2712 49),Z6166,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3415,(R Z6922 u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7396,Z141⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5019 u36 36) u76 76),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z5748 u96 96) u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2953 113),Z6490,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R (R (R Z7692 u94 94) u98 98) u108 108),(R u79 Z341 79)⟩,⟨Z1295,(R Z5156 u36 36),Z1295,Z1295⟩,⟨Z2340,(R Z5910 u94 94),Z2340,Z2340⟩,⟨Z3115,Z6619,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),(R Z4542 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,(R Z5302 u84 84),Z1413,Z1413⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6067,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3255 127),Z6777,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5558 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2755,Z6279,Z2755,Z2755⟩,⟨Z3465,Z7034,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,Z7117,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,(R (R Z5624 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u127 Z2834 127),Z6346,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R Z7585 u94 94),(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),(R (R Z5052 u76 76) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5787 u36 36),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3004,(R Z6535 u98 98),Z3004,Z3004⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4108 u76 76) u112 112),(R (R Z7736 u98 98) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1338 u82 82),(R (R Z5224 u84 84) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2398 u102 102) u112 112),Z5982,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3165 127),(R Z6680 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4734 u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,(R Z5463 u96 96),Z1493,Z1493⟩,⟨(R u113 Z2635 113),Z6112,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3292 127),(R Z6831 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,Z7171,(R u1 Z39 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4979 u76 76),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1897,(R (R Z5678 u38 38) u102 102),Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),Z6438,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3813,(R Z7639 u94 94),Z247⟩,⟨Z1239,Z5094,Z1239,Z1239⟩,⟨(R Z2237 u108 108),(R (R (R Z5812 u38 38) u102 102) u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3045 127),(R Z6562 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4210 u84 84) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1377,(R (R Z5254 u84 84) u112 112),Z1377,Z1377⟩,⟨(R u49 Z2511 49),(R Z6010 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3208,Z6708,Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4816 u36 36),Z671,Z671⟩,⟨(R Z1521 u22 22),(R Z5510 u96 96),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2690,Z6148,Z2690,Z2690⟩,⟨Z3359,(R Z6874 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R Z7348 u94 94) u108 108),(R u1 Z104 1)⟩,⟨(R u18 Z973 18),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u104 Z2007 104),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),Z6464,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3858,(R Z7678 u108 108),(R u15 Z302 15)⟩,⟨Z1280,(R (R Z5138 u36 36) u96 96),Z1280,Z1280⟩,⟨Z2304,(R Z5863 u112 112),Z2304,Z2304⟩,⟨Z3091,Z6594,Z3091,Z3091⟩⟩,⟨⟨(R u106 Z503 106),Z4422,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1401,(R (R Z5276 u36 36) u84 84),Z1401,Z1401⟩,⟨(R u113 Z2536 113),Z6032,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3240 63),(R Z6737 u94 94),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z719,(R (R Z4875 u38 38) u102 102),Z719,Z719⟩,⟨Z1629,(R Z5540 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2719 49),Z6244,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3434,Z6970,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z153,Z3699,(R Z7424 u98 98),Z153⟩,⟨(R u86 Z1051 86),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2104 u42 42),(R Z5752 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2961,(R (R Z6495 u94 94) u98 98),Z2961,Z2961⟩⟩,⟨⟨Z349,(R (R Z3939 u38 38) u102 102),(R (R Z7696 u94 94) u98 98),Z349⟩,⟨(R u18 Z1299 18),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2345,Z5942,Z2345,Z2345⟩,⟨(R Z3121 u108 108),Z6627,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z569,(R Z4568 u36 36),Z569,Z569⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5308 u84 84) u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2572 113),Z6080,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),(R Z6783 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4919 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,(R Z5581 u112 112),Z1782,Z1782⟩,⟨(R (R Z2777 u22 22) u38 38),Z6290,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3491,Z7065,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R (R Z7123 u94 94) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4965 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1850 104),(R Z5658 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2847 127),(R Z6406 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3761,(R Z7595 u98 98),(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),(R Z5056 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2191,(R (R Z5793 u38 38) u102 102),Z2191,Z2191⟩,⟨(R u106 Z3008 106),(R Z6540 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4122 u84 84),(R (R Z7761 u98 98) u108 108),(R u1 Z421 1)⟩,⟨Z1343,(R Z5232 u84 84),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5990 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3185,(R Z6687 u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z632 15),(R Z4745 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1497 u94 94),(R (R Z5473 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2654,Z6124,Z2654,Z2654⟩,⟨Z3318,(R Z6836 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3614,(R Z7297 u98 98),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z940 u17 17),(R (R Z4987 u76 76) u112 112),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1918 u102 102),Z5707,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2892 88),Z6446,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3826,(R Z7643 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨Z1251,(R (R Z5106 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2248,(R (R Z5816 u38 38) u102 102),Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6568 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z465,(R Z4234 u84 84),Z465,Z465⟩,⟨Z1388,(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),Z1388,Z1388⟩,⟨(R u49 Z2518 49),Z6016,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,Z6713,Z3215,Z3215⟩⟩,⟨⟨Z690,(R (R Z4829 u38 38) u102 102),Z690,Z690⟩,⟨(R Z1526 u22 22),Z5519,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2697 u84 84),Z6155,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3378,Z6881,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R Z7358 u98 98),(R u65 Z117 65)⟩,⟨Z980,(R (R Z5010 u76 76) u96 96),Z980,Z980⟩,⟨Z2029,(R Z5731 u96 96),Z2029,Z2029⟩,⟨(R u49 Z2929 49),(R Z6475 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7682,(R u15 Z315 15)⟩,⟨Z1286,(R (R Z5144 u96 96) u112 112),Z1286,Z1286⟩,⟨Z2318,(R Z5870 u112 112),Z2318,Z2318⟩,⟨Z3096,Z6600,Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4498 u112 112),Z512,Z512⟩,⟨Z1405,(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112),Z1405,Z1405⟩,⟨(R u49 Z2542 49),Z6054,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3247 63),Z6747,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4897,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5547 u36 36) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6254 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,Z6978,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3722,(R Z7436 u94 94),(R Z164 u36 36)⟩,⟨(R u86 Z1058 86),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2110 106),(R (R (R (R Z5757 u36 36) u38 38) u102 102) u112 112),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2986 u42 42),(R Z6512 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4014 u38 38) u102 102),(R Z7709 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1305 18),Z5184,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2352,Z5955,Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z6660,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z579,(R (R (R Z4608 u38 38) u102 102) u112 112),Z579,Z579⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5421 u36 36),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2597 49),Z6087,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3264,Z6817,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4925 u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R Z5588 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2783 86),Z6302,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3498,Z7081,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7106,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R Z4931 u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,(R (R Z5604 u96 96) u112 112),Z1798,Z1798⟩,⟨(R Z2800 u102 102),(R Z6312 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R Z7568 u98 98),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5044 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2135,(R Z5774 u36 36),Z2135,Z2135⟩,⟨Z2992,(R Z6521 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4078 u76 76) u96 96),(R (R Z7725 u94 94) u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1317,Z5192,Z1317,Z1317⟩,⟨(R Z2371 u42 42),Z5967,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3151 127),Z6668,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z587,(R Z4636 u112 112),Z587,Z587⟩,⟨Z1465,(R (R Z5445 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2621 113),Z6095,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3269 63),(R Z6824 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R (R Z7132 u98 98) u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R (R Z5663 u36 36) u38 38) u102 102),Z1871,Z1871⟩,⟨Z2859,Z6414,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3767,Z7629,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2212,(R (R Z5805 u38 38) u102 102),Z2212,Z2212⟩,⟨Z3018,(R (R Z6551 u98 98) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4154 u38 38) u102 102),(R Z7809 u108 108),(R u65 Z437 65)⟩,⟨Z1364,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1364,Z1364⟩,⟨(R Z2475 u40 40),Z5996,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3195,Z6696,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),(R Z4757 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z5484 u112 112),Z1506,Z1506⟩,⟨(R Z2671 u36 36),(R Z6132 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3326,(R Z6844 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7333 u98 98),(R u65 Z66 65)⟩,⟨Z963,(R (R Z4992 u36 36) u76 76),Z963,Z963⟩,⟨Z1977,(R (R Z5715 u36 36) u96 96),Z1977,Z1977⟩,⟨(R u88 Z2900 88),(R Z6451 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u86 Z276 86),Z3841,(R Z7649 u98 98),(R u86 Z276 86)⟩,⟨(R Z1260 u17 17),(R (R Z5118 u38 38) u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5834 u112 112),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3068,(R Z6583 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4334 u38 38) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1394,(R (R Z5266 u84 84) u96 96),Z1394,Z1394⟩,⟨(R u113 Z2528 113),Z6023,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3226 u94 94),Z6723,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z704,(R (R Z4855 u96 96) u112 112),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5529,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2705 49),Z6162,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3395,Z6900,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R Z7389 u108 108),(R u65 Z129 65)⟩,⟨(R Z995 u24 24),(R (R Z5016 u36 36) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R Z5743 u96 96) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u113 Z2946 113),Z6483,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,Z7687,(R u79 Z331 79)⟩,⟨Z1292,(R (R Z5153 u36 36) u112 112),Z1292,Z1292⟩,⟨Z2329,Z5879,Z2329,Z2329⟩,⟨Z3108,Z6615,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1410,(R (R Z5299 u84 84) u112 112),Z1410,Z1410⟩,⟨(R u49 Z2547 49),(R Z6062 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),(R Z6774 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4909 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5555 u38 38) u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6270,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3462,(R Z6998 u98 98),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,Z7114,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z4935 u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R (R Z5613 u36 36) u112 112),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3745,(R Z7580 u94 94),Z194⟩,⟨Z1142,(R Z5049 u76 76),Z1142,Z1142⟩,⟨(R u106 Z2181 106),(R (R Z5783 u36 36) u112 112),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3001 106),(R Z6531 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4098 u76 76),(R Z7729 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5218 u84 84) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u106 Z2381 106),Z5978,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3162 127),(R Z6676 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z591,(R Z4694 u112 112),Z591,Z591⟩,⟨Z1490,(R (R Z5460 u96 96) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3273 63),Z6828,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7144,Z35⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z4976 u76 76),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1893 u38 38),(R (R Z5674 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),(R Z6430 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z3795,(R Z7634 u94 94),(R u65 Z238 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5072 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2230,(R (R Z5809 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z6558 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4198 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R Z5246 u84 84),Z1371,Z1371⟩,⟨(R Z2479 u40 40),Z6006,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3199,Z6704,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4773 u84 84) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,Z5497,Z1513,Z1513⟩,⟨Z2684,Z6140,Z2684,Z2684⟩,⟨Z3352,(R Z6858 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7341,(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R Z5000 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2002 u40 40),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6456 u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u86 Z287 86),Z3848,(R Z7662 u108 108),(R u86 Z287 86)⟩,⟨Z1268,Z5135,Z1268,Z1268⟩,⟨Z2300,Z5860,Z2300,Z2300⟩,⟨Z3086,Z6590,Z3086,Z3086⟩⟩,⟨⟨(R u106 Z492 106),Z4370,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1398,(R (R (R Z5273 u36 36) u84 84) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2532 113),Z6028,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3233 63),Z6732,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,(R (R (R Z4872 u38 38) u102 102) u112 112),Z712,Z712⟩,⟨Z1619,(R Z5534 u96 96),Z1619,Z1619⟩,⟨(R u49 Z2713 49),Z6168,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3417,Z6929,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3686,(R Z7412 u94 94),Z146⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5020 u36 36) u76 76),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R Z5749 u96 96) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u113 Z2955 113),Z6491,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R (R Z7693 u94 94) u98 98),(R u79 Z343 79)⟩,⟨(R u18 Z1296 18),(R (R Z5157 u38 38) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2342,(R Z5915 u98 98),Z2342,Z2342⟩,⟨(R Z3118 u108 108),Z6620,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4554 u36 36) u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1414,(R (R Z5303 u84 84) u112 112),Z1414,Z1414⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6068,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3256 127),Z6778,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4916 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5562 u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2764,Z6280,Z2764,Z2764⟩,⟨Z3467,Z7056,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R (R Z7118 u94 94) u98 98),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4960 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1814,(R (R Z5653 u36 36) u96 96),Z1814,Z1814⟩,⟨(R u127 Z2837 127),Z6347,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R Z7587 u94 94),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R (R Z5053 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z5790 u38 38) u102 102),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z3005 106),(R Z6536 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z406,(R Z4110 u76 76),(R Z7737 u98 98),Z406⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5225 u36 36) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2401,Z5983,Z2401,Z2401⟩,⟨(R u127 Z3166 127),(R Z6683 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4737 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),(R (R (R Z5464 u36 36) u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2636 113),Z6118,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),(R Z6833 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3601,Z7172,(R u1 Z40 1)⟩,⟨Z917,(R (R Z4980 u76 76) u96 96),Z917,Z917⟩,⟨Z1911,(R (R Z5679 u38 38) u102 102),Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),Z6440,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3816,(R Z7640 u94 94),Z249⟩,⟨Z1241,Z5103,Z1241,Z1241⟩,⟨(R Z2238 u108 108),(R (R (R Z5813 u38 38) u102 102) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3049 127),(R Z6563 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R (R (R Z4218 u38 38) u84 84) u102 102),Z455,Z455⟩,⟨Z1381,(R Z5255 u84 84),Z1381,Z1381⟩,⟨(R u49 Z2514 49),(R Z6011 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3209,Z6710,Z3209,Z3209⟩⟩,⟨⟨Z685,(R (R Z4817 u38 38) u102 102),Z685,Z685⟩,⟨(R Z1522 u22 22),(R Z5511 u36 36),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2694,(R Z6150 u108 108),Z2694,Z2694⟩,⟨Z3372,(R Z6875 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z113,Z3642,(R Z7350 u94 94),Z113⟩,⟨(R u18 Z974 18),(R (R Z5006 u76 76) u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u104 Z2009 104),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),Z6472,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R Z7679 u108 108),(R u15 Z305 15)⟩,⟨Z1282,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1282,Z1282⟩,⟨Z2312,(R Z5864 u112 112),Z2312,Z2312⟩,⟨Z3093,Z6595,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4434 u38 38) u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1402,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2538 113),Z6040,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3241 63),(R Z6738 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4890 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),(R Z5541 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),Z6246,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3436,(R Z6971 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z158,Z3703,(R Z7429 u108 108),Z158⟩,⟨(R u86 Z1052 86),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2105 u42 42),(R (R (R Z5753 u36 36) u38 38) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2965,(R (R Z6496 u94 94) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z353,Z3978,(R (R Z7700 u94 94) u108 108),Z353⟩,⟨(R u18 Z1302 18),(R (R Z5162 u38 38) u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2347,Z5943,Z2347,Z2347⟩,⟨(R Z3122 u108 108),Z6628,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z574,(R (R Z4598 u38 38) u102 102),Z574,Z574⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5309 u84 84) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6082 u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3260 127),Z6806,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4920 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R Z5583 u112 112),Z1783,Z1783⟩,⟨(R (R Z2778 u22 22) u38 38),Z6291,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3493,Z7067,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7125 u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R Z4966 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1851 104),(R (R Z5659 u96 96) u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2849 127),(R Z6408 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,(R Z7596 u98 98),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),(R Z5059 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2197,(R (R Z5795 u38 38) u102 102),Z2197,Z2197⟩,⟨Z3009,(R Z6546 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z423 1),Z4134,(R (R Z7762 u98 98) u108 108),(R u1 Z423 1)⟩,⟨Z1349,(R Z5234 u84 84),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5991 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3186,(R Z6688 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z634 15),(R Z4746 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R (R Z5475 u38 38) u102 102),Z1499,Z1499⟩,⟨Z2665,(R Z6126 u94 94),Z2665,Z2665⟩,⟨Z3320,(R Z6837 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R Z7321 u94 94),(R u1 Z44 1)⟩,⟨(R Z941 u17 17),(R Z4988 u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1919 u102 102),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6447,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3829,(R Z7644 u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨Z1254,(R Z5111 u112 112),Z1254,Z1254⟩,⟨Z2249,(R Z5824 u112 112),Z2249,Z2249⟩,⟨(R u127 Z3057 127),Z6571,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,(R (R Z4240 u84 84) u112 112),Z471,Z471⟩,⟨Z1389,(R (R Z5260 u84 84) u96 96),Z1389,Z1389⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6018,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3217,Z6715,Z3217,Z3217⟩⟩,⟨⟨Z691,(R Z4838 u96 96),Z691,Z691⟩,⟨Z1553,(R Z5521 u96 96),Z1553,Z1553⟩,⟨(R Z2698 u84 84),Z6156,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3380,Z6882,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R Z7359 u98 98),(R u65 Z118 65)⟩,⟨(R u18 Z984 18),(R (R Z5011 u76 76) u96 96),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u104 Z2062 104),(R (R Z5739 u96 96) u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2932 49),(R Z6476 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3866,Z7683,(R u15 Z317 15)⟩,⟨Z1287,(R Z5145 u96 96),Z1287,Z1287⟩,⟨Z2319,(R Z5871 u112 112),Z2319,Z2319⟩,⟨Z3097,Z6607,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z513 15),Z4502,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1406,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1406,Z1406⟩,⟨(R u49 Z2543 49),Z6055,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3248 127),Z6767,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4899 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5548 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6255 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,Z6979,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3725,(R Z7441 u94 94),(R Z165 u36 36)⟩,⟨(R u86 Z1059 86),(R Z5030 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2112 106),(R (R (R Z5758 u36 36) u38 38) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2988 u42 42),(R (R Z6514 u94 94) u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4036 u112 112),(R Z7711 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R u18 Z1306 18),(R Z5187 u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2358,Z5956,Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6662,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z580,(R (R Z4610 u38 38) u102 102),Z580,Z580⟩,⟨Z1447,(R (R Z5422 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z6088,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3265 63),(R Z6818 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R (R Z5589 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2788 86),Z6303,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3505,Z7095,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R Z7107 u94 94),(R u1 Z7 1)⟩,⟨(R u79 Z757 79),(R (R Z4932 u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,(R Z5605 u96 96),Z1799,Z1799⟩,⟨Z2806,Z6314,Z2806,Z2806⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3735,Z7575,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5045 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 Z2168 106),(R (R Z5775 u36 36) u112 112),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2994 106),(R Z6522 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z7726 u94 94) u108 108),(R u88 Z391 88)⟩,⟨Z1318,(R Z5208 u84 84),Z1318,Z1318⟩,⟨(R (R Z2373 u38 38) u42 42),Z5968,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),Z6670,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z588,Z4674,Z588,Z588⟩,⟨Z1469,(R (R Z5454 u36 36) u96 96),Z1469,Z1469⟩,⟨(R u113 Z2622 113),Z6098,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3270 63),Z6825,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7134 u98 98),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4973 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5666 u36 36),Z1885,Z1885⟩,⟨Z2860,Z6416,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),Z3773,Z7631,(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5068 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2214,(R (R Z5806 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u63 Z3019 63),(R (R Z6552 u98 98) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4174 u112 112),(R Z7846 u108 108),(R u65 Z440 65)⟩,⟨Z1366,(R Z5239 u84 84),Z1366,Z1366⟩,⟨(R Z2476 u40 40),Z5998,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3196,Z6700,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),(R Z4758 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,Z5486,Z1507,Z1507⟩,⟨Z2678,Z6135,Z2678,Z2678⟩,⟨Z3327,(R Z6845 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3620,(R Z7338 u108 108),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z964 u84 84),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1989,(R (R Z5716 u36 36) u96 96),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6452 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u86 Z281 86),Z3842,(R Z7650 u98 98),(R u86 Z281 86)⟩,⟨Z1262,(R Z5127 u96 96),Z1262,Z1262⟩,⟨(R (R Z2266 u36 36) u42 42),Z5855,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3071,(R Z6584 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4336 u38 38) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1395,(R (R Z5267 u84 84) u96 96),Z1395,Z1395⟩,⟨(R u113 Z2529 113),Z6024,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3227 u94 94),(R Z6726 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z706,(R (R (R Z4859 u36 36) u38 38) u102 102),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5531,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),Z6163,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3397,Z6920,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,Z7392,(R u65 Z130 65)⟩,⟨Z1023,(R (R (R Z5017 u36 36) u76 76) u112 112),Z1023,Z1023⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5746 u96 96),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6484,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R (R Z7689 u94 94) u98 98),(R u79 Z335 79)⟩,⟨(R u18 Z1293 18),(R Z5154 u36 36),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2331,Z5882,Z2331,Z2331⟩,⟨Z3110,Z6616,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4538 u96 96) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1411,(R Z5300 u84 84),Z1411,Z1411⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6063 u98 98),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3253 127),Z6775,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4910 u76 76) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5556 u38 38) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2750,Z6272,Z2750,Z2750⟩,⟨Z3463,(R Z7028 u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3543,Z7115,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z761 15),(R (R Z4936 u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,(R (R Z5619 u38 38) u102 102),Z1810,Z1810⟩,⟨(R u63 Z2815 63),Z6338,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3746,(R (R Z7583 u94 94) u108 108),(R u1 Z195 1)⟩,⟨Z1145,(R Z5050 u76 76),Z1145,Z1145⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z5784 u36 36) u112 112),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3002,(R Z6532 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u88 Z396 88),(R Z4100 u76 76),(R Z7730 u94 94),(R u88 Z396 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5222 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2384,Z5980,Z2384,Z2384⟩,⟨(R u127 Z3163 127),(R Z6678 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R Z4712 u112 112),Z618,Z618⟩,⟨Z1491,(R Z5461 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2633 113),Z6108,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3274 63),(R (R Z6829 u94 94) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7165 u108 108),(R u1 Z36 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4977 u76 76),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1894 u38 38),(R (R (R Z5676 u38 38) u102 102) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6432 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R Z7637 u94 94),(R u65 Z239 65)⟩,⟨Z1235,(R Z5091 u96 96),Z1235,Z1235⟩,⟨Z2235,(R (R Z5810 u38 38) u102 102),Z2235,Z2235⟩,⟨(R u63 Z3030 63),(R Z6559 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4202 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,(R (R Z5247 u84 84) u96 96),Z1375,Z1375⟩,⟨(R u49 Z2509 49),Z6007,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3200,Z6706,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R Z5504 u112 112),Z1516,Z1516⟩,⟨Z2685,Z6146,Z2685,Z2685⟩,⟨Z3355,Z6860,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,Z7342,(R u1 Z101 1)⟩,⟨Z969,(R Z5001 u76 76),Z969,Z969⟩,⟨(R u104 Z2004 104),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,Z6460,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z290 86),Z3849,Z7664,(R u86 Z290 86)⟩,⟨Z1273,Z5136,Z1273,Z1273⟩,⟨Z2301,Z5861,Z2301,Z2301⟩,⟨Z3087,Z6591,Z3087,Z3087⟩⟩,⟨⟨(R u106 Z495 106),Z4374,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1399,(R (R Z5274 u36 36) u84 84),Z1399,Z1399⟩,⟨(R u113 Z2533 113),Z6030,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3234 63),Z6735,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,(R (R Z4873 u38 38) u102 102),Z715,Z715⟩,⟨(R Z1627 u24 24),(R (R Z5538 u96 96) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2717 49),Z6236,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3418,(R Z6935 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z147,Z3688,Z7422,Z147⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2083,(R Z5750 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6492,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R (R Z7694 u94 94) u98 98),(R u79 Z344 79)⟩,⟨(R u18 Z1297 18),(R (R Z5159 u38 38) u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2343,Z5930,Z2343,Z2343⟩,⟨Z3119,Z6624,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4556 u36 36) u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1424,(R Z5306 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2568 113),Z6078,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3257 127),Z6781,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4917 u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5573 u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2775 u22 22),Z6284,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3488,(R Z7057 u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R Z7119 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R Z4962 u76 76) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1815,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1815,Z1815⟩,⟨(R u127 Z2840 127),Z6348,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,(R (R Z7592 u98 98) u108 108),(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),(R Z5054 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z5791 u38 38) u102 102),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3006,(R Z6538 u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),(R Z4112 u76 76),(R (R Z7759 u98 98) u108 108),(R u1 Z414 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5226 u38 38) u84 84) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5986 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,(R Z6684 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4740 u76 76) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1495 u94 94),(R (R Z5469 u36 36) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2645,Z6120,Z2645,Z2645⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z6834 u94 94) u108 108),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3602,Z7295,(R u18 (R u1 Z41 1) 18)⟩,⟨Z922,(R (R Z4981 u36 36) u76 76),Z922,Z922⟩,⟨Z1912,(R Z5704 u112 112),Z1912,Z1912⟩,⟨Z2886,Z6444,Z2886,Z2886⟩⟩,⟨⟨(R Z268 u22 22),Z3817,(R Z7641 u94 94),(R Z268 u22 22)⟩,⟨Z1242,(R Z5104 u96 96),Z1242,Z1242⟩,⟨(R Z2240 u108 108),(R (R Z5814 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3050 127),(R Z6566 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R (R (R Z4219 u38 38) u84 84) u102 102),Z459,Z459⟩,⟨Z1382,(R Z5257 u84 84),Z1382,Z1382⟩,⟨(R u49 Z2515 49),(R Z6012 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3211,Z6711,Z3211,Z3211⟩⟩,⟨⟨Z688,Z4820,Z688,Z688⟩,⟨(R Z1524 u22 22),(R (R Z5512 u38 38) u102 102),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2695 u84 84),(R Z6151 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3373,(R Z6876 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R Z7352 u94 94),(R u65 Z115 65)⟩,⟨Z978,(R (R (R Z5008 u76 76) u96 96) u112 112),Z978,Z978⟩,⟨(R u104 Z2010 104),(R (R Z5728 u96 96) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2926 49),(R Z6473 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R Z7680 u108 108),(R u15 Z308 15)⟩,⟨Z1283,(R Z5140 u96 96),Z1283,Z1283⟩,⟨Z2313,Z5867,Z2313,Z2313⟩,⟨Z3094,Z6596,Z3094,Z3094⟩⟩,⟨⟨(R u106 Z505 106),(R Z4454 u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1403,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1403,Z1403⟩,⟨(R u113 Z2540 113),Z6050,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3244 63),Z6745,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4892,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1631 u24 24),(R (R (R Z5542 u36 36) u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),Z6248,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3437,(R Z6972 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z162,Z3706,Z7431,Z162⟩,⟨(R u86 Z1053 86),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2107 u42 42),(R (R (R Z5755 u36 36) u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2972,(R Z6500 u94 94),Z2972,Z2972⟩⟩,⟨⟨Z354,Z4002,(R Z7701 u94 94),Z354⟩,⟨(R u18 Z1303 18),(R (R Z5163 u38 38) u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2348,Z5950,Z2348,Z2348⟩,⟨(R Z3123 u108 108),(R Z6655 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z577,(R (R Z4600 u38 38) u102 102),Z577,Z577⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5310 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2594,(R Z6083 u108 108),Z2594,Z2594⟩,⟨(R u127 Z3261 127),(R Z6807 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4923 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z5585,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6292,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3495,Z7070,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R Z7126 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R Z4967 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1854,(R Z5660 u96 96),Z1854,Z1854⟩,⟨(R u127 Z2850 127),(R Z6410 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7604,(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),(R Z5061 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2198,(R (R Z5802 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u106 Z3010 106),(R Z6547 u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4138,(R Z7766 u98 98),(R u1 Z424 1)⟩,⟨Z1350,(R Z5235 u84 84),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5992 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3190,Z6691,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4747 u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1501,Z1501⟩,⟨(R Z2668 u36 36),(R Z6128 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3321,(R Z6838 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3616,(R Z7322 u98 98),(R u18 (R u1 Z45 1) 18)⟩,⟨Z960,(R Z4989 u76 76),Z960,Z960⟩,⟨(R Z1920 u102 102),(R (R Z5711 u36 36) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2897 104),Z6448,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3830,(R Z7646 u98 98),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1256 u17 17),Z5112,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2252,Z5826,Z2252,Z2252⟩,⟨(R u127 Z3061 127),Z6572,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z480,(R Z4242 u84 84),Z480,Z480⟩,⟨Z1390,(R (R Z5262 u84 84) u96 96),Z1390,Z1390⟩,⟨(R u113 Z2525 113),Z6019,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3220,Z6719,Z3220,Z3220⟩⟩,⟨⟨Z694,(R Z4839 u36 36),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5522 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2699 u84 84),Z6158,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3392,Z6889,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R Z7360 u98 98),(R u65 Z126 65)⟩,⟨(R u18 Z985 18),(R (R (R (R Z5012 u36 36) u38 38) u76 76) u102 102),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u104 Z2063 104),(R Z5740 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2935,Z6479,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z318 15),Z3868,Z7684,(R u15 Z318 15)⟩,⟨Z1288,(R Z5146 u96 96),Z1288,Z1288⟩,⟨Z2326,Z5872,Z2326,Z2326⟩,⟨Z3099,Z6608,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),Z4506,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1407,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2544 49),Z6056,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3249 127),(R Z6768 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4904 u76 76) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5550 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6256 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,(R (R Z6982 u94 94) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z174,Z3726,(R Z7443 u94 94),Z174⟩,⟨Z1075,(R (R Z5032 u76 76) u112 112),Z1075,Z1075⟩,⟨(R u106 Z2113 106),(R (R (R Z5759 u36 36) u38 38) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2989 u42 42),(R (R Z6516 u94 94) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4050 u76 76),(R Z7720 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1307,(R Z5189 u112 112),Z1307,Z1307⟩,⟨Z2364,Z5958,Z2364,Z2364⟩,⟨(R u63 Z3128 63),Z6663,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z581,(R (R Z4614 u38 38) u102 102),Z581,Z581⟩,⟨Z1452,(R Z5427 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2606 49),Z6090,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3266 63),(R Z6819 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨Z2790,(R Z6307 u94 94),Z2790,Z2790⟩,⟨Z3510,(R Z7096 u94 94),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32186 ok32186)
