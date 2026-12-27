import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26089 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178861) (lf 891816087292264508) (lf 90117)) (node (lf 57727112241161) (lf 8855220874082240544808) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 90166933094408) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 119859854393388) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154452497) (lf 102258876825644) (lf 3154452497) (lf 3154452497)) (node (lf 64327672078421) (lf 1004396185324437524) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 6936777489418304241676) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165808402580) (lf 1135043458626453624) (lf 101165808402580) (lf 101165808402580)) (node (lf 100617327796375) (lf 8855419035764380090414) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1004406082405629994) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 990873288862040084) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 1117009263874179088) (lf 1826971) (lf 1826971)) (node (lf 1564735) (lf 981901273039798336) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1062958376529264710) (lf 7852630117) (lf 7852630117)) (node (lf 3408183) (lf 6936741474914936373286) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3187075) (lf 9002956972751445442630) (lf 1597579)) (node (lf 32438747504683) (lf 963862685005905960) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750412361) (lf 122607492284424) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194641) (lf 1062950674377408520) (lf 7584194641) (lf 7584194641))) (node (node (lf 13892706439) (lf 963877534855512118) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 13422362668) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 860280998322323492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950812216) (lf 990868890010189836) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627467) (lf 100059182366736) (lf 12550627467) (lf 12550627467)) (node (lf 16711622839) (lf 954873077803057204) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520916) (lf 1004413779524010034) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3187075) (lf 6936777502612443775012) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 95667980976156) (lf 319523) (lf 319523)) (node (lf 178127595274244) (lf 8855365006862502707272) (lf 178127595274244) (lf 178127595274244)) (node (lf 7986798631) (lf 1099000918584492112) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 846770195413827626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 10939105296) (lf 11074183301) (lf 11074183301)) (node (lf 7315234859) (lf 8265105207707556298792) (lf 7315234859) (lf 7315234859)) (node (lf 131955422773448) (lf 129757338238984) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577880243) (lf 6980042760) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 963886874261880876) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553853078) (lf 990896932388569124) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 738671709728833556) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 100059182432272) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029098) (lf 12214337590) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 1004418177973239864) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293461) (lf 7305757420083579682852) (lf 3293461) (lf 3293461))) (node (node (lf 1026913085091496068) (lf 109961632350236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 116562057658446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 134153237332056) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490127) (lf 846774592386596914) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1138699) (lf 1135014318951071772) (lf 1138699) (lf 1138699)) (node (lf 59927477723149) (lf 1116988373152940076) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 1004413776973873164) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 7305649320498383061004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 16913031292) (lf 10537312389) (lf 10537312389)) (node (lf 33538661720085) (lf 837765192095268910) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072629275) (lf 1004411579695415334) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180253) (lf 7305757411287486660628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414155484147122316) (lf 119852807749648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311925) (lf 9298140900131284402234) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 990896933999181884) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 936838888352776228) (lf 3309861) (lf 3309861))) (node (node (lf 100617059360903) (lf 8265123215508996046876) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 138553095848026) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 76971719622664) (lf 15772246187) (lf 15772246187)) (node (lf 3440993) (lf 846777891995222072) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 9002947960054632546364) (lf 155659)) (node (lf 31338833158153) (lf 11274715176) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 12818571352) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 846767993437601800) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771370446980) (lf 138549404860460) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583686673) (lf 1008908577555300396) (lf 7583686673) (lf 7583686673)) (node (lf 7852499029) (lf 1004411578487455764) (lf 7852499029) (lf 7852499029)) (node (lf 16577781975) (lf 828739304229896204) (lf 16577781975) (lf 16577781975))) (node (node (lf 12349341846) (lf 783718697226534928) (lf 12349341846) (lf 12349341846)) (node (lf 9076653869361651826838) (lf 1135007169977434164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 1004418177033715754) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 747687705076613156) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 1080987063388209168) (lf 1826959) (lf 1826959)) (node (lf 1564859) (lf 1080981565829988416) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 1004418179181199434) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 8707709970787567370278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3416479) (lf 1098987168515031110) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1134999473396121640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 108864469516296) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175186156) (lf 103361072824328) (lf 16175186156) (lf 16175186156))) (node (node (lf 44531361882121) (lf 1135014320695902262) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878454323) (lf 1080973869248479276) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254355) (lf 860288694903832612) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905708437688) (lf 1062926485121990668) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 33537051025421) (lf 113254932512784) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064487979) (lf 14227767348) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232471708) (lf 122607492595762) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326211) (lf 8117369123332002562084) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 954848888547082268) (lf 1368227) (lf 1368227)) (node (lf 12027664488512367419398) (lf 9298113886230101524552) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16577781959) (lf 115461539561554) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 9002902914162754109482) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 123158389325840) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898317) (lf 9150666016837537234984) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1004384090159480844) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1098999263142838280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 13826023502) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 1117009263874179116) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348809) (lf 1062954526426628132) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727732084845) (lf 6936741465019331723284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506840682645) (lf 131948911951888) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548349) (lf 1135007169977516086) (lf 1548349) (lf 1548349)) (node (lf 1013431976714698912) (lf 105015709335608) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440925) (lf 846766895805202468) (lf 3440925) (lf 3440925))) (node (node (lf 30239724199943) (lf 113260167282716) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028807) (lf 131955220676686) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 1099000919389798492) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 891810588660383794) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9597722763) (lf 11275624488) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 109955995041836) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 122604942458892) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 738667311682322444) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237015) (lf 1117009268907638868) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 1135002771930906670) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510733373595) (lf 105014501244966) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 8117414150532183326740) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221207) (lf 138546787123216) (lf 221207) (lf 221207)) (node (lf 33538661785629) (lf 1080973869248479296) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 1062972120223285308) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 945846087607533604) (lf 3244331) (lf 3244331))) (node (node (lf 8486285992611741450374) (lf 837761893560320040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646790) (lf 136355548954736) (lf 1646790) (lf 1646790)) (node (lf 110016824881924623630630956) (lf 801722100888010760) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162467) (lf 891813887195267128) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1062952873400926268) (lf 1204357)) (node (lf 7046897705) (lf 819747495453573160) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300615) (lf 122605478772744) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 891806189405683720) (lf 16040911023) (lf 16040911023))) (node (node (lf 10470137988) (lf 1597492) (lf 10470137988) (lf 10470137988)) (node (lf 4362444817) (lf 113254932676652) (lf 4362444817) (lf 4362444817)) (node (lf 134705007206611) (lf 122605479329812) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 7748479264659274694668) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 11274616848) (lf 6107144219) (lf 6107144219)) (node (lf 31339772813353) (lf 1135009369000722484) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890977949) (lf 122606955855914) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067577) (lf 7305676355290286866468) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 783712100156801052) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 1135039055815114816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 122609103339594) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 6936804527508742930474) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1062963868517335120) (lf 1409392645)) (node (lf 837765199679471754) (lf 9150485872852442087464) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843385361) (lf 122609505796104) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679251) (lf 108857557303304) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 1008913531397734458) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 14227767340) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 891817740586237988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615731) (lf 6567779561946705330196) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569869) (lf 131948911886352) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 963886874261880884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 122607492726834) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 6936804524210208047140) (lf 3326217) (lf 3326217))) (node (node (lf 29140078370853) (lf 100066027552796) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 9150548940839411433544) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 1098993765584617535) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 1062942977796276266) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 900827138327379996) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 95661806960684) (lf 3020201997) (lf 3020201997)) (node (lf 50033618214931) (lf 1004393985764278284) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305913909) (lf 6272559594774731063308) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 1117010363385823276) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769429) (lf 860280998456541222) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329366109) (lf 7305712375291212873748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386137229) (lf 1080963973643681808) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311931) (lf 12482773050) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 891816085010505788) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 9002857874867945439268) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120685952419553314) (lf 123155772080156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964745) (lf 136353669906516) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 134155384815720) (lf 16040960235) (lf 16040960235)) (node (lf 3178841) (lf 97863514914866) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11476787339) (lf 13086654508) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 123151745187884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973385299) (lf 1062954524816015372) (lf 5973385299) (lf 5973385299)) (node (lf 1135043461982748884) (lf 6936723446222775697420) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237127) (lf 1117010363385823267) (lf 1237127) (lf 1237127)) (node (lf 93696104730989123407855654) (lf 1080959575597252654) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 105014501376038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054572732) (lf 9002902902068126203924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319067) (lf 13825064976) (lf 1319067) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 14630469696) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925315) (lf 1004417079401119814) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 990882084149723172) (lf 3162419) (lf 3162419))) (node (node (lf 2751782949) (lf 954855485616783400) (lf 2751782949) (lf 2751782949)) (node (lf 1486237360290619402) (lf 9150593980134220103758) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104396091621) (lf 765702099425329160) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309923) (lf 101162049798200) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1098981670956892220) (lf 1204359)) (node (lf 11342758052) (lf 8264979106917989695528) (lf 11342758052) (lf 11342758052)) (node (lf 8781650092566125297862) (lf 122606686879752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 97862440861704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 138551552344116) (lf 5301985295) (lf 5301985295)) (node (lf 7583834153) (lf 123151745286188) (lf 7583834153) (lf 7583834153)) (node (lf 134155184283858) (lf 1062972117538930708) (lf 134155184283858) (lf 134155184283858)) (node (lf 66528306077753) (lf 9002857861673805905932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 1116985074618007568) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023605) (lf 131948912050228) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218709) (lf 860290894866645042) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 765702103586127908) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319069) (lf 10469343260) (lf 1319069) (lf 1319069)) (node (lf 178127595274312) (lf 123158724870216) (lf 178127595274312) (lf 178127595274312)) (node (lf 7047274567) (lf 1004418179583852624) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 7305757423382114566186) (lf 3408193) (lf 3408193)))) (node (node (node (lf 172037) (lf 3473791) (lf 1098993765584797778) (lf 172037)) (node (lf 8633913991695749628042) (lf 131952670539816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 122610311200776) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846332147) (lf 114356189265928) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 1597504) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376620322978) (lf 16107044908) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 945860936114782244) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 7674584206371291693076) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 900815587817930768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 981902372551442484) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 1099000916571226162) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 828752497295687716) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414894044026257412) (lf 10469507100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489772093634) (lf 8855446071655795523656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487820872) (lf 12818645080) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244363) (lf 7305739413381651562546) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 981891931620196380) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234829) (lf 954858784151683116) (lf 7315234829) (lf 7315234829)) (node (lf 12470512453668838203410) (lf 1004403881369075724) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 112434676543674628493180980) (lf 9002677717688710758412) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 16107044899) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524332597) (lf 1117015860944044076) (lf 64325524332597) (lf 64325524332597)) (node (lf 12691900403601495457864) (lf 860288695038050342) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 114852675792889672658419772) (lf 801722104512135188) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 524304) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064438813) (lf 1135009369000771642) (lf 33539064438813) (lf 33539064438813)) (node (lf 876579) (lf 945860937725395004) (lf 876579) (lf 876579)) (node (lf 3178789) (lf 891802893152731172) (lf 3178789) (lf 3178789))) (node (node (lf 96218610196615) (lf 9150512887853136592924) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047159881) (lf 136353804124246) (lf 7047159881) (lf 7047159881)) (node (lf 16040943819) (lf 765688905285599240) (lf 16040943819) (lf 16040943819)) (node (lf 3277149) (lf 1098976173398753330) (lf 3277149) (lf 3277149)))) (node (node (node (lf 7453250302387237781643) (lf 109962102112300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 100059853537324) (lf 4362461229) (lf 4362461229)) (node (lf 7852433491) (lf 860277698713649172) (lf 7852433491) (lf 7852433491)) (node (lf 8121147447) (lf 7305676342096147333132) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 1117012567442522202) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957911) (lf 123156980039726) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 1098983323579875366) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 8117513229723985657876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 16107044880) (lf 1826977) (lf 1826977)) (node (lf 138551150198940) (lf 16912449600) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 122608834773062) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 9003001990056021557284) (lf 3375413) (lf 3375413))) (node (node (lf 3825541159) (lf 783718697629237288) (lf 3825541159) (lf 3825541159)) (node (lf 981897982089117834) (lf 9150566961834990714964) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168874) (lf 891802890870751240) (lf 138554573168874) (lf 138554573168874)) (node (lf 3228009) (lf 9003074058645175894072) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 9002902924058358759484) (lf 155653)) (node (lf 3825541157) (lf 9150368779262130241576) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139655) (lf 122606552866852) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 1062939679260966920) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652990688889487364) (lf 131948911886371) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686697) (lf 12482723884) (lf 7583686697) (lf 7583686697)) (node (lf 51133264076821) (lf 1004400583371014164) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 6936804511016068513804) (lf 16712130743) (lf 16712130743))) (node (node (lf 10738647188) (lf 85764859985936) (lf 10738647188) (lf 10738647188)) (node (lf 135801968418983) (lf 9298140893534214635566) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 891817740988891178) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 9003001981259928535060) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 1135023662652096528) (lf 1237135) (lf 1237135)) (node (lf 532543) (lf 1080980466318344256) (lf 532543) (lf 532543)) (node (lf 893029) (lf 1062972120894373958) (lf 893029) (lf 893029)) (node (lf 3424567) (lf 8707628905994274553894) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3219847) (lf 108858631192646) (lf 1597587)) (node (lf 58827026571307) (lf 1008898681950699560) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843434569) (lf 122607894986760) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 891816085010481160) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892968591) (lf 981891933365026870) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 954873077803057196) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184283796) (lf 1004396186398179364) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905775554745) (lf 76972793987084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 4295327760) (lf 14698111115) (lf 14698111115)) (node (lf 16711622825) (lf 963880277192015924) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 945860937054306354) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3219847) (lf 7305712384087305895972) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 837755296490618908) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 7896161336625625464904) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 115461539430482) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 8707709972986590625834) (lf 3178821) (lf 3178821)))) (node (node (node (lf 90169886736517) (lf 13086588944) (lf 90169886736517) (lf 90169886736517)) (node (lf 33538124898341) (lf 9150548923247225389096) (lf 33538124898341) (lf 33538124898341)) (node (lf 131956429430990) (lf 134153237331976) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315731) (lf 129749620555784) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 1080973874818842696) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 981901273039798316) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 1004423674189283364) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846119099) (lf 8707601874500905631764) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 4295393296) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 954863182198341686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 105015709204536) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326229) (lf 7453331372673524531236) (lf 3326229) (lf 3326229))) (node (node (lf 125355399856260) (lf 7896107269240841109532) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 117661569302606) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 134155384815704) (lf 1925227) (lf 1925227)) (node (lf 3539279) (lf 8117414167024857743410) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2885787659) (lf 878301994170105896) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 1135002771930857516) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 945860934504169484) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 7674584201973245181964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295474325) (lf 963886881576763476) (lf 14295474325) (lf 14295474325)) (node (lf 64325524299813) (lf 95661807009838) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 1004413778718703654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 7674692292762348781588) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615890572) (lf 123151745286160) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221912093) (lf 9298167921729048674362) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 1004423675799896124) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 936838889426518052) (lf 3326245) (lf 3326245))) (node (node (lf 127005875364007) (lf 9150566931048665137180) (lf 127005875364007) (lf 127005875364007)) (node (lf 13960290502) (lf 131956428636256) (lf 13960290502) (lf 13960290502)) (node (lf 1941613) (lf 76972793364488) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 8707709980683172020280) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 9518673074317735018500) (lf 3482023) (lf 9002956967253887303740) (lf 9518673074317735018500)) (node (lf 57728185999397) (lf 954855485616848936) (lf 57728185999397) (lf 57728185999397)) (node (lf 43435743043599) (lf 14966128703) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 91266444738568) (lf 16175194287) (lf 16175194287))) (node (node (lf 9463480452) (lf 138551552344108) (lf 9463480452) (lf 9463480452)) (node (lf 4362444841) (lf 1080966172666970156) (lf 4362444841) (lf 4362444841)) (node (lf 6241820693) (lf 1004413777510744084) (lf 6241820693) (lf 6241820693)) (node (lf 16577781943) (lf 8707691942095406694412) (lf 16577781943) (lf 16577781943))) (node (node (lf 12349341844) (lf 92362466721808) (lf 12349341844) (lf 12349341844)) (node (lf 9076653868811560468630) (lf 102258876825652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 105014769680426) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958079) (lf 8707610890496253411364) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 1117024657037197328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 1080983764853276736) (lf 1564855) (lf 1564855)) (node (lf 827429) (lf 111063492919370) (lf 827429) (lf 827429)) (node (lf 3391803) (lf 1062940778773151782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 936859780147445834) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 7896107275837910876200) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 122608834625544) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175186128) (lf 1062952873400696840) (lf 16175186128) (lf 16175186128))) (node (node (lf 5435957261) (lf 13087752250) (lf 5435957261) (lf 5435957261)) (node (lf 63225610002451) (lf 1117002666804314156) (lf 63225610002451) (lf 63225610002451)) (node (lf 48934106587159) (lf 1004403882979688484) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712122552) (lf 1098955282677825548) (lf 16712122552) (lf 16712122552))) (node (node (lf 33537050976269) (lf 116553870049296) (lf 33537050976269) (lf 33537050976269)) (node (lf 67623924949035) (lf 14630469684) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 990896933328093234) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 801730900605157412) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 963856087936040988) (lf 1400995) (lf 1400995)) (node (lf 12027736546106405347334) (lf 8043744296414825070664) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16577781927) (lf 122609640210514) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 936842187961401386) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 878294296783290396) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723179) (lf 9298239969427482083368) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 860277698176778252) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 129749620686856) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 14227767331) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 1135023662652096556) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769431) (lf 1062972118612672548) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732019293) (lf 7305676346494193844244) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638221) (lf 136347495333904) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026805) (lf 116560447045686) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709957996704) (lf 1062972119954849848) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490077) (lf 8117414159328276348964) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 116558702215196) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528713) (lf 117661971955796) (lf 4899528713) (lf 4899528713)) (node (lf 7449960523) (lf 129755190755432) (lf 7449960523) (lf 7449960523)) (node (lf 3424599) (lf 891810589734125618) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10403029131) (lf 963877533915988008) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 426028) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 8707601870102859120652) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3691175955) (lf 1135023667417153620) (lf 3691175955) (lf 3691175955)) (node (lf 93091568025198314593337380) (lf 7822257252446690033710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675210) (lf 122606687289382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 8707709960891962720276) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778267) (lf 13422362640) (lf 778267) (lf 778267)) (node (lf 68723570810925) (lf 1135017065582231616) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892547) (lf 1098983325056270396) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 8117513238520078680100) (lf 3309867) (lf 3309867))) (node (node (lf 8486322021408760414342) (lf 92363272060968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1704137) (lf 138554572243056) (lf 1704137) (lf 1704137)) (node (lf 13429734148749317144620) (lf 945837291111350280) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195235) (lf 891813888269008952) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1098981670956761148) (lf 1335429)) (node (lf 7046766601) (lf 8855256902879259574312) (lf 7046766601) (lf 7046766601)) (node (lf 114912858300559) (lf 105014366601224) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 93465468026888) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 116561319460916) (lf 1171471) (lf 1171471)) (node (lf 7583834157) (lf 116553870213164) (lf 7583834157) (lf 7583834157)) (node (lf 121510330785941) (lf 1004423673115541524) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621122665) (lf 846753701665669132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959644179) (lf 963862685005709328) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136309) (lf 109955995140148) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766869) (lf 1062972119015325738) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067569) (lf 7674611236765148987428) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 85765396987932) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 1135043453861691456) (lf 1630403) (lf 1630403)) (node (lf 134156258156708) (lf 1062960575552520266) (lf 134156258156708) (lf 134156258156708)) (node (lf 3277117) (lf 7305739408983605051434) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 990907372917162066) (lf 2483134469)) (node (lf 1053944579064422562) (lf 116559507521576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192721) (lf 122609640030216) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 108858631045128) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 1116999922454822970) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 14362001452) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 1004411579561197604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 6789140490831622602772) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 136347495268368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 981901273039798324) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1062954527366152242) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 7305739405685070168100) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044227608610) (lf 837755296893321244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 113812943986823) (lf 8265123239698251857992) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129454243881) (lf 1099000918718709842) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293511) (lf 1062942977796407338) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 900815587817930796) (lf 7315234853) (lf 7315234853)) (node (lf 63227757748243) (lf 860280996711710732) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727329169461) (lf 7305577262904345001996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 14631329882) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 1080983764853276716) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426865737) (lf 1004396186532397094) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329366077) (lf 7748434233061047418900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 1116992771199516688) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504365) (lf 954865381221597242) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 891817742196850748) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 7453376408669798318116) (lf 3440927) (lf 3440927))) (node (node (lf 88859811084653856798556166) (lf 131951865233436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 138552693194836) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 1099008064269221996) (lf 16846266603) (lf 16846266603)) (node (lf 3277145) (lf 1098976173398622258) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11476885643) (lf 107214866432044) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 131948911951916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610195) (lf 1062972117002059788) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 8707610877302113878028) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 1117010368419266646) (lf 1499287) (lf 1499287)) (node (lf 93696104730989123407855638) (lf 1116988373153087534) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 122606687420454) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548160517701820) (lf 7748542319452104507412) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1319063) (lf 14227767312) (lf 1319063) (lf 1319063)) (node (lf 139100906021021) (lf 15033172032) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 945864786217418822) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 90166933520420) (lf 3227955) (lf 3227955))) (node (node (lf 31338833174565) (lf 1080956277062205480) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486246156383641610) (lf 8043744303011894837332) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1135039063399416036) (lf 801730896981164040) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342691) (lf 1062950674377670712) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 9003074060844199149628) (lf 1335431)) (node (lf 12349415590) (lf 9297996775047603634216) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125297806) (lf 105014769303560) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186217) (lf 97863514603528) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222795) (lf 900827140072210486) (lf 11745222795) (lf 11745222795)) (node (lf 7583637521) (lf 131948912050220) (lf 7583637521) (lf 7583637521)) (node (lf 120960574963860) (lf 1099000914557960212) (lf 120960574963860) (lf 120960574963860)) (node (lf 66528305946681) (lf 891789699013197836) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 1134999473395925008) (lf 14698127515) (lf 14698127515)) (node (lf 66524279119913) (lf 136347495432244) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890928797) (lf 1004406082942500914) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034753) (lf 8707628904894762926116) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813469) (lf 1080949679992438812) (lf 15100813469) (lf 15100813469)) (node (lf 178126521434116) (lf 131954818023496) (lf 178126521434116) (lf 178126521434116)) (node (lf 7047274535) (lf 122609505861712) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 7674692304856976687146) (lf 3440961) (lf 3440961)))) (node (node (node (lf 303109) (lf 3506559) (lf 1098999263142838360) (lf 303109)) (node (lf 3020251173) (lf 7896161319033439420456) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353737) (lf 12818645000) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662547) (lf 1062963868517138440) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 13423370312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1089971177395601554) (lf 16643981356) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951430) (lf 1004418176631062564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 7748371182666264117268) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 11677319184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 1008923970718318644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 1004411580903374904) (lf 1827023) (lf 1827023)) (node (lf 3391763) (lf 828752498369429540) (lf 3391763) (lf 3391763))) (node (node (lf 125905424130181) (lf 954848888547180572) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 9150593976835685220424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807456308923179341512744) (lf 14966128728) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359055) (lf 7748461271151486107698) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605864921497911300) (lf 1008913529384468508) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 963865983540641836) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953392339) (lf 1004406080392364044) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 6125057699778824273932) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645553156100) (lf 16107724912) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339638464533) (lf 1117024657037197356) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 9002812830075578630164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 113254932676624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 123157785346106) (lf 68723570860061) (lf 68723570860061)) (node (lf 13060808272824844976162) (lf 1004418178241675324) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3195173) (lf 8707755005684329529380) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 8043735265026314502172) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286921) (lf 123159932829786) (lf 5973286921) (lf 5973286921)) (node (lf 16040943787) (lf 828739301008310280) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 7305757431078695960632) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 109964249595948) (lf 1155085) (lf 1155085)) (node (lf 3154485265) (lf 12214255660) (lf 3154485265) (lf 3154485265)) (node (lf 5704933397) (lf 1004392886789505044) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 765688908372852748) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 1135026965952036954) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669491) (lf 8043735274921919152174) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 1099000915765919782) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 9002956945263654748180) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 16643981328) (lf 1269911) (lf 1269911)) (node (lf 138551150198940) (lf 954876376337989696) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852597349) (lf 1004423676470984774) (lf 7852597349) (lf 7852597349)) (node (lf 3391797) (lf 1062939679261524004) (lf 3391797) (lf 3391797))) (node (node (lf 2751782921) (lf 6715398561528040243240) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576127045770) (lf 9150593983432754987092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554371817700) (lf 936838887815544840) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260777) (lf 7453376421863937851452) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 7748542341442337062972) (lf 286725)) (node (lf 2751766537) (lf 819747494782468136) (lf 2751766537) (lf 2751766537)) (node (lf 61028331806791) (lf 122608163479612) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194347) (lf 1098968476816801800) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997285959254020) (lf 131952334995500) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362461201) (lf 954865381221548076) (lf 4362461201) (lf 4362461201)) (node (lf 7852466261) (lf 1004406080929234964) (lf 7852466261) (lf 7852466261)) (node (lf 16577880279) (lf 7305739392490930634764) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165808402580) (lf 85766202163216) (lf 101165808402580) (lf 101165808402580)) (node (lf 7010591510958326464662) (lf 9150666020136072118318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 1004411579963850794) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 1062930883168501780) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 1080981565829988368) (lf 1564823) (lf 1564823)) (node (lf 516155) (lf 1117009263874179136) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 1098987173548294214) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 6936804525309719674918) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 1062958370959065158) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1080956277062369320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523123217) (lf 105015977410568) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107217) (lf 936852081955274760) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 927837190347636870) (lf 1008913531129298998) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 63225610018867) (lf 963880277192015916) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 860285396368900132) (lf 1761367) (lf 1761367)) (node (lf 16712122612) (lf 1062926485121859596) (lf 16712122612) (lf 16712122612))) (node (node (lf 14698373275) (lf 109955994976272) (lf 14698373275) (lf 14698373275)) (node (lf 136351858475176) (lf 1008916274136809524) (lf 136351858475176) (lf 136351858475176)) (node (lf 9298167940976811344028) (lf 1004418177570586674) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3285391) (lf 7748434241857140441124) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 85766202359836) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 8265096218100487585864) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 122609640079442) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 9002857878166480322602) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 109964249595920) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9150566937645734903848) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670280) (lf 134155384815624) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846315699) (lf 134148203937800) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 1117002671837872200) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 1008922871206674476) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603593) (lf 105014367158308) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298289549712696230074) (lf 9002749779680795328532) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230797) (lf 426000) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150619963546) (lf 1080963973643763766) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471083827036192) (lf 122607895248952) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375389) (lf 7674692301558441803812) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 8855337961075482624028) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 119860592590926) (lf 5436416071) (lf 5436416071)) (node (lf 8255283307) (lf 122610311299164) (lf 8255283307) (lf 8255283307)) (node (lf 3162451) (lf 8707709977384637136946) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033271307) (lf 107213658521640) (lf 5033271307) (lf 5033271307)) (node (lf 3154468903) (lf 102258474123308) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 1004418175020449804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 7748371178268217606156) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408773) (lf 981901280086278228) (lf 14295408773) (lf 14295408773)) (node (lf 64325524299797) (lf 954858784151732270) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 945860936248999974) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 7748479269057321205780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 131948912050192) (lf 270363) (lf 270363)) (node (lf 68723839311917) (lf 13422362688) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876131) (lf 105015977771068) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 8707800041680603316260) (lf 3162407) (lf 3162407))) (node (node (lf 6715398561535624495238) (lf 783718697226567720) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13960290502) (lf 136354475212896) (lf 13960290502) (lf 13960290502)) (node (lf 68727060930605) (lf 1062926485121237000) (lf 68727060930605) (lf 68727060930605)) (node (lf 3514795) (lf 9002857885863061717048) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 990895278289256508) (lf 1106053)) (node (lf 57727112224777) (lf 1008898681950601256) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 105012755791880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 1062940778772611080) (lf 16040943791) (lf 16040943791))) (node (node (lf 10470137994) (lf 13087653934) (lf 10470137994) (lf 10470137994)) (node (lf 3020234769) (lf 109955995140140) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045589) (lf 1004418175557320724) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 9002839847275296391180) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 92363272028176) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 900822184887795764) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 122606955724842) (lf 123709890978005) (lf 123709890978005)) (node (lf 1827007) (lf 9002758795676143108132) (lf 1827007) (lf 1827007))) (node (node (lf 2214830097) (lf 756690502258327580) (lf 2214830097) (lf 2214830097)) (node (lf 1564847) (lf 1080987063388209216) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 122609103208522) (lf 16443613413) (lf 16443613413)) (node (lf 3440955) (lf 9003074048749571244070) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 8707800062571324244042) (lf 2483101701)) (node (lf 102816082649227) (lf 8265042157312772997160) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192777) (lf 111063492804616) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175169744) (lf 1098981670956531720) (lf 16175169744) (lf 16175169744))) (node (node (lf 5435957257) (lf 954870335869190202) (lf 5435957257) (lf 5435957257)) (node (lf 63225878437907) (lf 1135017065582231596) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106488855) (lf 860290893927120932) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712106168) (lf 9003074034455920082956) (lf 16712106168) (lf 16712106168))) (node (node (lf 51129237020685) (lf 117653515894800) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 15033172020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 1004423675128807474) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 8707664933691781955620) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 981870486713958428) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858438) (lf 8265105225299742343240) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15503777959) (lf 1062964973599031378) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 8707800044979138199594) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 107212853116956) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 95661001654316) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834460741651) (lf 1004392886252634124) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867093) (lf 134148204068872) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 14228676692) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299827) (lf 1008923970718318636) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882121) (lf 1098983323445657636) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926889558125) (lf 7748398204264028389396) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506840682637) (lf 100059853537296) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026797) (lf 119858981978166) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 1098983324787834936) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 846766896878944292) (lf 3522845) (lf 3522845))) (node (node (lf 56628003266567) (lf 117658213859356) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729796874311) (lf 119860995244116) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255266891) (lf 129757338239080) (lf 8255266891) (lf 8255266891)) (node (lf 3490135) (lf 9002902918560800620594) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476770955) (lf 95668450738220) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 116553870114860) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 105012756545548) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 9002749775282748817420) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838921751) (lf 981902379597906006) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 900815587818078254) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191345281055680184474) (lf 990896932522786854) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054703836) (lf 9002857866071852417044) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 778263) (lf 954873077803057168) (lf 778263) (lf 778263)) (node (lf 68723570810909) (lf 14227767360) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 1099000917242314812) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 8707809048879858073636) (lf 3326251) (lf 3326251))) (node (node (lf 8486322024707295297670) (lf 900812289283031080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 1098959680723648520) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3228003) (lf 7748542339243313807416) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 9003002003250161090620) (lf 1597573)) (node (lf 101716168335525) (lf 9150404808059149271080) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967751) (lf 122606552645640) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 1062942977795899400) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 117660831105076) (lf 3154255887) (lf 3154255887)) (node (lf 7583670289) (lf 117653516058668) (lf 7583670289) (lf 7583670289)) (node (lf 134704470319253) (lf 105013293416468) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926621122649) (lf 846753702739410956) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6107389979) (lf 1008898681950502928) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023607) (lf 524340) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 1099000916034355242) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067553) (lf 7748398213060121411620) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 837755296490553372) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 113263120072776) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1062972121162809418) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7748461266753439596586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 3408255) (lf 1098993765584666706) (lf 106501)) (node (lf 1053937981793255562) (lf 119858042454056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709085573321) (lf 12818513928) (lf 123709085573321) (lf 123709085573321)) (node (lf 7718199347) (lf 1062958370958917640) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 1135014320964337722) (lf 5570224147) (lf 5570224147)) (node (lf 133603213631667) (lf 14630469676) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 909832139095752740) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615675) (lf 6936714443421567451156) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127537679366701088780) (lf 138546786959376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001394393267) (lf 1008922871206674484) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 1062972119552196658) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 7674674287159932289060) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 8043618171436002656284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 8855419050058031251528) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 120959097602136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 9003074050948594499626) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 954870333855924252) (lf 13356032135) (lf 13356032135)) (node (lf 4094009357) (lf 11677319212) (lf 4094009357) (lf 4094009357)) (node (lf 12470512453668972429395) (lf 1004396184787566604) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 112434676557187077582389332) (lf 7748299120674179547148) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 15033720928) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33538930286629) (lf 1135026961187029036) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769417) (lf 860285396503117862) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329235005) (lf 801722103438393364) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730837) (lf 954865381221548048) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504349) (lf 981886979388473402) (lf 33539064504349) (lf 33539064504349)) (node (lf 843811) (lf 1004411581171810364) (lf 843811) (lf 843811)) (node (lf 3490079) (lf 7748524313849688014884) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120682653817520134) (lf 136349911810076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 119861129461846) (lf 7047094345) (lf 7047094345)) (node (lf 15906726091) (lf 1099008066416705644) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 9003001997752602951730) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624369291) (lf 10939269164) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664227982) (lf 136347495333932) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 1098983321835044876) (lf 6241820755) (lf 6241820755)) (node (lf 8121147507) (lf 6789167508031340363788) (lf 8121147507) (lf 8121147507))) (node (node (lf 1761431) (lf 1135024766928781398) (lf 1761431) (lf 1761431)) (node (lf 93696104730989123407757334) (lf 1135002771931004974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1062954526560845862) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 9002947938064399990804) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 14362001424) (lf 1319055) (lf 1319055)) (node (lf 12685099164) (lf 16107044928) (lf 12685099164) (lf 12685099164)) (node (lf 8929278100447367282850) (lf 1004418178912763974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 1062939679261392932) (lf 3277107) (lf 3277107))) (node (node (lf 22542605918217) (lf 1116985074618040360) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246157188947978) (lf 9150548947436481200212) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1135039063399416036) (lf 828752495148040200) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178857) (lf 1062950674377801784) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 9002920943954426413126) (lf 1597575)) (node (lf 12349415588) (lf 900812289283194920) (lf 12349415588) (lf 12349415588)) (node (lf 8781650092016033906830) (lf 122606955347976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 1098976173398310920) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 13087719478) (lf 13892706443) (lf 13892706443)) (node (lf 7583834129) (lf 136347495432236) (lf 7583834129) (lf 7583834129)) (node (lf 1098999269653364884) (lf 860278799299035172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66527500640313) (lf 9002902897670079692812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 95660598984720) (lf 12550627475) (lf 12550627475)) (node (lf 12416639145) (lf 138546787123252) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218653) (lf 891817741525762098) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 9002776810074652622884) (lf 8657838145) (lf 8657838145))) (node (node (lf 1843361) (lf 1134992876326191132) (lf 1843361) (lf 1843361)) (node (lf 178127595175940) (lf 136352864600136) (lf 178127595175940) (lf 178127595175940)) (node (lf 7449927719) (lf 122609505992784) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 7748479281151949111338) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 129749620686936) (lf 10000375941)) (node (lf 4094009387) (lf 8265096200508301541416) (lf 4094009387) (lf 4094009387)) (node (lf 1080987069898670280) (lf 14966128648) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662515) (lf 1098993765584617480) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 954873085252239432) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 16912449580) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 999917328870719638) (lf 105014367027236) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 738671708655091732) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 1080959575597105168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 1135039055815114804) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843297) (lf 1004413779926663224) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 8707691955289546227748) (lf 3227925) (lf 3227925))) (node (node (lf 92370051022980) (lf 1080949679992602652) (lf 92370051022980) (lf 92370051022980)) (node (lf 8486430125394151096454) (lf 9150666034429723279432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 129755190755416) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440975) (lf 9002839868166017318962) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740205152082650513412) (lf 1080971123422527516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 1008901980485435436) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605092925651) (lf 891817738975625228) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 6272631652368769122316) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537312403) (lf 16644595832) (lf 10537312403) (lf 10537312403)) (node (lf 64325255864357) (lf 1135039055815114796) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 860290894061338662) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 6936804515414115024916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939732) (lf 116553870213136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977645) (lf 8043735281518988918842) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892581) (lf 105015977639996) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 9002902910864219226148) (lf 3227941) (lf 3227941))) (node (node (lf 100616656707719) (lf 9150539909450900865052) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028745) (lf 131956025983066) (lf 7047028745) (lf 7047028745)) (node (lf 16846250187) (lf 846753699786227720) (lf 16846250187) (lf 16846250187)) (node (lf 3375457) (lf 7674692312553558081592) (lf 3375457) (lf 3375457)))) (node (node (node (lf 15944059559947) (lf 1597484) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583686701) (lf 1080963973643681836) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158293) (lf 860278798225293332) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 765688909446594572) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376981) (lf 1117015865977405536) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 8855392014166615818286) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 860285396771553322) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 990873288056700948) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 1080977167783411728) (lf 1269903) (lf 1269903)) (node (lf 138551150198940) (lf 1080977167783411776) (lf 138551150198940) (lf 138551150198940)) (node (lf 860261) (lf 108864469794886) (lf 860261) (lf 860261)) (node (lf 3424565) (lf 1098968476817358884) (lf 3424565) (lf 3424565))) (node (node (lf 7046766631) (lf 783718698434543656) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173196812426) (lf 9298276022413756923988) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573168868) (lf 90165859352584) (lf 138554573168868) (lf 138554573168868)) (node (lf 3309929) (lf 7748524327043827548220) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 936852083566051388) (lf 155655)) (node (lf 7046766629) (lf 92363272126504) (lf 7046766629) (lf 7046766629)) (node (lf 44535523106831) (lf 14965997631) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 801731996492808200) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771370446980) (lf 131954482479148) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834159) (lf 981886979388424236) (lf 7583834159) (lf 7583834159)) (node (lf 5973385237) (lf 891817739512496148) (lf 5973385237) (lf 5973385237)) (node (lf 16577880247) (lf 7748461250260765179916) (lf 16577880247) (lf 16577880247))) (node (node (lf 12349259924) (lf 92361929850896) (lf 12349259924) (lf 12349259924)) (node (lf 9076653869361651925142) (lf 9298239972726016966702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 1004413778987139114) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 1098959680724336660) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1080983764853276688) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 1135023662652096576) (lf 516151) (lf 516151)) (node (lf 958565) (lf 1099000917913403462) (lf 958565) (lf 958565)) (node (lf 3522871) (lf 8707691956389057855526) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1098987168514900038) (lf 1089541)) (node (lf 90068884532267570048622626) (lf 1116985074618204200) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62128917192783) (lf 122608163454984) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990160) (lf 103359999082504) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1140957193) (lf 1116999922186387510) (lf 1140957193) (lf 1140957193)) (node (lf 32439150206995) (lf 1008916274136809516) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 1004400584444756004) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708437688) (lf 9003001976861882023948) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 360464) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1135017065582231604) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 105015306551346) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 801730899531415588) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 10469408796) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 9150539933640156676168) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 1004423677276291154) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 891806191687614506) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 1597456) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 9150593959243499175976) (lf 59926403964965) (lf 59926403964965)) (node (lf 131956429430984) (lf 860268902083624972) (lf 131956429430984) (lf 131956429430984)) (node (lf 16309182643) (lf 120953259130888) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 1135017070347386952) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 1080980466318344236) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882133) (lf 122606553202724) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 8707610881700160389140) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 116553870114832) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 1116992771199598646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 1004423675531460664) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391773) (lf 7748479277853414228004) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 9150485866255372320796) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 123159127523406) (lf 5973286983) (lf 5973286983)) (node (lf 7315742795) (lf 1062972122370768988) (lf 7315742795) (lf 7315742795)) (node (lf 3227987) (lf 9002857882564526833714) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5033517067) (lf 900827139132686376) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 4295393324) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 105012756414476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 738667310608580620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954848892909928580) (lf 1008922877850550356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 64324987297813) (lf 1080959575597154350) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 1004418176765280294) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 846758099712180244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270359) (lf 136347495432208) (lf 270359) (lf 270359)) (node (lf 68723839311901) (lf 954873077803057216) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 122608163815484) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 9002947946860493013028) (lf 3162411) (lf 3162411))) (node (node (lf 8486322024707362447522) (lf 92362466754600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13960290502) (lf 138553498501216) (lf 13960290502) (lf 13960290502)) (node (lf 13429788193594314408036) (lf 738671705165299720) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539297) (lf 7453376419664914595896) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 103361073053756) (lf 1138821)) (node (lf 3825541129) (lf 1134999473396023336) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929432590) (lf 122604941836296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 846770192460890120) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771370446980) (lf 109964249595956) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583670313) (lf 524332) (lf 7583670313) (lf 7583670313)) (node (lf 7852433429) (lf 105013293285396) (lf 7852433429) (lf 7852433429)) (node (lf 9150697582724241866934) (lf 7305757406889440149516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 900812289282998288) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558581) (lf 954865381221548084) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 1004423674591936554) (lf 139103322218715) (lf 139103322218715)) (node (lf 1126035162746568894) (lf 6936741473815424745508) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 4362346525) (lf 92369446043676) (lf 4362346525) (lf 4362346525)) (node (lf 4362575929) (lf 1117024657037197376) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 1004423676739420234) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 6936777505910978658346) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73733) (lf 3539325) (lf 9002956974950468698186) (lf 73733)) (node (lf 129205167055019) (lf 8855337967672552390696) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750363153) (lf 122609103093768) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 936857579513495560) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 963877535123947578) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 13825065004) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 1004406082002976804) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 6272631656766815633428) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 123151745122320) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 16912449588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 105015306682418) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 9002812838871671652388) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1134992876326256668) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 8855401035659521736776) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720617126) (lf 1062972121699680338) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162439) (lf 9002956957358282653738) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 878301993364799516) (lf 13355835527) (lf 13355835527)) (node (lf 4094009381) (lf 819750793317302316) (lf 4094009381) (lf 4094009381)) (node (lf 63228026216531) (lf 860278797688422412) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867061) (lf 6051198665889813790732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 14362001443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 1080981565829988396) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 1099000915631702052) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926889492573) (lf 6936777493816350752788) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719763613) (lf 954863182198259728) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 123157516910646) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 1099000916973879352) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 8707709969688055742500) (lf 3359007) (lf 3359007))) (node (node (lf 56628540137479) (lf 119857237147676) (lf 56628540137479) (lf 56628540137479)) (node (lf 57730333745223) (lf 123159530176596) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 134153237332072) (lf 7181262891) (lf 7181262891)) (node (lf 3539287) (lf 9002956961756329164850) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13624254603) (lf 107214061027372) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 119852807651372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076883) (lf 122604942589964) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135041812513980628) (lf 6272640659568023879692) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237139) (lf 1008923977362178134) (lf 1237139) (lf 1237139)) (node (lf 1499191) (lf 11677466670) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1004423674323501094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703804) (lf 7453376399873705295892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86441664369572614215221262) (lf 1080973869248479248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 14362001472) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 1004413780866187334) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 9002956954059747770404) (lf 3244337) (lf 3244337))) (node (node (lf 1384489) (lf 11274649640) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 8265123242996786741326) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 747687700647411720) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260771) (lf 9002947957855609290808) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1062952873401057340) (lf 1138823)) (node (lf 101166412513444) (lf 7822257249148155150376) (lf 101166412513444) (lf 101166412513444)) (node (lf 114912858267791) (lf 105014500835336) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 891810587452260360) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 123158389325876) (lf 5301739535) (lf 5301739535)) (node (lf 4362412049) (lf 119852807749676) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206549) (lf 122605479460884) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306077785) (lf 8707709956493916209164) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 1080956277062172688) (lf 10537361547) (lf 10537361547)) (node (lf 35737953542185) (lf 116553870213172) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766813) (lf 860288695843356722) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 765702102512386084) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092321) (lf 85766202294300) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 119860189937736) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1099000918181838922) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 8707691958588081111082) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 9003002015344788996178) (lf 2483200005)) (node (lf 1053944578863022218) (lf 123156577386536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132505178595529) (lf 14965997576) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577896691) (lf 1098987168514752520) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 109964249595968) (lf 5570256915) (lf 5570256915)) (node (lf 837769598262853778) (lf 15033172012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 1004413778584485924) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 7305649324896429572116) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 95661806960656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 1135023662652096564) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 1098983324385181746) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 7748461263454904713252) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 9297996768450533867548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 9150566955237920948296) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129453998121) (lf 122610311200856) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162443) (lf 6936804531906789441586) (lf 3162443) (lf 3162443)))) (node (node (node (lf 891803995751956615) (lf 963877533110681628) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7315365933) (lf 927837185984806956) (lf 7315365933) (lf 7315365933)) (node (lf 12470512451469814947858) (lf 1004400582834143244) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 112434528969722038816768052) (lf 666609716570521612) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645083369476) (lf 15033983072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286613) (lf 1080987063388209196) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438565960) (lf 1004400584578973734) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68726792364093) (lf 8117369114535909539860) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730829) (lf 109955995140112) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 1008908577555349562) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 1004413780195098684) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 891802892078989348) (lf 3522847) (lf 3522847))) (node (node (lf 100617059377319) (lf 138548935098396) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416009) (lf 123159664394326) (lf 5436416009) (lf 5436416009)) (node (lf 15906726059) (lf 738667307118723080) (lf 15906726059) (lf 15906726059)) (node (lf 3490139) (lf 1062947375842918450) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624500363) (lf 13086752812) (lf 13624500363) (lf 13624500363)) (node (lf 3154485289) (lf 138546787024940) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045651) (lf 1099000914021089292) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 6936741460621285212172) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 8855337970971087274030) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 1062972118746890278) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 945837291514511380) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 15033171984) (lf 1564833) (lf 1564833)) (node (lf 16912982202) (lf 16643981376) (lf 16912982202) (lf 16912982202)) (node (lf 1876069) (lf 108864469663814) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 1098968476817227812) (lf 3309875) (lf 3309875))) (node (node (lf 57727112241189) (lf 1134999473395957800) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 8265123246295321624660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957302051044) (lf 846766893925957640) (lf 131957302051044) (lf 131957302051044)) (node (lf 3211625) (lf 1098979471933636664) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 936857581124190278) (lf 1204363)) (node (lf 1400875) (lf 11274813480) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 105015306240008) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 101162049536008) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222791) (lf 954870335600754742) (lf 11745222791) (lf 11745222791)) (node (lf 11216124835161132335144) (lf 138546787123244) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 134154714497172) (lf 1004393987374891044) (lf 134154714497172) (lf 134154714497172)) (node (lf 113643749955258445950943288) (lf 9002956940865608237068) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111123) (lf 3490021392) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297257) (lf 13422362676) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053717661) (lf 1004411580500721714) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 6789203550022498926628) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 783712100559470620) (lf 303139) (lf 303139)) (node (lf 1459221260487163908) (lf 7896134315027861192776) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7986798663) (lf 1062972121565462608) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 846770194340085802) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 107212852920336) (lf 1099008059235991656) (lf 11074117765)) (node (lf 3020251149) (lf 9150539916047970631720) (lf 3020251149) (lf 3020251149)) (node (lf 123159329751240) (lf 129755190755336) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880275) (lf 120952453791752) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 963880284506996808) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 1080977167783411756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 122606553071652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 8117306064141126238228) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 1116988373152940048) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 102266795671606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537232) (lf 1004417078461595704) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3277077) (lf 9002839860469435924516) (lf 3277077) (lf 3277077))) (node (node (lf 125355601207458) (lf 1134992876326354972) (lf 125355601207458) (lf 125355601207458)) (node (lf 8486466154191170060422) (lf 9298276015816687157320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487591464) (lf 129757338239064) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457359) (lf 7674692309255023198258) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205152083120300036) (lf 1116999920441557020) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926403915789) (lf 1080959575597105196) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211795902611) (lf 1004411577950584844) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 6936714439023520940044) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 16912449571) (lf 14295408787) (lf 14295408787)) (node (lf 64325255864341) (lf 1135043453861691436) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626206978123) (lf 1004406082137194534) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245805) (lf 9002839851673342902292) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939724) (lf 117653516058640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977629) (lf 9150566947541339553850) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 122608163684412) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 7748542328248197529636) (lf 3260709) (lf 3260709))) (node (node (lf 127005875314855) (lf 9298113862040845713436) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333810761) (lf 136354072559706) (lf 57730333810761) (lf 57730333810761)) (node (lf 16846250155) (lf 891789696731021320) (lf 16846250155) (lf 16846250155)) (node (lf 3408225) (lf 7748479288848530505784) (lf 3408225) (lf 3408225)))) (node (node (node (lf 15944059559941) (lf 117660831105068) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362461225) (lf 1116992771199516716) (lf 4362461225) (lf 4362461225)) (node (lf 6241853525) (lf 1004393986301149204) (lf 6241853525) (lf 6241853525)) (node (lf 16712130791) (lf 8707628891700623392780) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 1135030264486920288) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 8855401021365870575662) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 1004400584847409194) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 1098959680724205588) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 1080980466318344208) (lf 1564827) (lf 1564827)) (node (lf 16912982172) (lf 963886874261880896) (lf 16912982172) (lf 16912982172)) (node (lf 7047258149) (lf 122608834904134) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 9003074047650059616292) (lf 3359031) (lf 3359031))) (node (node (lf 57728185999399) (lf 7379481348182792060968) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 9298239996915272777818) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 990882084149297160) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 891816086218522684) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p26089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xff2234c39708d112ee29c84ba897b14e425e45478a6a151a279c53709e513be29b84ee89db14dc27644f18a6e13c22a4c5350a9144f61c9913ca2730c8489c51598b1e430a88bc397222d441e0d59106a2af1644085507b8a7241ea0b1c1ad02c54556305862a8ea31d440b747418fb61d0406b515381ea040a3e6c7e50f991e0e40d8782a2a3182c314514f8332040a0e0c1e503ce00342ae81c0a29b195c8a5c39f0f5620428a4c0b121b5451e8728810a28b013489d81e8a28717bc2f88574a28301541f4513f8e1e09b40c5513d80aa16b41e0513b813e026c012513987161a0c07983068a8314b438e8540a26f14642a35135851a0a3c4b24ef7890a11e42478ef6a267063c1a7810f026d44c60c887e7026e1d363d0874ca25f1afc1a045458a5a1512896c4d1098e2902895c6070c0a15d2182c38b01e60c125c5c7e11033206c40c4b8997062e242258b8aa2533c0c23d9036a1b700e406b90db073d449e1cb849ea24b42dc2d38574a2470e542f08574a23f14d488f434387120d0a0b8c171224305ec080511f833a151a3b6c7950ed944760bc81870201446e0cc817b02b944660618468a22f14dc29c84628b4f16ac2d3870e855f06941574467872e030c2334f6b8d7e0d0a75fcf6b1d7611d475f4f6b891611ec7b55115872e119a889c599009244462de805d221f1ff4397c7db0e5d44360798308868b0e241a2510b87121afc1a251098232057a883c5e100ee08da882c7110c9e1b6a13ac38d04e9070e0d385910385440e8818e7704823a5a881c257047a39fa543c255150d44062be85bc844b068c0318224a1ff09c4308c6110c1a15d226cc4a709b143f60d180630455152e21d854aa1f70fac1f48415078143e64b589c101022a82874c24d21d1408e1ee83cb204543de1ee857d073d43d637d86aa97d72f745f584f917c543ce07a84bea1e300d487550ef82e205ec08150ed8346019c11550e1834e4382875c583074143a62c185c90346018c01a822b0ece0e823d5c7db0f55439e2c88668a0fb02cc01b82e708fa41c483e50e58fb61d02871c03f0379438601f81c2a1bf16343738668a1bb04b483f90b121b71eb43a1c7950e8528562d68a1481a7034c09b50d989a2150286bc717072143562c1839ca1a7160436985eca1a3024438750cf872614ec29c83c0a19b019c114477190421dc2085c1a700820702083c10702e6042a865c0cd08d50bce1c382f28e5b1cb43d250c9805e0e72863c393009e028c1e050c585ee2852861c03f16ad1d1e03783f8886710cc2138970826b14b42a181350fbe20a43a340918d761ae42ba408d811a003c04841e9835207a2860c06f07f528560d48a14883714ec051841aa17f01bc1fe50bd8f3a1f8e3f287e2a17700f405e8024a1731adc08a832ea16f181438750b58a6a146c2a350b38382010425141638c8e033415d416182c205c40b150978ab6425c2f650b185a6123c05880d8a15f15fc0db50ad8b46012c1d648238eb61cb6411872ca15700f404450a9802e0222853c03d02a20242393c7610e4e1eac1ce50a588921262851c6bf0e1d4286401875ca13f0834825509d8da217b284dc6eb0bf14266103823b2095425e40088210fd142560cf803304be06e2849c19f05c6090c0dc473f83320412392c7a90e4a1cfc06a5091810e04fc0a3818aa11f0cdc0c5508d873a422e2f690838f4e200e40988028ecf420c3b35089840e412a843c04907554216392880f0cb13fc62e383f48b6f412c2db85ea9fd33fa41e48ff08f6f1edc841c8210f45420605980d6836b00d40d182450b1606d283fc5870072123c1d0507d8b120b9c0dc507b8d1a03ec25f5079832205bc2a0874f10661f7283bc29b0bd541d63af907390121cfa838c75f0e4a1cfc06b506f8c1609d2836c6bd09dd41ae0368086a0d314d42a55063872a418a833c0ff01fa062a832c5c70bd9418e2f0807707f502fe7f182151f1102f605f80bd0315417e0d3821503791d9682f87648837184c20d4273871a09ca830c53b0c26107282ac1ad20a91ece3ed87b2968f2d1c3b347af90421eda390c7210f5d2d5e0d381c0800b001400182cd16ad417e41087f4a0bb20843b3505b800a00042e48228a0b303d40c547c98e4a1f223fbc59907551c8e39187f6a0af16f42a9865496af0ca431982b08eeb1c943ba47b18e461ec25a3c821100109be1c6826e8ee720843b247698ee6204c3b445fd834e070a2fcc5fd0abe17e254bc6bd023613ba50ac05503d519c606082ba8cd719c42b0866a86230c4418c830f062e2852188ca97168e0c445134a9786260c6c5084a8984a6094411d8e7e950f096411f8fa2950b2a5c1ae834b150e2a2427b8a84952f415c5ab8353152e13dc54c4b5796ae13dc5aa505795260d4c5a95055818218f415d5053833241460798108a09f05d40be815e9c630f241ee83d91c61412e0cf81b49f7b06a42b482b503d93c7e78f904b1f793a067408e5f05a23a62825d04b1ea20b0c7e34f1f9e3e0b6416082d51e5d41361cb900b119a234c22588d0a0970b1c16e8f209f7b412c78fcfbd059a0b8c78f4fbd9e7e0b247de504b9e623edc1688fe497372e6c8258b99086625aa825c42d08462f1a5cdcbe312f210bc5cd5049809a01440c55047863a03cc0835045807a039a821c47108fe3be2820c1970721) (q (ReplayFast.packedGroup 6 0x1e5a906c03b0732461c8254645835606a413846418c8a1902905c67905460c4c178520988860faa903c7030c5148161ec9100841300b4104858905ba480e02e8823036d4806023802f00ba1cb41cd51ff824a1b0c27751fd8cc61aa28fdc10f0d6a0cba8fcc68b061547de0ca842f0a8947d633d80ed05e91fce3c587f29c3f162c1cf4df59bea084c1028f3a9beb387c1038df4a3e71e1c3f350bb80da06ac85d51f184b2094c73451ef9ef6094475451eda3da3fd434d903ea3db1a5c34e8ff89caf04bc0988e56a3d719dc35040c78196031c0c551e98bca2aea8f3c00d215147961c481190315478e08c8344a37f03b48df5177869a08848bb51e1a3963c7a8efc06d2217175c11a4be986e6442a5cecbe9085a2e728eec1191ed5476e1878952a3b318f433640d3822213fc06941e1813e078413a51d781be039401244bf88b612fa8eac58d0cd1474e02381d4a387184c8e145df8bbe08da8e8c0e302b9473e4b38b8f052a2a723c7c78f026d42e615190b8a39b0a8c1974e2d9d32029c71651cb81820ada8e4c7892171471e07d84c0a1ef1c5487b51c5a27609d2276c397072a13b28e1c0a304e9470631e90dea37f19ec1795189a3121ef25afc6b50d662d7a3c7c74b0f1d41ae01e906aa37b1c8c3f451bb83ae09d40c18308a24b028c89251b9810646de39c87aca36b1c8c3d2519d871246723cad013091e3b9a255c79502221acc0b784ab09c546ce2af856f0cd946c62c785fca35f1d2c3ce51ada30e0e7a8d5c19902b146a60f082b3856600928d3c0f50981442e08c910aa34b038c08251a387460fa28d0c0850bda1ce440346858d0a1c3a8cfc6030819467636083430c831904387519b808217f28ccc5bd232f1c8c3ad51958f3a1f8c2a25193a0da058c7b551918bae08ca82cc53920b1463e36e8799901e1e628c6c0e101ba00928c5c7c10fe146263e584b29637038c0834a7584de09d430682369297252c53a82911635461e3b187aca30b143c2a351838d8613ca8c0c175030604028bfc3a522fb19ec07684b2a2f703cc18351798e9a20ba8bbc1150d6e0cc28bace7b04be3ec28b9c1750306040a87bd0f70a8545c60cd851d0a9145be2c781bea2db046c278516b8b5a0efa8b4c6e70945459e12f9095214342842f651658332038c0ad5163824a1b0c27851618a3a44da8afc0d10205457685e8542a2b703cc082514580de023a89fc71f0f4544de0cd8546a26b182c13951258c2609ca889c7bb081d44363e487a8a1ff038c08150f78dba203c3ef50dd8f561d4a86cc7290fb9435e2c3914ca19b182431550b7a0d6021c04d826ea167182c13850b1801a006407350af8db6160436e509d8352449284cc38d227d424601e9090a0f314b483c50578af6415a849c38b221941f61c690fea0830f4c8894135832204d241ec1a7216520ee0d4914490731c6486c48378b02427241ac535226d20ce1459134905300bc87b46bb8d7642da413c38321ad20860cf907c903700e486e48138b9e4332405c58921251f960cf90ae8fb700e485847d78afe4262113c1a3044d08ae0d1822a8453068c11445438a5a150a17ac38705e907560d081d483a306840e841d38342074a178c38705e10cb61c2832c836f067c0db41b3833e06ca0dcc19f03710ac60d282b08f430e0c820439187060e42206c53308191d3e3d0874e8f3f1e843cf47918f421e423c3c7a10f0d05be3f2816e8e971f943a547c18fca1f023cac7e50fad002e3ca800a8ec71e543b147398f2a1ce2398c7950e611cde3ed87368f7f202c3df477d90361df23e5c81b0f9502ee41480ba901f20a441347d590521f523c5c8290f151dee414877a8fdb20cc3f6472990661ca23ddc8330f751e2641987888eff20cc3bf48099012203a3ecc8090fb11f4e40487d28f2720243c947b990261ee23b7c8130edd1cd640987348eaf20843ab471f90421c7a3e2c8210f891be641c86f8906320f437c47f3906a1be23f8c83b0df11fbe41b86f88fdb20c437c455b8fde156a3f5c7ed0ab51fa63f5855a8eaf1fa42ad47558fe6156a3a9c7f10ab505be3aa816e8e9f1d5c0b7473b8ea605ba394c74f02dd02ee39d80ba80171ca4005471f8e3e002a197c385065d0cc61c2833089c714bc27144b18a6212c225ac531096912ce29884b2881f14cc207453f8a5a14fa821c487208515060cb8540a25f0e24897506d8a6e41b22a5c5350a9543ce29c90f2a24706ac8914f6b87123daa88cc397223143162d690c4a1c7069c87150ed8b9e43b23a3c3950e8d432e32390caa17f0e5485f50958b0a425285ac19b216942e61c290b8a1830e54860506f871a41ba54bc517152d417e020905e84e30e3413841bd834e06f20dfc1a7037d107629d841c846306ac1184235835608d2119c1ab046513ae29b84ea87ff0e541ff43f9872a0fe21fbc39507ed19c60d68670883314ec20c430987160c22185c38b0615118e1cb8462868f0e241a3434187120d0219fc389067d07ae0d481ea83cf06a40f341ed835207b211bc1ab046d0ade0d682b6857706b415d446b872e11aa232c39708c907960d481e4877f0e4c1df44c18a72130225fc539097d0c1e1c58306857f06b415f42b9835a0ae215ec1ad057908e60d5823887830e4c1e043bd87260ef21dcc39307710eee1c983ba87f70e541fd43fd872a) (ReplayFast.packedGroup 6 0x17241558753196a1ecc20083fa9ae718cc1c4838b071a48cc0f7820d03ca079c3d880170ace172411c8c1a8fcb0ab491887e51afa3314697803b236248ec6d481ef08f206dc3b087ab0b6e0e7a3f2d2310fca32c468e8d81007646c491d8d7303de11e40db87610f5643aa3f2c3c90fca46c491d81ef1b2633246d6803b08f249968d681b69b2748ec0f791b1079216641c4838b071a48cc65c863108f2364c0f685670ad20afc00f80c1047231e465080390346172486e839e9b270f241c4838b071a011400b8019057e304c2b7882904721e8c65081a31b2548ee1c4838b071a07940f38019247548ce01d83c90e4f1c9c0db42ad855a49949349232a46b012402e47e5a4620e2c1c68d1d194a34cc01d925503ca07bc92787e4a46748c41c4838b071a499c9358ca51a6600ec91a856724aa07940f7924f2096091c919524f83de16649275255a46a159c01d8389071a005c11c8c1f19fa083492a8247209548d601d838907160e340f381ed03de005c60f92552096091c91a526b87120e2c1c682b9056e15a400c81eca4cf0e241c59266a4d348c41c4838b0792499e68e8cd11b0949961c4838b1b9e334469742ad855a372e6e58c3aa4c701b411c4dcba46235f41e58cc50076372c1028253209649863b087ab21914976006808a880310041d54c5d80c6020a2dbc3c71b710ab61568c5d187e0a94616803b246249740f785b718521c841e4925f8f460e7292ed253007648c46148c1b0792091c643c72720951ec6152803b24ba06943f487550f621d8c2db81ef0fef094c82545b7a4620e2c1c681e503ce011400b8567185230b41fd83c908021fda152c03b24ba06942e38253190e0a943a987550fd61eac3b188030b6e0e7292ed2310b3230a2643c5c7007606e43ae8b3f90063372152c38907160aa41528b3e98bb304c156d23107120e2c1c68c5d03de08340f281e71962332402280170ace165401783dd047232841558cb507f610043fb87210f464322155c5c9034a0e241c58067073a1e8c3ab871f055a0aac59f4c5da4620e249258cb11b0200ec1ee839d0f5a1d8c3f2904b059e0b2412f8c871aa6335462e525b808a0172925c02f249548fe024923ea4ab00bc92a5259805a0f4c92bc049248d49561e980491045494e1c4838d24a3178403b8238a49f1d6c391924d8c3e16ea925c3dd2493012486492478f5a4916398805ca48700b416887e49b27166439087570fee173c2e4840107f6364a920d1bd0b7948fe397805ca47b17243ab410b842a042a91dc569057d48e61c4838b19a146662bf91990fc9208e411805ca46f208c82550418af61a5c8205235846233f2919c23319f9313e05882cf189d48c61c5838d1a9b16b402a81ec9a87350c6a68dc10d3236e26a6c69d0d36373a6a1cd431a921a5c6a6522f8ace48b600b81eca457054437850bf8baa42fa914c7590ec21d743d7873710060fcc041842b0bd548962089062a44746b40dc51b187120e2c0668647057d1da6000800304561da41584cd987120e3466c4cf987120e348c84cf5862a035c8a3865699bb187c2f54cd582a20dd23a0c7412429334631e82b8993b163c87047418e8232740208cd1236233d2668ccd1244633e41c583892396335438085e3244a337437782cd0da62c744d78b11869e2c42912ccd107120dd2668d22307160e248e58cd50e8232740208701071a17f42af858f046633d4668922502aa1bb41bb52258bc633e4380838919ba1bbc16686d306522c42911c741193a486602081c299d3018c0424c7d86461aaa60bc6c70cdd27e619485c921f91dde39a875c8e831ddc3a081ef182e00b467487610b16412a3bbc9f919aa488c1688cf9059233741678c7d07120dd41bb81510dce1dda674cc17005a33a43d5858b2431488e3a08c17005a07bc2c581b70ec21eac674921987b60e7290bc153208941d64d289a306a226ba676c69712953396375837899b301b41184c4f81ae41d43f24a1987a6166402483ac942f0f242cc9100942318d405c845693f7038c1bc49f98e8207bc1c4838b05720adc0b191cb0c7a02bc6728c7d19f211f417380370b1241c40db47418e82327491289f907160e3450c8c17005a485c50889fb244609e4825477799ea097c6274741a432484c66a89f919f2336463e8a170072123c6768633055e1d043bb521387120e2c15c82b70ac200445ab4ceda4260b4c66a4cd999f20e241c591cb19da33541638cd9244f286c1925225a44a161c67c5225a432162c64e521d81a24852678c6e706ed285e1c4838b015e02c415b8cd493f3305c678921d193a00b46748a17071a0f8410687e5140e27e4911c7610e5e0a1402f5221830a05dc084521f8c76446290ed219142e33b290ac18502ee040a676ccf9071633c450d894b064a1a6466c4a1b8e0e1a9250bd215142d28666748c1707c233c250bd21319aa0e241c5921d193a0b0c16782d10592336463e8cf919ba0c9460b92171432285c071866306f128666748a190dd211fc6764a198712286c1bc8155226e33b42818a18a43b484c66a838b0e0e486467c82c719b2486e3528324a43306140bb91570205484e1c4838b2425485e1068cf0a42b0e241c582a319aa484e15c82b72396158431e801118fa2d5c67c82e7193948461b08826a41f0d44076867b05460c3c17988270efe))) (q (ReplayFast.packedGroup 6 0xe2c54b82cd199a32f423e837b06ae0ca4151834b19422d0c5a48c2d092e1bca1bdccad059a333465e847d0e020e240bb817f15c2125424b8cb909de33042a380e315d22b94379837b16aa0d7c4da4ae987120d841b689b295cb2d845b184fb136d2b861c4838d15d62d4c142895488fb00f4236847108fe32e466080c308f92a5e1c48209195a08846528c4b19b2328419481c1071a267e1328ae0902307040d0870107160e3432586d30dde2ba484b81cb16110dee26d86e5217e330426e8cb4841308846528c4b0712082466a8c788413312c10480b1133e204454b8ccd0c660b4c1bd4a97900a0e2466c837719421b1c3738cc90b06172412085ec933f00e41c490e50f56267c66683770dce43ac664499f87121f6c093837486f7161c01c83890cb21b1c1bd812701b241cc3d483a084130e241048cc102ae0dd223ec15301cd088623e8c0d189646c41c4838b071a0adc8e582b9003e15bc31e82391942267c1bb8cb918f211ec38083890e1a0e341ba8157152e330425086ed217e32d426e8b5d15f60884561499f871215bc1c682391942333465c8c7908f6070465682e504ca0e241c68ae515c22b8c2508351069e2ba428f899e981b0e241c592390572158460690e118e930361c4838b0572158464a8c0d21c2311a606c38907160adc15c85610ade0e3400f82390c5e318c6b0848f21c207040d08c530b92303463688290b364372631d23908fa340c6318c7107120e2c15c856121c1318e8d881c119f232746318c5308f2484c0f78c0d18da011c414859b04ca1e8c6b2c77303a535862c3847d07120e2c2c18cd11a07333463a8c9d1ba511f62c58d611a0632546b08c472362318c01d8cfd08f935861c4838b056e3566008801f0115354e0f881b69a6f005c0454d33803e0222697c3a11a57420c2f54d23873e347688684569a2f1bac2fd4d03a47231d223ec2e708fa06da67ec1f1038132c605790da88fb11f40599070992b0e241c591ca9887011c02e4c3fa102368a616c389071a175c9314c2984be412a41bc5c9106d307e26e83f4879b166430e83cc983702142809064879b0f342dd4b0d8fea16ea50dc27b05222bc24fdc5990b751d060a8808e83cb00bc1cf872d00b507063a081e50382085491047f7a47e1ff20e0c1a907160e340e047e5a0ba08aa3d9c91f149a0a1453347278ace17ea118c38907160e34119922f046107960f285f38afa162c66241e583ca1d022dbc9e5050a27aa152c5670be5082623f8cbc83cf175486041e5854a0ab438381e503ce0824355818502ee1fdc0814209855a252c2c69231196233141e4926b194a082463c87f719521a7465e42098162436c236847b0cda18ec65c41e7998a333450d894b0d2e32f20f2c2a5055a48c438381e703ca35f46c286a52462252c34b8d7683cb0e2c1c687271b9e286c2db81ef03ca0c940228c3b1a920f2c10445b7807606dc3b087ab0b6e0e7c2428db88f63123c8a447278e0e1c9c35283c900760e2c4a5832503de06dc3b0872f246a310c34b8c348e4f1c1c3538d431295100634c894a83cf487415282ad24621c9c0f383cb080232540c2870709820fa46dc8b23094e27ec6d444018796012401d820d2405079e3258401007616341569231071235f410683dd036e1d843d5882908da33e468181e7183e1ec43f241e78b1a48c41c5838d0f66354c373866f043a15a40f347b387121ec619483e916191c9e9188c3b1852192c200923107120e2c1c683c9246607bc3d881e503ce005c2b3823907d2306c1948b0c858300ec39342ada4d648c41568cc5196232941e482c11952304c01780490f6633341668cad055607bc61686eb19821224923839e985b0e241bb47b3855a49ac65282c119520e243fb8c7905961eca3fbc58d246232c46098049005e33141e48599030a1c1c2608cbd0fee1b94660847f073e1e8c39083ad094e32e44fdc63b0186125488a47f7997a48c46588c13009200bc66283c90b32307c4fd87a3092a1c8465c84a707590b061c482c7058233343d9ccf119590ab61c482ad08020b2416787b10f6616343f283770fed3096236839e983f48c44fd846d073e0f6c81149fb87160e34337866b0ad20c8c0f347f7807648c46b28d53079235746129259073e11b4238866f0c7635623f2c03b24621b9c3728d651aa635841e48d5d08fe0e7c92c8c248f671ec401d92311b0a373c1e4924918851ec61c5838d03de079c2ae85690f62373c1068c428f630e241038d65192a1b9c4fd866e880349ac9188d3724ce34bc200820d183d10063d8803b0802412a3d8c38919f233f41218cf11a3110061e4858d0ec21d6c3d58723073e285c23686910cda19ac31d86e51a4611d469542ad807649ac918864b05a20b7468b8d1d1a5e0f2415581ef055a1d843ad87ab0e460e7c3288a16855b1f5c67c8cfc85570e2c91342a5855a0a9493582ab198a0b4469742aba4d6192c918838b055632c465282c71952304c92581ef244d0aae935923107160e34168803b1a3a34cc1e4925503ca07bc92787f6854b0ab491887e50c66372c1558cb1054a0f74106926124850a969188d81054a1ec461685c924a6340a155cdcb0556332461f803b0792083492c839c8557372c1e485990c6606941c4838b071a35cc6098049005e492c0f781e503ce005c2b382391942) (q (ReplayFast.packedGroup 6 0x1f42538d7f227a33cc0d0871f008e30f240dcdd108ee36440328dcd006a206c5618c97025a021439c87ad20fd2b0e01a881b08ee364427a8dd10a6e12245658dab09ba1264561481b9ba214e429b881b17b236ac061846b0ac2466c5724bd989ea112424c89e388ee36446e884890dfe31b24f0c5350a6e278426589e29037206c64b4ae584a2331a40dc48d025a206c83f8d310f5a45243a18dab01660352565c5390a6e0e5c8658d311b9e36042368cc7006a161c16889758742461c584447788ee25d46d54837849a20da4bac5390a6e14ec1fc83f7003e15bc23544778a6e14ec23b874718dd11de2f08d11243a325c6be8dcd12ea09345ec8dc521062b9490c8dd10da211dc5654ae59a221bfc29a81810a6e038c8698d67068a1b5c0988ae5135e0d2c4df5227900a1eac87850d381c611b4874832706f1420e90e8c971afa2f644ba86ff18f348643764bd9a43a325c6be89750a6a14dc63c81552106148c363846d17b1420e29a85370a4d31e66e685e11a2209342e48d6718f248a423684971ba243c484190d298f31bfc90c86ee92eb17846888063243a325c6be8dcd0b9214d429b8cc70b0a097c019897518f2489c917852323431b1c6e68127234148be6e6825f244e31e4914c5350a6e1482913cd671b9a01ec37f817903023714379815f244d31e66b38dcd04be1bfc0718c79092e371437992278dae04c44ce4c799ace373437f8dd10dde0b8c3698a7692eb00cc6be8dcd04be16142f08d1100c601f429c853b18f2049c04287370ec2412c6dd8c3d094e25d263cc0331afa373412f85850bc2344403185c918f21ccc39c873720ba201c3b082290bd60a0c82545e18a6e14ec03b85e107fd31e60198d7d1b9a097c62e85350a6e31e4236847508f237146e892218dd2149263cc0630b9200cc12f858521e21e8c3d6905d0ec631e4114521d81a242e2909c5350a6e1b1c2935203973a2eea900c3db1879474e40486548f331e6436c516b8b2243828a4c5390a6e372a886c5390a6e14ec1dc83bb0ace005c1ff50e5a10e30f2845c33306e9421e0fa92009b3b451c32c4c0b993a331a5ecc5370a761d1c1fb90631afa31bc2e18d111b9a09342c1908b21e12f0e0c38179021125d66bf81f5227a33ca467cc3d07b636ea03fc7090c5101f629a853917ae01f429c853b178501f64ba81950a7614d48438d9d087e0f0c60585390a561c1429b809717aa233c61e90b901a243945e580e3139a13ec0888dc5092e124c35283e91b562f6489e871919e6150c09a87dd00fa1ca405a807f0736011c89f50e59b7611b46e784711b5542e60c38179020525d629c8974a10f14e44ba85390a76421c2148bc2a10f14d429c8bd6a10311b424b839f0b0e374283bc48f08f637446e98daa8fe71adc3f990b8a0e3065c38e86b309f20d8490887990db536a601480a704a248dc02f4d618a6a14e462184cd09aa2f5a621cdbb07ba30da06cc5390a7631bc2be8d5318d203646b08da91be641c41cf87ad0e62303c92b8c5f227a310c6285071805e303a6f9c46d08e2373c6324da998de07bc8ab8da89ac331a46378c77090a1a5c6b04dad8a7214dc317863118ca364e061846a9ac336b46b087fd0f5620a460740d998d231bc6a9857d0e0a312401c8487073e1e9439180d918ee1a9434b8d6103de252c173916f189903666248c6f18d2121c06c86910072354c2be839f0f4a1c8c6c98d609bd3185c2fa4d938426303a06ccc490072354c2be8c69090e0e7c3d287230f5a1d0c6c98d6103de252c06c8c5b21be45bc31e8c4d059e315a6c9cc490072354c2be8c69090e0e7c3d287230f5a1cc43a187a30ee631a434e8c59189237a406b80d918b6437c31e8c57059e31348b781ef1b25036662480d9189214e429b82e10596313462b863d21ce1b9424d80cd08d537a629c8537015e02cc0588c6518ae191c23540d98b1a19ac33686e50c7618f46358c6518ae04bc05982cb01b1379e37285209b9f14e429b8dce9ba718ec88b4dcf818611926e5c397219536b60f7916f1b53081c6264d938b1e06fc10a8c0f18a2166c023899f8b76267c02d4d8598be44f46284d818b1e466a6bec5370a7635de2ea83f69ae714d429b86eb0a4135862be85390a76285c62f913d18a2166c2de8d5387ba303a697c5c70b0634ba699c1a9034e085a41cc05522d514b629685030c9a20e4681cb8b0d41333618e8308999346d42dd4cc184264932606d077181907560fb81d4983f019460f478b8f160cba65cccb905a20b4c6f34cb99bd20b9c6f94cb5864e0af2652c0650b8e48a2650c457000e0eb263cc281209531b622484f518d931d6171825b037131c635e84ea98db13ac26e8bcc904309144104c638bae17ea629c5d70bed312e2ea83fa988f17841fe4c2d8c3a17aa606c06501052d8e2908529023613ca1f9c0650b8e0fca5b0c59907a6421a5aec5c9049a43f25aac2f703d52d4e2cd91d296930bdc15d44bd81ea12f2584c03b03712ba605c82c905622ba40dc4afb807a34cc0734aeb83e2412a54bc38902aa2a5a574c7710eb12b863948796936b02e44da4a978dd20de24dac63508b1267e14481d2903f354c0e044ef86a2299a1bdc79f103d08261108ca5189608241bd8c79195a0b2c0e08389071a3364650847d8652267a1bdc221189608246568ca50e02) (ReplayFast.packedGroup 6 0x115c0058757094e0114561c595219e35ea246c32721fa36041228cc2836b000c236849503aa115403181a300f606040c480790dfe1c145618d891b1a15f401a83a10f461eb43e287631596155c2b68d210c7a278c1a28d8121be32dc35581b5061a07dc246456d892a36246c6846d0172115c00584a7008a35bc86783930ada475a565c7c520ba018c0d18acb13c6348405c863508ae002c3ab84a7008a16548678d6e95970c9c87e8d81048a32da561c5cf0afa00d41d087a30f5a1ebc3b18c1f24321f5c65d49e38c7a278606082bc88ab1bfc29c81810a76341c6848d0d1a1e15f401a84dd07b20e843d187ad0f4a1e9c3d787c50e721c8c4018c1f136a1f642a8855719fe344c22a863d01820af425383451a0a360486f913d19461a4466989ad83ee44020eac49508da07542858003135a36dc1ec89e12432330a4f0cd8f21e2171c3d388030f5a1ce401a857904be303490649ada1e21e9c40187ad0e721e8c3d78035000615e43ec8d8d07b2233c90c8cb7040e4832467c25f243232da3ecc0650b8e307c1fa87c904be486465d47c980ca306a285c0030a6a14e438285371b2a371c6df8daf09ba15f401a8bd517b60e8426587a317be1f143558321136a119682a8d3483ab1254236807b000605e40c0853703aa48646618cbb196e15f401a83a109ba01943d187ad0f521f1439c87d9136a329c31e80c1057a0ccc0af8caf02620214285836b135907562c68003084e11b424a81d5006615fc23283a088ef0f646db4465806615fc3d187ad0f5e1f1439c87631612412c10581f7041a1edc032808508ee358c6ad84dd08c91ede6ab82c90919119632589b508ca12366718d3d1a420bdc82a4465936a01941f8808507ea020c2ab818d012e116405a80b708ca11de0988c3888cb14ac60282ed0ef61d420eac0330afe14e429d825b08ca358c6af8d5b1aae13741d087a30ee61ebc3e28c1f136a15442ab8d1b08b2115482a8007094e0bbc6aa913d03aa337a232c58d084f1b9c63143ab8b162c2206dc5350a722eb42138bae81af113c3ab40898aae0fd2025c04b0b460eaa03ec7cb0e75000e23b8d9101b6171c03e8dc5011236ac26e84750002035c6e8863108b2002400183f50f6e43aa06bc0891b5601f46e284771b22137423a80db000226d469880d7192e41542468465198d00062e387c70f921ee43d483f5000243aa246c0d7192e455c0c38179063a0422232c0d7192e01f46e280891b5611d423b8d9109ba036c2c185c7007643ac3d187a70f5e1f1440183f5136a019c6988d110c7a030415e83331ace1b5c12e85ec81af01f46e280891b5611d423b8d9109ba036c2e38039016643ac3d187ad0f5e1f143a183f5136a03540338d31024e04bc688908b1acd022603e8dc501b614e429b8397219634c40448c970072122c05890eb0f5a1d0c06a80d7025a0b4c1678c6f1ba245ac66340898a7214dc1cb90cb1a6201f46e280db0b06373c06f849508da11ac6e88dbb0c5e1584368920107321ea4404865905a2466c663407d88ee364403e806518de0184232921d192e038c072808880fb061c0bc810308ee364406d85c7091a1e8c3d783f508ca01f42498dab1b761144561802f18791236232846d01b6160c467839888cb036c2f1807d0dfe14d429b85210a46049c2328c6f02a6055c64b86ef007241dc6e990eb179a36ac3d684510e860352232c5370a6a148c29080db0b0611dc6c885c70bc6019401a825923411136922875481b7233c6dd818702f2040c23280db08da11346378dcd00fa14e429d8495193a36ac66384a71afe44f48728cf288cb036c236844d18de373429a85371ba211946e28587091a054c2498527193a36ac6dd86c70dd6331c31892011ace00ec84082e3210a1ea2246cdd10b0e036c236844d18de373429c8537192e12344f08397219634c46dd80b12402436a4f0c49f01b51c9e2ae8726891b0b9c605446589ea036c2268c6f1b9a14d429b846501c63274663848d0fb72cb44d384fb165512366e882d11a62452424c44659ba211b429c8537192e128401c907f072e432c3d68d310e8602c416980d681b714e429b80db1b560e5c8658dcf08ca445c6e98d31192e02bc00c85690c5e374416990cf1afe1f6c6e2848d00fa14ec2c390db074a2f023edc2d30a6a14dc24785210a461b1c09385870cb2451c3ed40db889a31bc6e685350a6e27846e8863113c6371429085231ae61b1c09381531ace161c23c8c9705ca00e46ce80da93c7278c4f0cdcd08ee364429b89e11b8a13746dd846f1799278629a85371bcd11366e684771b2214dc2268acb1b8a27846e98dab15cb137423a8bcc93c300d45658dc50a7214dc23689e11b560e5c86584951a62325c6dd80b1025a035483987a924020e6a4f0cacb00f606048b2846d006a11dc6c88dc500fa061c29c87050a7613745728dbb094e35fc89e920107361e8c3e289b51a62415431e83090642437c4f081311acd2b96224849a959742e440dc6e50a6a14dc24b8520889b11dc6c880651ba2206c6e290b91596373c6d5844d08f200d42c383a10f462b0c6dd444d9b9e36ac03e844d08a214d429b8bf70e0a36ec35284cb17f12b2e85c8dd108ee3644032807d0e0a14dc23684931b5636ec35280350b0e0e843d18ac308a22f7c29a853709962f6a561c53b0a72)))) (q (q (ReplayFast.packedGroup 6 0x3604667498780ca000c2be881b130e36845d980ab2371201666592191ba9075685c800b00061c242f1862903aa201423684971b2e187c12c8d2e900b307c2e380650af214d429b825919ba201439b8c1a983f2d8429c85371b12187c61780a71309075638485e30c52000c00590b916c2075412c8c1f1b12187c23c8ac6983f000c2bc85c7183e1ce44038cdc983f019429a85371837021409385228a4b14d429b87ad0f4e1ce42924c0d82aa148a0eac00308da075412c8c0c8bcb19542f285c083ab15e42a885c71b1a187c878869707b207543d24c0d88da000c2bc861f1a5643c2605c7610f560e82602c5350a6e1d843ae87370a4b200c04285ed024e1b1c2924bfd96c236243b087ab21e211c46c64bfb87ba43225fcc59b008e08040e949878a6a14ec221498592fe261c225898497e715fc84f4bf18a7214ec024804717b3360c89e8cf69797055429a8537092e48825e0c697197d2ede2eb823697670e741ec83d51b352d862498dce9613173c3ab49dd93ba000a565c59b0b322b0e64f913d196527764ed83d90739276e6e18da508f20e824ecc3c9073d06960d287570c6a18cc64684911935271e34b9240919f187c2f348cb87ba30423e3c6e90cdd00a68c5840e801701ec0bc8181001600a4649815b0f8d20f629c853b0b36166463f913d19111f1e64d80030a6a1c1464886a50d2e1f1c3ecc9d509f62f923e3c53717bd11be29a8537176e2eec5d384fb01c6271a228c5390a76166c2cc8ce3227a35ba054c5570aa23282025c047222100a6382800b0d4a00a400185350a7615f401a87c707421e8c3d287210e46012c22886970fb2166c61b8201008e11bc6b081e5015210fc6cd446f800615f41e1846f07d51f6600185390a7633ac89e83e90216363461b8b610806366c246c5350a7610fa228c0350afa1f1c1d087a50e46195c228410b8a7214ec675913d1af1012e001804b0b3616643dc404b8006370c1ec80350afa1f1c1d087a30f5e365c24687a50e461eb439887210e0a1a9429c853708a21a746a787d90a1615a42b0883d072e432c69c81a50eae012c67d810b199e31141f7c20d2469012e1d185350a6e42b402584cb07de0fa45d9483d8ee6000c3dc8d87219e01146228201133d1f666e185350a7214dc24c8db309ba2fdc2658bf28f8f122423f8dc28caf00d42be85350a6e154c2cd85990f72195c244849907422fe45fd87a909f2474a32bc0350a7214dc29d83972196373c23683a10f52202432a86570da21f1c89e8d831a3e36041688cb28f8f33dc66b8d8105a2327a3dcc5390a7633ec89e8d8688a300d42be85390a6e11446cb8dc308fe0e843d187af091a1ee41cb90cb1b9e34e40d2875717be14d429d83ef17e213ec07189d88f7314dc24c8db309ba2fe2285c5390a6e364a246c5390a6e155c3178c1f1b2636ca228c0350afa1bfc29a853709120e843d4880908a212645fc8bfb09f213ec32a8bfd13ba18bc31986310de20dcc4f08d2488a312242be85390a6e0e5c86580c308d618bc2b785610caa195c36386d1233612341688d3508a234a2246c57d199632fc228c3d91bd216e2014c00b000614e429b8dc90af6113c228846d00520e843d28723091a369c1cb90cb018634b46db846b0c660f6434b92050ac245340f782d1107a330a246c00b214a1142237c5350a7611562dd8617088500a60148c3888a3373c6d38dc900061c143528db708e61a5c5e8444f8a7214ec2cd8599036b33bc89e8d7a8017000c00581b508de115401a80030afa374c6d380650a7214dc29d848d17962f345e088cb0742113c22883ef0f461c7c3ab8045074e2b0a246cdd31b4e11c46db445588de1bfc2be850b091a1152013c5350a6e13fc013448d9ba611fc6d244559ba601ec24684551b5d142e23a8c6c88df374c03d8d891b1e11d42378d9508ab14d40bc81810a6e2f345e784f909f62f4c22a89ca88df374c6c48d8f08ea233c55844558dce057a0dacdd300f605e40c085371926322c0ad8c8d09ba06d44ed846f192106d66458c931ba6323426e86ff18da14d429b80278a0a2f6a005c07b000605e40c0846d0016324c645815b00ca06d464c80270afa00d41d087a30f5a1ce404281310a163212013c00b1926322c0da8c9900062b2c3d18c9300f605e40c0815b036a32640018b090dce1634236837d08aa32340138c83066608fc640402789ba26d43e387b9183e153c3ec85fd004e0e82565cacb161309546424acb80f605e40c0815b1916142c64947d984a231ea3e4c4dd1369142e37387c50f5e11b41be8455191a137460f89b50b9e320c1998c8088ab1b9c2c6846d0dfe14e40c08537072e432c31d83471922437c0d585d70afa00d41d083d90d2215d42fa87a50b2a185c0eac7230b7106d6032846d000614e429b85790b8e06d4646863b08d600d41d080110f461eb43d387af0e72200c1fa87c904be070c63d41b58b8e11b460f87af0f4643c2005c46d00f6000c0c48181092a075403c84550016142c0da89e30adb0c9c87441b58af2018c0d1849508da06d42468d891a4218d401a83a10f461eb43e2856c891b00d41d087a30f5a1e9c3d7873910061f620dac24d1b1e00d430f8d2e8017000c236849503aa115403181a3036a36dc6d38d8f0b9e15f401a83a10f461eb482e87c5091a278c69680b90c6a) (q (ReplayFast.packedGroup 6 0x69400580030e0a312406c8c730af2075462f921918ee36b422586a518d21a5c30f80a88897486463b800303aa317c5b08c650a721c143528c690d2e129c2398bf483ab03646398b6118ca000c38481890a7214dc29d913d18a2075431482750c3e2e24402828515fe2bf42258b0083ab15e4236849718ee354c6d681d50f460e620eac59b034215e43ab81c30b8e31542f08c60815316645b08c650a7211b46348d53094e16e447887f50e421f1405487568387068c2bc923c834b1bfc0d281d518f207540d2800b0a1619d42b68041038616c430d467598d631cc368921918ed186e6ea8dc90dae35b22d8c5b10da21b54639856d1ad116c66358dc70da6358c2b6c15106fd149615d83468a1707540d287090c52010400187050386142c35385250c3e37546a5869915be0a4c5c945258a4a14d429b8bea8a4b371c6e48d470c3e1a64600450b8082070c384818920be466c0de82750aee157c2b081ef0a1614946e38dc919de30e46d3861f008e0f7423c8add160e09ec0f2452583121c2413a85350a6e14ec1fb85250ada187c5f5456d9b2a13746d7452595aa2ffc13e8b0283ab069400580030dfe14e429b853b189220f464c8c930af2075464d86ed0da21d1c64585c711be23845f084dd191a432c64186330fd6200c46741d5801645ac62441a58016360464e8c488017002c6be81a4826309240988084834b15b4648856d130a002c00186ff0e0a075464d86a50d2e069464986ed0da22fb20d2cc9b0bc232042e4883d0af20e54292846d0a7214dc24f90f121961e8c0d28c828a4b17846408579006a232c2928485073d0756005856d000626140ea85e11902172412680630af200d446587e88a1312446e941d583aa15b463d8591130a002c2f08c81000620f42bc83ed0a7214dc6498509191a18ec2358011006a232c33a873503de2d5a284c56d1926112424d898503aa15b463d85910016178464085c9049a000c41e8579006a232c284908d0c5e305a2b6c98503aa002c2f080030ada328c2d88cc3197e20dc66780350b92093403185790a6a14dc1ec847f211a0e7487487a30f5a0c9c3e2873913c6021465385010a0e26d45fb8495197516c62f08ca30b9209340318579006a32fc1ec87e88adb000c00589850ada261c3678b610bc216c430d84711a11186e2f092191a2a15e401a83d9073a1ea440485e10a6a14dc34b86550da61b1c68081550a4d16c600189850af200d4005856d0d9e0f641ce87a710061eb439c87a320ba261c27a852b0e0a14dc0d18063049a172490c85b116ba020c8468ce90bd61d5c3528385064e2d7c087835b031a186430d8597026e1d3441849878d9e2d842bc85e10aae18bc01a83d9073a1e8c82e89870c6218d490c8d391a2a030465a8b5c930f15e401a85e11a12018c12687e9a11a1b1c4c346cf96c21b3c6d286312432370a367c5e11a1a2d842bc81a30b92369490c8dc308f243c43d187570d97166c2cc810a8a4b17241268063006a149232bd1b5220115b600185e1167e15b468680351a1e15e429c853b07b211fc1ce87a90f4a202439186570d9634548ab81ef0e6a285c2cd8d05227a334a365c6d10ca9195e01a85790aa618bc39a850b03de34248ab86310d9d15b659f80030bc2195c317850b0d961b3c8ab81ef0c5e142c2a98579006a1cd46d286351a52278c6db84750ad91cd61ec9205236a0e72367c9dd1b85195e59f80030af21c1436786a50e6a195c22747358b92068c28487571b9236dc3d1848521e11b3e8ab81ef0b9209342bc80350d9e166c2cc810b07b2276c1ce46cf8b92068c2bc87e90a121c8c9028db68a1300d42e4824d03461fac3ab90970e6a1e8c674850921e11b2e2e481a30af220dc2278da708f218c486e90f08ceb17241268063006a15e429a852b0a6e14ec84685b1073a1b3c36586750f461eb43d3905d0e72200c5ae822919d2317461685eb070a140428380950c322fbc8c5919e967f17840018b3f0d2e34346db88378912489c41b4b3f8bc2000c59f8d0d1b86093401a8b9b07860f248868d78973717243488579211a16c4363862f21cd2cfe00185e1243227722d8c5c9034615e41ce87a30f4e1d5c40185b10bd527762bc8d15006a0f641ce824d0b92276e59f87a6930b002c64c81d5199614dc29d83f70abe466a1f1c5390a76166c2cc8bd883ab002c6be800b0e1218a400189db0eba200c128857f0a6a14dc29d83f907ee005c2e18567219e110c3848629000614d429d83e3173633746cf400b800614d429b800b217207542bf803313ba09444ed87610e6e26145d98d950a460194602c12701092ff629a853718192ece001857f006609444ed8bb317f926163b087ab16c211b424b89849767171c0328c0508da302a4eec00313b61d843d580330afe2d8440d89dc93b700cc2bf8251211126161cf83d913b5075601a81d4900b14e429b898483ab002c85c800303aa20145d98ccb00822d846d7857b037a07bc23c83a10f4a1c8c6df85390a761a5c9028a170b362f625d9c00b217214d429b8bb31b020954657815517831bac2934bb380062014325870517662f043528aba9767360485c4805a172002c38488050c52206c5d949878a6a14dc290852708da049c1d091b70109201600590b903aa201460d89871036365a60dc25517662f2c90c8cae9767) (ReplayFast.packedGroup 6 0x154429a85370e6a113c3a080a9008a12bc1f1803b0da22cd459984510b6613e43d388030bcd1d062a687388e6b1cd439cc0b321b51cd629a8537001642e40d986d582a6148a240c5990b3611b424087b91ba611c434944818b32166c23984810d26113c5b090b88da300ec1ec92648d9f347c89e8cd68d2714e429d8ce7227a35d22aac5390a760ee486783c324b5142e29c853b185644f460c44518a9a0e720e9c64b0b32166c38281d2880f00f429c853b227a433c66f80170e810df629c853b1a7644f466d41d38d4a33b408541d1841a490a022c04b073242e4054800b000614dc2ca85550a9a166c2cc84af0f7206cc85f845103a2338466b90cf008a005c1038c19005a490c3ac87610f56074c66980670e3e02e46738c251b9d074e01e86ff0302175c0e941d1807a000c37f8539030214ec89e81d10bae01b40e9c2370e820d0a0e8c5991a3e0b4429b90bf08a2154c2a886ff03020d1c682806703a23554194824304561da482e87591015074629a853702a20df4375844f047629bc53884fb132506ce29c853b1b09012e00580030a7214ec025859b0b323614001804b0b360e642cc87b90b2a101c85c8705007a074c0d981510d4a074467090a9219d06ce2bf86ff03020d148e582f719c2334c66f90cf04860b8c0228207183206cc226c02d1045074e01e80d780da022a025c003080e42e41cc800b009631dc06b8cfb03ee14dc85f8d970afe067c622802d008e0174395877303a62d4c13182ef0ce2477c3178b091a29035e29b90bf1b2e000c2bf819f038a0bdc06b87b90ce2345431785cf0eae3114395820d005a48d2025c40707321c1402586a503a342e417b91cb0a7614e489e86ff030207441a290a70016000c607844d18bd074685c82f7239614ec29c913d0016000c19980d718be0744226c20d005a410463440d78a16477a025c40721720e6400580030e0a1a94025820701ae175c8ef806d04c608dc19986cf03a200b4023805d03a6088e3b9872a83a330dc3498c2681af14dc85f80030afe067c8a480d719ce338c6698ceb0c62173c4e340d78a6e42fc001857f033e452406b86971a1a36346d28c370b9e18c401680470899035e8a480030a7214dc2de87f50ff61dcc40486d105de0c745a981d113ea290c5228c1d1866088c06b46d181821bfc0c08671239618bc2b78561068a0544822846d0caa1b1c2fd404b8afe31446348c0f03ee1a5c02546cf99be33ac349c2e319d919d62b7861b8ac217ea2b6c03b24c9101e85c83990152002c00187090312313466784af080e477c13a850b80da00f406081ad0e0a0bdc3388573004a076490d44af8a7214ec56544078a6e42fc65b8ca30b9e068c2bd9149197618c406087570eaa1fd4406876d080e0544822846d197e1a5c2dc86550c2e1b1c2fc4407994614dc85f8cb70dfe0604657834523960bdc64f81a3047a09944094399a17202a400580030a6e10f42038cbb189a42fc40d8cb7198615f423a83990f461f143e48ca713c612bc28586ff0302477c1a286e70ad916c603682348a17415417b8709031209d2257d0b920aa18f44f181ad001602a4626803d00061c2437f818703021c146558309095e32bc1a285d700da08d48d491bb04220e3c43244af8e0a186a203d0b900061c1420384af0a16206c2d88d4705860b546968d630c7a186e35590de8b63206c01d843d1b4e15fc2c68db708e20e7c3d187ad0ee61d8c2d886e70fae318c68745b19036113c37f81811ac60b2469689e320aa0d1417782f70bae01b411a861b19dd142e00580d8895f101c001857f2172002c29b80d9217e142c2578451007611d41cf87a30f5a1e943b987630e4619d434987b71aae07dc164904b1a42090c82a8d0705de175c03685b104691a4e29b90bf0b1a1b9c3eb8c631a0d19d6228857f04160b0c16a85bd1a42355c34891c08a17000c2bf803b073a1eb43b1850a8c3707dc2d8c26303a1142e21e800318662fcc285824f1ab5142e21e858d0dce1f5c6318d08895f137405484af000614e429b853b07d244f410c82071469012e016804a895f14dc5cb444b8e621ed2203c407000615fc160443d892a373a203c20700050ffe17b82b8834b14dc29d806f07fd02a6054916b026a02a40d28c9d1931069609a8003119604d429d80a90a6e326c3a38c8b0b8e0694001857b107a10f4225861f11b2101a225c5e300fd10f609a80a91936178c0d280030af61c24314853b0a6e1d1c64585c7107a187c46c91bd0b71101e3f5875310061eac2f3864d0731069629c85370c6218cc6468dcb190504d60548c9d034a02a40a985350a6e148c0d28b610152000c38485350e0a125c352844b03aa189c09a8db31b4a366434b83d9240504d60d280a9089607540018135080e10f41ea8d70887b112c29c853b0879112e0a9803f07d24384047855d002e433a203c705092e1a9400187090a7214ec0ea8627080e10f61dc855d21c1101e6b88d831b0e35e430e8697177904d638281a5092e1a94054815309ea000c38483a307d20f2406d84af094e370c6df81d50c4e366c09a861d0d262ef20eac7090a6a14ec314843c826b36fc60380030e1214d429b853b0c4e366c30e89c517422ee45da8111080e41e206dc00b0e1214d429c85370a762ec44e18b9f17562eb438c8111026a107c31380da8153))) (q (q (ReplayFast.packedGroup 6 0x271a51dc9c70526276e514836b140d26364c385910aee406c7758a170072123c1cf87a30f4a1dcc39189db14763e242cd898d04fa16ea522c6fd0b221bbc4c38a45149607f4537897513ba3e3476382e514e529be52286fd0b221bbc52582990b6a1c0c3528a9c949727dc4f3836113d526164fb8a4b13d204644c24a4b86a227aa522c9db13e6285c2c8901b130e3bac01c8577091e0e7c3d189db0ee628ec7c4898d147b0a244834a3b930e3bac2c8901b0aee277415f87b11f89285e1ee8e2a8f630b4c3d84a118426380a4fcca4b06ca28924eec5610abe1bf40f488f1068a0bdc06482ba93b7084c71549cd9ce225c46ee49c7938e0dac1b28b18938f2cf41ae8b90817f07bc05f89711c552716664839c93871bf42c886ef12f925c62cd897092fb25f456e499f933e095c12a8e6a933f397c12c8f4e931b2fe471541e98abe15740f44987808206f24c2c9f7131a0d9c4f5497d94e60d8454d497595ba2a2c1a88a9a92e300bc1ee8769008e1e8c3d687a50ee61cc4391899e83d309a40f48017046923c637e8341068609a4039823491bf09a411942bf8ac2157417b8b5500320afa46cc63515d1233e37e862a8263018c09848cb840a36a2296c7110a5917ce2bc8cc0855b17cc1564865806e313a41ed1f123dd1d0624287408903162c24044518afe1142411c0331851206e01a83a090270e2485147c98b064192125c24b13f11d4e2c587c883bb09343a940f781ee0772406c02d17e5202e1008b52900b03cc66647fb86b647ea3f5c1a310251e8638e87a0826b034409a47e9892a487a3e4c03b07391ede127823b1f411ed6127823b1f351e9e1bb876d86fe04641a340138026005489547698afa2fea3aac58b09161202101cdf504060844700475380c61724114474d87b6121c1cf47418b0e0f6c1cf473980821cd60aa80e6817b02f4073472f8d1a471a296c4d10a591b4633c82f28d9f01b403482728d97066487f442d885e10b4210897c8d2716941de40f98e161c0c29c80f909821876027818a8bcf179c4bb8425178d179e217842112e110c6218842f085a25e2218c97708622f8a0eec1dd0611083e1078df48bcb0a5414e8a8c8b6712242478f00878b0f141eb85b28b87170c16882cf1de1170e76882e71f9916e62dc8fd905ce3b622dcc2d1059e3c1a2d9c3dd0796407a1e2c3c51c720f2471743c587aa0f1471941f3838207dc0f98d488b2b169c82481ea8aab190415e455383520e4c2d680908587132c16144e985460bb2257c07509d20ff2240c03b12e910f6036823687df064409b437d85260a7449742c38e3247aa157c21522dd082e31982ae83a30b9c1698ca6834b14e429b84fb17a9067e29c89cc81b7012c02283c90afa487400580a921720e6421e81d101b631a465f8dbf1b4a34a40cf803b0c6a06943ab925e834b170c2e381a51b19036e0e8921d217210f4054800b0afa012c1e480db18ae31946268df30c6a02e4253803b1a45036e0e8921d217210f402583c907320e8c1f480a900960f2406d8ca719760df42538635017211c468e40dba17202a42be803b09021e8c3d687a50f8a1cc439182c301b60fbc6198c21094e284206dc691217211fc10584c702a6036a240c5350a6e0e7c23686d504150df660a8cbb08e220a2161c57d008a285c2dc861f06f9082e238847f1b4d07560a8906a83a3012c1d1921d015242e41e48399087a074482a82f707d21c14355857d0792120465f8dbf1a8a00ec10581d51b360b0c86a448183aa1c2429a85390c4e120434e8bb117762e742538d9889031c2431385391a82352c69f84a70c3a2eba237ca3b099628f21f1c63b08d50f3631e8b4886fb332c1068c4085871e9439183cc83a333ac161804b079e0114382857d06fa42e41f18ce71b9e2d8424a846d19de1a940e8846e87c7129c238839f0f461c841d6804918310df601c803b0152327a161d1a30095074667d869719d5012e025844f036714e429d8ac28097142c02583e10215012e0d987b90a1600b42bf8045080e0f8c161845103a20b9c16e85b300960df2161c1b30f72142c106857f008a1d6c39182c30b79101e016857f1982094c3ff876317e50f8e29c853b17b106ce285802d041a15fc022921d0366042c1f0839910521eb43d287310ec61c8c5f985bb19820a545f8805a85871a5c08541b3801606cc85c85350a7214dc29d846d1b9e1a4c161913d08ea1b546bd42c3a17211b46e78693001606cc29a853708ea1b5467741d382a242aa022c59b0b32142c022820d089e12ba022c59b0b32101c2d982c306fa1b2c1f0848103a6153422784af059e01141f182532419113e0c38179058b457c05442c383a60b0c162844e880f061c0bc8109030e05e48af86cb07c216642cd854d0b2a002c05490b9008a06cc25783e3005a154c3dc905505ee33842aa87612096097420345558b2a1cbc2aa4553815212bc01683e30d960f842408697105215342a987ad0f521e943b188090e46179482545b38a7214ec36741d38b32166c0e9810a88a308340db444f815212ba0e9c59b0b32113c0e987b8889f12042cc859b0a9a14e429b844f0d2610f431d883d08d60f64658444f890215341ec844f08a2125c39c883c88a3113c22484810b32166c2a6849b01a202a425786d1041a142a227c3d909022f0c2cc859b0a9a) (ReplayFast.packedGroup 6 0x1c748ca87a092eb443c02d40ab815602b46f249718a321bb2292d0c12059021e37e808687ff184c2214289853a24ca043c1d704d20a243768157010e0dd400f806b0a490a2613486fd0e121c0c1bb837f0232052c84c8ad5068d0a1e1ff8289050e248a1ffca51053a24721a8c15701190846108829d123e194c495421194ce194c54941f98e061a920f4ca3d13c902fe05f81e9042207e412b8f4d0482095c12c855f1d2a3e84036823504d2086c87141f9817e07a410881f91e9a08441a88f3a8533075c40241f98dfa1c0c2c886ef0d4e07e454d8add15b60a641c786d31fed0a662c883fe83f3164438186a70dfa0a644ba81f9153e0a1c53b84ef14c60d7c4ce897123c525d62c887030d4e0a643698ff706a30e3c54742999fc20a6454f8adf063229da14cc59123d22a3c1a88a6a84230a642c88f4d04ae2ae410882990b223d3412b8a8f043229ac08e834b1505084614c85911e9a095c10842c7858e249a14cc6fd0dde0a644c6825712ea2b743698f7c92eb1bf43778299131a095c4ba8f7c931b0a647a64309805e0c224c2c291051a2892163c29d151d0afe2148abe842308445474299853206ec163825704823e8412c82bf1d290c2602d872d21910b1e37e86ef06120b1c4e149758da616d2163c2c70b6923c65c585448b6b2a7c14e8934858f0c24547829d058d0c2680c870306122b74539864f0d4a2b6a184ca8f053a24d480c870314d6193c35291e8857f157c565843c85330a6412c825721c63a5214cca8f1572084614c89ee83f327dc14d893483d302fc80b82bf04221bf4377903f1fea0b641c781e914ce271c11e827d11e23eca0f4cff5071e0c2411e8fb303d23e2c0fc8a1e86133fd41c787030d4e2a748f6903c857f16447bd4211817e405c1088f7b0dfa1bbc81f82bf138e0a4c14a896906d6250a15fc56113860afc14e8935058f0d8448f42bf953e299c17282cd0c9e3c147eb8a9d063e19c2108c6fd0dde02fc80b8a3b04210ace1498295051e2432108c0bf202e3dec37e86ef130e40fc78282e514e6292c14c82111f1607ec725421183d227747d982bf15020ca47eb40bf8abe02fc163861f148a095c12082b30b22267c7988f0f00da084411a8269042e28e2159c2c7017e291412082570c3e157c37e87030dde1a9c159899f1ea23cc4787806d0d32084411a8a4904d2085a159c7030d4e090412b82590c3e15dc18481bb0b6a0acc13c8985043607bc1348974930b2c14583835115cd25d67078fa507ba1a642e084018ffa1eac3b442b38ac6157c5c78b1908020c4c74c8fa5168a01b421e917b01ee0aca2dac3090482095c12c855f1d063e440368971046910065c88b8f0c9e2c62184c7030d4e090412b861f080208445128a49062a1a645098fa501e607a418444018482095c30f8f9103d23e140fe8a3887ff29cc1a8c64f06323f92163c0bf0abe0d4416385911e9e267c79e823d04220e3c78d806d046a098c1348f0b042e289414a82231c050b1e1a880bf0e061a9c1638f4f1e7a3dfc11e8211071e1a6478d8a27171e085c13485b4858f1c0c35386fd0dde0b1c11e83ff138e0a4c13e840111e323c44b8c269043523c6571836b15e910067cb8fb505b210021ffc2c7047a1bf437783ff13f2084447881e91f2d0ffe37e86ef05260a3c4ed42c78e061a9c2b185610dfa406c7f1869904220ffc0dd894b058e0b7c7e28eeb0182278415d80f7004a04841a2822d0b6a2e3c13c8b048b6b0a4c13e8af287ff29241498a2686a302fc38183511e9e3cf41c786ab1eea1a7454e43518e061644353835112e2270c10d86fd0dde13bc547828707fe0d844ba43ff8dfa29dc526836704d2478c4c943518e06164435386fd0dde0ffc1a885b511e227ac4fa838f23da3fca4bac35f14c6267413491e292e3406c7f1869915b62a744a58287061e298453f81d7212523c60fe82111f0d16d62c887030d4e0ffc37e86ef03d20d144c28211042638821a8c97506a216d414c8a9c86a327ac4fb835113d10ffe80d8fe30d3208444fa40bf8abe263405f8a4504ae09041ff899f11e23c3a1ffc98d03de02fc522821503760ffc12b82590aee2b2c4e643ff8482095c12c855f0aee273421e8e0f12e23e0205fc98d0abe0ffc05f85911e9e267c11e8f1b11e301b411a88df84d2086205fc3ff131a1bf4377859303de0c342bb82150376237c56580bf04aa271c7398de5052a09f411148df842a07bc186855f14de095411e89c7052a09f446f843d1ce6088c6f248df9f06088c70a43ff931a29c41ff8219023b15842af855d0dfa23c417b82bb003204740f6826906890ffe53882191e9e15842af88df1e360ffc796832915052b0e0a98afa942329cc5088a8a94e316445618a7095fb247c14e8a6695971bf406b8aca89df13bc574cabd06ae2a0a561c6fd0dde2b0a56ac0c505752b2e1a291e30242023a277ca7709de2992561cabd14d60d845474a71861a29be2bb80be931b263430f8a6e94230d2c54d498d931a28444c68f4f0abe15dc4f7899f047a3c6c0f4806d1e1608d42cd82631c060f745fc82230ee60a545864223805e0f740238bf90446016a537ca3915720a344bc498d931a187c5378257157129be4c6861f148a096451c81fd042638240f490e32205291630f8ab8931b1bf42c886ef148a263451dca3b051e)) (q (ReplayFast.packedGroup 6 0x21c4e381ef028a152406983c3126206bc10c81c5043a0c342af855d0c2a2afc13481d714fa02ac13182111046029c3ac875d0eb64174401872303ba384c2dd85510bd5084604389c7028a15242bb81af01a6087410c81c50abe157430a826303ae2a6c0f783c312620c3455f826914fa02ac1088dd91cfa2034203875d0eb6154440187230bd21704363897d0b8902ae04b82630bfe10b482587590eba1d6c82e876f0e460a7c0558227014e392c21185bb00c615441144227870e14cc73f8ea90fd616ec2e0840d0aa2165c38d87bd0f7e089c3c186f906560bc2310c9310c3f297c1428a9a8b6b376473c83d31cf915260d782c70a4b2a2446f842e885b00b40198de4884738541348e0c828b108c0a2842f0c26021c11d8253049e271c0d7821904d23e8c04683510296245c7d685491399108e5378144850700ec6434145938e021c0a28ab8842307bc2bb85c90bd62004403905d0ec6416c82541458422187c0f7828704c6184c0d7821904d20a0c0eb821d0ac21bf404684430646447c57e835102a6051428e851b068a19ac15c85b8842307bc14382630c2606bc10c82690506087437e808d08860c8c88f8afd06a2051428e851b068a16d4574866b0422406a141c42d0506108c7d642838c460a0c725442d8abe15dc310861f1c723eac016904b0eb241743f590c12055108e2af8e3b206200b43eb875920ba1fac29240d3810e271c06984230476094c0d7842f0c2611042178613107a10b44a8442381a610bc41e80870476094c4e381af05260a54309895b084611044a8c8df1f59034e4e38087035e254454d8931050a297c10e89311552184c2208613157e1094539832315b60c7453e856101a6086408e8a8b057228441518fbe92a30a1c3098441138e021c0d782870c2627a410c81d9078b1a4c1e2494d831e0d9c41340c7818e11a24a4c9491c860f1c71a494987960f6c812413d835e32e46f682cf1c3904ee09d816502790bd617a91f5081e03a456783a3098120ce4f68295121d07a641981e913e624c41408a5e84df44f4863826e8b232534189894283770a4c14a895c817f0a4c14a8966810f06ec4418087017e1cb410d8703043a1644353842f03ae09a44b8894913d628e4148830f12a128e65c78313168927ae4f58e8b047e3e5a4b8c42f0c260a4c14a894d1286259c1898a390c9e19444b4895d12e2110a51cce8d04b23fe24f5c259048239d205fc72d04360fac4f540878376220c05f89c70436158410e8591007e021c21749eb907a0f1402a86930c2610be537842e93cb0a544ac49c78e5a220a4c2ca3d14e925967ae8eb705a63c8a48bd137088520f64b28293052a255a037c06f011520ce48b829504fa0a3c484472d930a20cc5244435886a0a4c13e8aec886b2bdc13c8b6887ff37bc0fe8e0080bf1cb402f42b380a228e20ddc1bb017e220c41e83ff04320acc217861303b209a421a89eb12de1a4c4e34435910606ec05f83ff04320acc2178613088610bc309855f139a10d241ec1bb017e220c14882b316e90ffe4c282b393ca0acc10c827d052a0a4c49b8269107a0ffc538c351226e02324e3ca71138e090478c83d31e2120f641e861f14eb3c6c11f8e6a8d63026c35847658b362fe43b285ba94e3380c1208df0947b09641208e5c945f32e470244359eca10d412c82690b62398a4e6c97905222df42148b8c886b3d941208f12885b25e4148842516f906ee2168a71017e220c2af855d145e29d421a861507d2261410a81bb139925c637e8970939b27342b1855d0e161c0c0ce8a3d21e641648a980c3227529d6517842d07d210542214a3b8c9e340c2a24a2f87d610b250dc6790a5928067188e40939b05f44e6826e927b38dc1e48e4c922f280448b82771279280613d828d14012626517828d12dd10b62168a71017e220c4c2842f042a184c4b289891489252658c8291129126262ae819d147525964b7829116d110b605f88830b2229c421684450c2610be50d896504f224f2216c349061a07e4217896f131225944c5819704f2135449e898d0c2610b2217c5ff052209ec5c78b69171a2bc438c84d5078a10bc30991f707462df43ee8097222526164c28833122d28f6309870b0e120f048638017147928ee3098a3a94e3220c537c295149b0a4c4ac45b38b663c1a524c29505262432522c4410789164e388864f0d41034e18e8a7d0432071454d830d0dfa09a406981931261034e33c8a9b0e3629cc1a483910f361e743c1874b05e2482c1508a8b068e0464092837f13362b4c0698ac70cce164a141c0ad124d07a60f482830536247251ec05314ea423c1374a3b8d260ee400b809f01f229d419b826e94730bf40f549e5947218844f24a399ef6188c7b24a25807a040a4edc9db07b60f1c6fc4a13832e26324fcc06b0286023a4fbc19d20d127d66fd83db1ec127ae191911f0ac615742c990fb0dd203d41bf86cb0cd5271e7bd89c71c0527a62f2892493cb187c7b149dd93da0a6c49249db9bfa0f2c7ab49cd866e01cc53a49c787a63d6a441c2c715711fe6189831914f11ac6036826e89670e9425945c58e360e0c30f88830bfe0a140c98a5f0722184c0eb879d0f2e2afc53e87c10a6619e43f685c5012e187c056840f0b320f4c2f987f50ff21d5c40186b10bd1270e18c8a8e8a83150485e87a0931b) (ReplayFast.packedGroup 6 0x18842a5860d010e006c25984cd216a176c30f827701e60c7408287b306fe125c327836d2025006e30386090e06117407a84bb098244ac00d83bc8027021c3df80ab0f7610940098609053217a43d987f9096616dc265840d041e0afc302440d8e32182443a88771522248c53c912b081a1f2a259ca95125a0a1452d4425863a109482340138e06117425d8013225617f40d48218884b466c10e42b58c92084c41940ab853217d415a819d05321eec2a580ab0f1e134c30640f98182485a055c299056a06743dd854b0c1a1e3c30485ff0f66194405580f90ff2109207cc5ff05321eec30487bf056a06742a5860d0f1e1ecc32880ab20a20c3418e8424815706742a586070c121c0c8d38547015603e2212c4b31522248c212809889671c6c30286790d4220743e687bd0ede0a142598a5a8f7b24a4259892c8df3063c1af8390813329445488a95013229e2306c92f1519150637285fa856b0a642fa82990f7a0ad426885e8856b0a642f482990f66270c3df87bb0f7a19445478541056a065c38c86090532181433c86a1103a1f8c2db85448c0b293c1428920856b1eec3038605010e1c0c079831d060e0ad40cb86090dfa083c31e85b7131a3fbc1a486250ddd0ad6335860d056a1be23e5c195085215123dfc29904ed1ef614c878e8f770a1c55c45418a061502107c6070c0a0a64043820f0f760a1443645db8bb6240a3ddc6070c0a0a64043820f22560a14437478f95262964142892a8c3f187c49a473b8e76264c1a78a648e770d7c1a589948df30ddc5748fe4846b048411a460d9112222c2ba45f593ba2a722edc997050a2642270c5d10be911862ed85b087db1fec1ad810f0f1d0b1e2e885f6850f185c14c8286857f065c23042998c26182c1638abf0a66021c44288870c221f2c3818931012e0fb414c8a9b14fa0e0c0c9845d159e03b42708adb062a0afc56b819d0a8e20d485a850d15ba266c5698367104e044457042bf9262064c15f846089c31c0c50844618e3a0c542658545081b12c43f043ed8c160b1c49887cb158e1eec4c286130c160b1c55f8097010e221444386110f96183437e85ff0e062b6c14c819d153629f4834831503261c6c33c841f081a2b3c26380ed09620fb43cd8add242229ca206c19d20d2107c1c1853321e6469c230863b07462b4c20787c30f7e1e7c37c83910d660d244218adc87db0e1c33b85330dfa17fc25887bd0e761fbc206810d09c20fb41088ad28f770b1c04387cb130a182c4988ad7032a184c15f8ac7157e025c44288870c2217fc3818adb0e3213442a287e10fba1eec20783a30532469c54d8a7d159e0c542584a2f802a0084047481986da265a3f9c7f3154a2aac2638aa2896703b425944b1903212c432591ea835f0c3c0d74a11864619743544a018aea12ee1cb8393097506b607d830b20f606b41cb86470ae91f2e30589c6853f0a7c09e44b18cf603b437e87030f961e0c25849fd85ca3dda4f9c2d31e4d210e2fb86ee9083210456c84c915a1210626a84cd15991fce3f984cd098a2b223f9cac109a62b42324c7f3106512c625891bf08920a84324445d88ba43ca107c843108215d2101c20f040527ae0ce854a93d32bb413d895681f31c0c1dc83bd21e6454c00c80f90926050407349dd92660a1453047c18f82249a4e6c31d03d924be5298285124917a62f4892e937b09ec57749858e0631f24b2c2791275021e043897112c925f6052818a8a7f193c38c853e92e309ec13c895892cb021c5478285124d021e04389650c1624ec1488aee92cb021c3058a548fbf03d436546f78a062af229fc53f0fc21f7c40c880f0d421bdc88245b78b6e249a4adc0710469108e5df8ba90ca22c9a04cc09901da108a4a8c6b302221b6c49bd179026d2476329894a9213193c3268a0a91bf0d945094423874a19ec211454186c21502419cdfd040e3902411c20703e2382a403cdff040e391a3f9c2051ee51fae10981fb040a3c223ebca891309145e28b916c8f832a3c1428a548edf2a441428a568c3f298c1428a9e8bd32a641428a5c8b8b0ccc11945518a5e15422dbc429155d09de2db85c50bd20a2c13b89368bd3248c13f891c8b8b16dc483890904f224322dbc5b7051a0a5c1408a508b6f16dc148827b13f9170e07d830a8b73149411383d30279165e1288eaa8aa30e1c3f94549a262150a15fc2bf12610a7e1098205053d14962dc829f853e14947be444b80922864225805a827b04f4517428f93ba0a3c419452585a60b9c795442f9c020b4470d442d86421a9a211d189081d101e12782551ccd0f168b085f8850f10bc143426d86461a9a043c087138d02ae00683bc810f0474043858f043202ac0ec826d0c26158c2b0855d0e161c2438192090bf2067488f883521f6143c06390f286570d7450942f58e3a45743d040ab823a021c2c7821903b2184c34980ab148a20f214fc5b91d81089e2e1896481570474043858d0e060b1c35289311536064c3098abf012e163c10c81d714fa07640e2821d061a17fc3818adb0e3619e4113841f01560e443cd879d0f061f0417a42278c260fac1e28aa88423143c27841af86be284a0a2d0231401047621782870c41034e1b489bc810f159404340ab869204745084087938e021c0a280ab035e1492055c087138e05142a489310156184c30f40ab8aee))))) (q (q (q (ReplayFast.packedGroup 6 0x1da461a439d8a721a121c2c58918e90d5e0e081fb18250cbe63d81d1199d03561ab80d4818f028c4c580c686271614189432d9d521a6475643138066097c4da42f1a0f62852175c31906c2193c1764283863e1aaa0ead12b0c5106de165812b134506d6018812b010905b653d8a8f062a2aea0b5c5c90bd905a64e58bd30a0e2f3a01bc00308ee30e4001857d006e330c0548039073a000c01b8cc3015205a43d687310072084c02e40379872081401b858b02ca0a0a0b4c5390a76011c02481b48227129c50c403782d6044c01b858d049e109c6b1416587ba000a01bc037022708ec6874037806e094463540379b9205b4173811302d2059403682eb1a5a00dc3b882b1064e075201bc2e7006e16243ac81b7040a30e2175c06d066607565db816a82db05a4649825103aa31aa0b5c2531b8d05a61278d62822702cc058811282cb18cc31881139a5a45246d340eb81d63b6c23c8ed281d7123c23d8fce81d3162c1ed828281ab0c4c15186790d6a1c4432787bd0ef2205441284e905d6164c34f86db0db200dc241857901d21e343fd832f065a05ac08985c9048e0e1430c80d50e7a200c2f540e98c9e1ad438882a306261ef441286d90db619e440a869f0af21de4274859305d600dc068816902ca209c3c182f10da207dc2cd80e902da03ac1c285ff0c321eec5088b8d0bc618a2508c19d02051eee241850709aa03543dd85ba82cb0c4c15181648f7b1dfc3c487bc8ccb046c0cd851102b91976332865d0ae92806895862a823f048c08f49e5883e0f924eec0f5229d270e09286c30685047e08f8024936f463c1c849b5994a42521fec125230501d603a83fc9337159c2fb49978b9242824cac49322311f463e287d08d031a04879422584aa0ca41328224932311d4240498d8b162baa17ac19705e91be637c8b9908522e5203bc077188d193602a864c923b41240f6464d8b5a0ef222fc39708be44ea2efc3390bbd18e6305906f0c7209c2211c4230c9a2c843278ba68c9b193448e498b8c8618fc38749899896418c4c2c09b04e518e604d82368c6f18e431b870e92ff1afc1a349718cfe19f42ba495da28619f432d86a692830c84849493b8d021a9249bc439219924d620f862a9263198c352492f8dd6056a496c65b0d4924ae2d4870e925343bc0ad46a18d4239121dcc83904ea184c1dc488781c203741c6913b0316045c8c645b3910e123c2d943e389460f8c24d4923863a414a3bbc77719d121ee57e8a72907b18ec23141bb907a06ec14e8291158d20f643d895c8bcb20f449285e5155124864c5829115b521ee4bf8293125506ee54981bb170521e63c38a69151a0d8455647878f0e2c4c1b28b268f0f0d741b58b6a85e721e443d8024854b1574152429b923e29cc14d89e682cb059c0b2878682d31e6c3cb87830f1205a417949038df61a92478c0db00051d36015874c90db162c43642118d7a084241ac19d10691d06017874088a300b422845178d7a145a408c37323b916062c08810918b0c3c67a44ab8a5e12aa2dbc7bf0b6d20c674483c91d09207646288311776130c5d8440d881a2072418c8c509a220c2462cba5174e132c5d148b78bb20fda445cef7090e11c477d42c18b160b02444cb6d06c6272a443d03908f63c1a442c03b24451fe644287f91e2e093473348859f623a941228f748c2b169420a861490ef0f746ed482387ba0f2c81447eb9d263d241228f9e87ff1fac41183fe87570eac2c5803b235921d62388f6e90df02cc23d90da90db160c2be8f7a844708041114843908637ac23c8dec9087123c23d8e3c800300044da48338c621962418c4c7175920765188a2d099628aa206c40d099a135452043d5903a38a41ea8e24903b0f741eb90068ff3091c8ba47ef88e2121471e405fa19200bc02f47e189f62f323eec4791df11f2e6f183cb1d3508d689782351ed51efe1c983e88f23033424f46dd926e1b7225fc4bf0a4d117622e8a008f171c6451d42c38e32132c47882c28f0f1e2c3684385870a19e418982a310621e1c3c887bd8da205a60b4832e86f70dec2c9478b8f161e021aac35506ae26fa3ddc7430ffd17a62fa85e885fb087417e82188f6b0b8477a4545832e15123b7c3af0e5d16463b7859112cd1dbe3b78319062a25023b7d1db12951be62f3896a8d430f2c813464981861262310c6d706e1108646b84211191187e1518b4e8c0b1c6c1c845f587b20f6c71445e9a01e0f7471343b98b4a0ee22edc34b06be0d844db44c1898212ee25d85db099622fa260c4c111f9176e26a84ba8b6f43ec2d283e8898323cc26488c4897723bc26688c08843108445d4133831e0d7c37c91af026512ce45b885106be223a258c06b00d2062a147c28f13110296006800f0149013e02783bc884b021c0df440d948e13245214013881a10940098291052625e2212c01313ca2dd4206c60b002610342128291127510963058aee881b25c4009408f827e023a15fc39709310a661ee8de0850f1ed47a2823d1e25083e107893f05222bca107c27b04f2259a055c087058d026654391028027004c4c287be80371b9c3374013853217d405582870532021c2ff8013033a20d485a9069083e1884304854b00361834259861f0bb6133438882bf01321814107818f06ce0c54258879b104d0afe14c8013033a0a1c05588350a8e) (q (ReplayFast.packedGroup 6 0x25ec4b984d112ed0a2636f86e10945099634191fc84c33d241288e9284bf0684066907a84970b6c24381b6848f196c3308574820b06644438104817f473c49080bf051108e63ca8487090a3bb2114c36d16b1089626884c31485088690c86ac8417452c32c41dd84ea41bc04384e08373175c0dc41cf92c6132c4af41cd8d9e022a0e5c0130c5507264f78a8f052e249a0e1cf3b0d2e3cfa0dccbb7046601c413a41b78b1615b20dac5d70879068634685c282d70f7432b876882630124390871f08a62862061c2f1227902ee18e8d4c816301dc89283f8815f02ec3a8408585a20b8c1738ece8107020c16782e11f8d020e77682c91db5018e0eb827480531a0c4a040098bea0512002d0750bb60d544d94001800a323c004807b000236f40bb817f00c235740ac80290256349c91c91b11b82127c77b82e5135100a60008dbd001201ec00280611aba33e46858329005101861c4817702fe0dd4497837680530014647800900f60e240bb817f1aba05640db4005800236f46c08004801300046de8005193a319a002c0050012319c0149214801300046de800519f2342c00486e7197a00ec0e08389048a0de40938777131900160048cbd000a349c01d858b000236f41c4838d1aba0b24058825b010606e43b087370f56018c68585d70472003c030801f103611b40da8085191e049c07340638592096c0dc87590ee2417403183290456236487685571b46362c158863b092213940578468816302c465e80051a4e35740008dbd0012163401d858b071a319c90a91df1a160ca412188d91b4618ec24a866e816332f40028d271aba0b24004803b0b1600046de838d0d8e1b940418c67242a477c40f8d0b0ebe0ca4121879311b20dc46d181270186125482240839b6a32f40028d270592002401d858b0e0205fc12d81b913221d543b08da3191e1cdc3f4813109e2494c68540099b8232f40028d2705a200046de81c107120e3490a800918ce477c685802908fa3572014c38919a900260008dbd071200a42448db5010600246ae4083805211e46d180c308da0014693803b000236f41c4838d04b60e143ac876120ba1cdc0418d0b0bae08e40078061180a039a041c225038100a60028d2705a200046de8cf91a160914240400982aa3392002d1b11b4648e46e0822107120e2c1c691cb05720adc647856f003e08e44108d0a80030e241c580051b8200046688d26800300146e080290162002482e87590002342c2c1803b048e020c0dc4009805200146e08009016345ac65e40098052000468585830076091c90a808303721d7c3c98009024e05440a98d5d1b6a0ca431040098002342c12385830076020c0dc875d100600a490a803d000a370400487c9228a362a004c2470d8e00246ae83290dae23648768db51b46362c27287e8810700a490a80011a16091c01d858307120b246ae815106f233f43638997209500a60008d0b0b92160c0e08c67006a09340318029197a020c0938ce90e661cdc82e876116ba07740d081b8810700046858c67005232f40418d5d00c6093401a85c90b0607041c4816b20ba2d740ee81a10162459a0d0c1a105520a9c3ab81cd0e3d05ae1c4880102d602c636383788107092c164905d0eb24252014cc67006a000468580051b82160c0418127005235740959219191d00a612681c107120de4363816b00522002041c24d038233a43998029a0ba09940ee4001800200d466c8c66800300046ae838d071249446c580051b82160c90a8cd918ce00a465e915703de070461a8db9008e029c1ee83088053019413085c7059242548b387590ec21ebc39b83f5010a136c1ad87e911b2368a000c38d071249446c580051b82160c0e081a107163364633803500ca000464780b1005200243748db5025a122c4d089b11036072489f4029800a37041c6838924a23364000817702fe056c374837680130e241bc40019b1600146e0870102fe2a5c2788db50fd2368c26e8475000100162c181c1034230241c48381071a00142368479091e12246d18c8f1b6a46c40618d270c66070c0e78cbd00760024685925119b2362c63385c700ca0c4c84a825f22ce1d643b086c90d9a1ebc3ab873707e6168c2d0859d0106025c0144009839e32f401d800508da123c64784891b6a11e46d180c32362349c0e186330b0607040d085c9048e06e43ac905d0ee21d5c0e5820b0012099411441cb8382072c0ee8426839f001423c8da3091e323c06184891b6a11b40e78427a42e319a0e7c005091e323c2448db508f2368c061846d0e72357436991b11a4e160c13081cf1b16494c685816b168e092a0e7c005091e323c2448db508f2368c061846d0e72357413085e32362349c0e186330b8e16020e1c2d1059a120c65e40058b060e241c5838d000a342c9288d8b0b8e3364633803521e201943d187ad0e86070c64781cf05a60b946938d5d057215bc2e241cf8b8e07040e78d27236230fa0e7c771034218cc05887570e3e073c10541c38382068464a8d270c661d5c2cd8db8800b485400284271b4500168d88d270c6617242c181c103420e2423b8cbd0af2319c6dc859b0386156c3d187750742001466a8d5c8af3030c8d88d27106e43a46da83290926120e39c8d5c88ef0e241c5824709020b9c1688c8f2396349a213c6311b7207042cd81c30f46) (ReplayFast.packedGroup 6 0x398417182e11d3a125c72940899cca0b8c1708e9f092e3952032c3970112129c0328e6481130e4c730806587560d8c45c4035899211b40a7812b006a01940578393072a0e5c7a984a71ebd01961ca839700ca129c7af8ef305c6125c817406587260e547a98eef05c6125c80e40358256132423683930112129c01a849705d23ada01ac4a708da01941c9803507361e8c3d487af10120fd42a7855702523d7412d85eb110904a686b836d0ca90226264846d07260e5c1758497011240847aa82e3015f096c1d5408980ca04ac09484c903220e5c25680af06da0dbc01a83ab07363dbc3d190d70f5e0222057c0650a620e5c01a839b0f461ea43d7880907ea0fc42a785570ab20e9c20586550e3e36c405742eb82560e5c75d82e984b617ac1d5414f8992064423684f507260e5c0a78065006a0e6c3d187a90f5e1f1440483f51fe20fc42a785570b9617341748ffd080643dc32a900b11ba198c47042e9832214c423684f5094e12a422c8d51016602dc09b8ee10e8a125c3f690030e2a1952132c393072e3a3c2538e90845714bc0b787510fe21f54271403389b6049c25e84f50a4e00cc46b414f87260e541cb8ffb094e4012019c11107260e5c0c888d111ba132433188bb093e22e4068871d11220d7c4f28548803b12f430888cd0ae6158c00e86910066449c374866880670554429889100660072087c205246900ce0aa80d1069213d445c83190e36063c1c8879b0f3a1df43a582eb027615c42658265045623ea00ec891069213d41ca839700660c340a780d102aa22e400e832110be043c3ce874b226604ec45983fd11f1043e3d0894d11fa20d4480401d82aa22e4068830d069213d42b9801d0ad619c4087832303d60bcc43588570ae21d243be83a105d115c61ca8397226604ec45783fd11d90bce00e856b03d6188417991bf0742218a179c01d0ad607ac45c834909ea1e143bf874b0f2e1e8413282f30276212c1d0c20503e2381a132c34909ea20d4289885b11ee04ee0c78111026d043e1a488f310be229c310818f237e1e143a5813b026e0944087414f80660c342b98563224e1ba4334814f22720994179c349117208ac47688fb114646fc3bf87970f42253447b851b10b109964488033224e192c37485730ac619a40a79139061a0d2445c82f3064e23d413291be864f13d48388245105620bc3c1879f237e2534477851b10ad0bce27a88a920e20914452882f0a361e7c4a6884e84cb13d43c0880f11c2091635987170db508ae1ca839707fa14541bc414fa24e15cc2b186e90cd2008c2e84033912218442b98023072a0e5c0a7863305760af41fe803311e60994341822b0ada0674293422b892e1aa2019c57300460af419983270726091437482f3074208ac2b8863b00663a1416d8e528c770e4c1ca8eef05b63f9a2b8cf9305b63b2a115c393072a3adc7a98f111cc200e403285cf047e08ac3b587ab13b60e6a1d0c5630ae20e5c253863b0742399478a90e90bf63db21d0c395072e0b6c72a8ef300663b32122c57300460af41998327072a0e5c32c8245094e40bc74f8f6f00663eba122c393072a407474e8f5d1f5200ce03280330b1609142e78661074119661c983950cb2196c2c482dd1fce3a147c98065103609142e786618fca1e8a32dc393072a3d4c7888e610b0e206c3d1905d047e43b232cc5630ae20e5c253863b05ba399478a90e91a2e3db231dc395072e3fb479b8e871f2a019412285cf04560f1c3b387528c6722441c9839711a218ec31084970cae0b74319465787260e5c7e784a71f99053e44885730ac605540a7851b0a2a147c89386690c96195c31d88f511de23b42b688a111720c3c83846578ae6008c2b682ba8c770e4c1cb86190c420b6c319cfb9094e3eea310c393072e3c942538f228c330e4c1cb8ed3094e3b42308c46d004600541cb86110e6a222a308c46d0ae6158c3e345ff83021c3a179c49705e50cfe08c833e853b0a7445c45f581c6126a270c2e305c23bfa25fc4e1097d17b62b98563216a19ba2f5c35f1171174619082ba85e7008c00a8734804322e42e887bf00460074010801505e60a4442245db8ac600542fe45d187260512141c6830505172618e82ba8b8f22e4149887c8b8b1bec35445a39dfe11ec81a44e38952138a2c2c393072a161220cc393072a182421c8418810b168c2e2886081070214041410f872a0e5c088810f11020ff443945c591fe13ec47d45c3872a0e5c63845a38b46140428388f68b47216c27c88588b073a9c0538e488a2314442c142bf8cc60afa2d0c61307260e54051841c8b3b40cc23c903a897b0e4c1cb84bc8b270e5c26784d3098a23f434088ee8b0b182420c4583823613b22c0c0a320c115e61718f2683ab15742b481d48adb0c848ad455b880e3d221c0c381122913960cc91e489c30d9c00244bf800a176c58844959fde3d9c16a900889233bac7a782e72035120e24182e30105120e2418ec5059a3ac2241c2cb05ca3cba240c6e10e1d11f625f852888ef16341584469931611a2229ca1d050a27fa21ec6e30e4d109e0c884fb0a910fe6283819121ed0fce27386c4870b17442e9870e87030a445114371896225f2194c58b241906b61da868d03590c4e77f8ebd05a23b52178c9ef0522287a158c6110aea175c13942a992ce24641458932854f))) (q (ReplayFast.packedGroup 6 0x540484025802a009218bc0150ae90bce8b786288163418c05888b713090bae836837883ff070466281ff19510ba60bf85fe85870d242414061993a018215fc5e70df10a7638e8544850733f41ab40638c16018a137c67d1259099600a814f227509161e9844a834f0d2c1aa4191a24a09ba08dc11b033247420abc30b0649053e0d381a907fe0864434414d9cbe08fc787413b8476094473b4139a02a3d2c1688fc2826f1af437841299232244c2658914821b189431b40e7a25a11ba05cc17502fa14741b9815c815f166c4d64039807202ba059c039016602be392839e81133bdc44585a2810b0d6c58e406580ca0d841af89de80cb2cdc1b389a8806b0f2c1e48e2880631bf4378402387ba3e9a00ec651003900860098628803b065c18c82c2802b008425e801d072e02e40188035223e216c00a84990936043432580d1112e23fc1b68023010a23dc032874b105a091445c4065822204dc0c68848804700c400e8035223e005408688ff0172216c44b836d072e126c06884990c9615cc011839507fa13ac45882bd2272229415187fb0f1a1df4274830d21e90056018801d223e239c05c8023002a039a01ac0af0f7e1302018c089017200742b98563072e14f426184cb006223a4260885f0932126c068894b0cd2170c47c85eb02220e4c45c871d006900c604484c9017200c43df8850806302242618065006222e41af8899021a224a032c065003a0e5c09484990c96126c068813b0272238209dc4fb03221c544a84139821a04a61c88088821b007415f4065832204a4032810c82530224261853d003a0e541cb849911ca0ff42e184eb115a0d3c2e283211172224c907889e821b0224261801d021a170c33188e4821b0224264801d0ae6158c1cb866f0936234c08685070f7e231a086c0d10c960e541cb83fd09da13ac4f1810d0d5e44e41f787450e961e2441686db113222d48e688a8811302e400e8395072e215c04488e30932126c32580d1112a02bc47781910252198c47a85070e2a0db44a888ed07fa22bc4f183ed22720a8c45041298172215c04488e3015e23bc0c88397003a126c44a80d1093215cc2b188f30cd2130438c85c311da044427d81290a920da443f412987262792057c01d223d022600e80af0111039e073801d072e410a05cc0b9003a44dc09487bf027504a600e913705e602e400e913704c902e600e83970be9022688f88ee803b12f409487bf09761304468801d0ae6008c1c981391182164c473889711720ba40ab8153029a147c28a9127114a0aec47f832711ee192c187814f011202e41e382cf1e8104e614e8129097a1efc26088d10986132445e88b902720bac20f8585084104e64478139062e0a0c43342eb89ea22e438e81970a861f9c3cf888f05ea4844259851f118d0a7625e87bf11a20bac26488c3053a2112175c8d7025300742b98563072e0ba40a9851b22c204a446642e9945e00720a6c153029a15b2115c1992242056209cc88f061e226a05cc563002a2d5c1918393072e3edc7ed8fdf0272136425380b90c6a1f4422b413b91c6164c45f4139878e0f6c711401d8bb6007204ac323020d00c61b388b8803b007417488d709921efc45d401d803a27ac2e388da803b0ba400e88bb098a00c428c88cc80630a8445d84cd09ea0bac28d850d10a6237446988e1227227dc44e841f108e03b41c386b30222063401888c90b42106444688db0c020254389822a8063063433d80ed070e1acc08884c50a62025c1d284ab0e9e1ca43ce882d0f9e1f0c3a284b5081e02e431a86f511720d9c4a68245027642bc09c803111890bae45d84c5119904a6337888a815f133c3df88be80cb1c7445c401d897a0074468403388e2402a00ec033097a0074094839b00ca214c28f88e080cb00cc00e84bd02520e84057801d006612f4094839b07421b1c23682eb11ba019444843a18736214c27a81990a2a038c46b88d3224e056438a86b30c96046436d88ab239220921cdc8d70723130c466434f91fe130c47540658ae6008c03282bb01c606642b640658c42019417184970cad0c9e47f889706c222e2175c5730ac61a4426588e701c60baa179c59309861efc46042658726239c26483e9117904a6094826522c22154262819d10a2152c41f829d10b90996470812910a622e446682650a2217b444883612099099632988908253146c42940af91720d84426403380660ba42638129119a00cc174801d04ca0c9c34885190a1a02bc179432780660ba426588d685e715cc2b182eb8cd2449a174c4bd11a100ce25e88d1006604a645c835f06c621c2032c61905c21882019c033097a007413280650a32143446e88e111a604a432584971122067445c856d113a053e187832681130e4c1cb80888253143428c8397093e02be06888b911a6044447086b309ea063c38b86dd04b221f2032c12700ca2332044cee1094e3b92032c023002a0e5c23680888067049c25e801d004600541cb803311a201944668089890e11c40738ee480cb049c1ca8397011222e41a78065115902260938395072e130c45c834f116201961fe8522806b27942134033897a13d41ca8397006600d447788ed03220ff428988af11ea1ad43fd871506b60fb43c480d1104a449c32586da806b00cc236801d07260e5c46b84c9006a09940328089094e) (q (ReplayFast.packedGroup 6 0x28dc031801b097a2744373836901b20d148ef8c5a80370a4c0c4806301c613d40bc818109b6006c5f491df02bd045629b85391b96045407b85370a7635dc29a8029156e12f44e886e706d232140978d56822b03dc31e853500522adc27a81790302057408a90de826732dc26e8cba822b14d438286ab064605ac5b940f78a6e13d429c80f7097a136c08a81331b96038c24e413381c612b208ac179030232746c0815a81ef14d401480f716e60c3429a870506321a9c5f240f78a6a00a429b8bdb0dfe13d4378811506922adc149818902de059c07b837316e62d6c0ab86b70f2e1e248bb833115f2087c89a40f78a6a00a429c8bd702de03b45a7853717b61bfc27a86f1022a0a4c2f885ef0a7635dc46a8ab713a203dc51b81bf036232dc65584dd064232ec5b98be522921c6c0e880d9026503de0c481870e0a018c18e880501ee077c1ba83071f7a0c5a0b7c535005214dc5ed86ff09ea1bc408a834902de2dca08ac111022a27441b98b5a82df05bc0c9897682df0e0c29a853b178e2adc29581570f3a05bc04b897682d70a2c51b41578a6a1c143028be5051609b451b40d98a6a02044bb40b19abe32fc1718dc2805300a427d80d902ae06941498709031214dc29d84831332263c30189a1096a02c417982750362071465b8409036503660148157034a0a4c0c3817921fe1c240c485350a6e120c25e819f139e26e41be86030fb22684265806304ea26c40e2831523ea1e143f187cd053a10148be40298526185c27a8537004e131401484e902d607bc28083c30006011428281f701b215fc2dd87fd0f561d4a06cc4f5004e01fc06c8c9d054e138a0fbc6ff0a6e14ec6be83f723661bb20b5c53709d2009c27a853b02d607dc15384e3197635f42f0874708ea332c6518c4d049a2ac2153c5390a6e373c8a4883d065d07de0bc818121c604d40ad416b82d613dc55a81b1146905ae55881b11465055e29b84fd09ea12ec26284e902ae1a440b590b90a6e14ec3a3829309ea1bfc29a8dcf02a2137c37986f1150a17c44788811038a11320b5c003008a1bfc0bc818102b6036406881350dda002c4788c4d03ee05ac607415785261c2431485350a7213f40ab8003054e060427a84bb0a6e131414986ff02f214ec6bb85f1037e036418786f102ba374c47884c909c607dc20640d982f206040ad80d901a2002a187c4bb02a242e20abc2a70a6e13f427a84bb098a00a41e190b90dfe061c38280d1061e002c37686f311e20dcc0a881c513c6055c62c42a7897600a428284bb005213f427a8537098a14041e1818109d205e4153830f02b6057488e8d59193a0dcc373831d056e12b2187c6ff01a2002c1cc922b01b10a9e27a8293097600a427e8537098a14042868003078607bc30b86ff030e14d40bc87050dda1bcc4788349038a20141878a13054e040c068857d02a2002c60782850ec9143638489348a0314d429d8505057e1402282c1ef0d220c8c0018c23008a05aa280c5350a7610fc29a85391862366c1ed881c861f0d2429c853716de2dc458a830f16ee2d041b987190cee15445a844fd897613ee0c386ca89831c9c0f5430f96e213e45bc4029861a1c1429b84c109d213ec27b8b6d06320c3c5e88029169513ee18687050a6e2dc418c830f17be2d34014c6a7005213b60e288f089d32cac27b8b2889bf14dc6ab8ae51ab51306186818702f2469225dc1a5004e12f41be89d5097626e418c84b4897706941498999137212ec1ae84b489770e0c0cf8027097a0df44ea86770e32132c29b89cf0e1214ac29d8a130f42107c3cb86270fda35dc26f8d8c86fb1c1449841a585261c1429b8127097613ec0d2802716e20df44988bde86fb14dc2658b2b0a6e2ad43848319126a0caa149c53709820df427d829289b714d429b84c517b62f9c27e8bce8983136c26044e38a6e32ec5728cb689b742e4071837d037614dc27b829397ba2ad41498b708993373c6d285370a76486457284751b1a2ac46be85e10e8e1fe21bec53517c62dcc29a837c898b131428184f717c113165e984f9179913064cc89d3052626e225ec5350a6e12f45f38bdb0a02274225ec4bb13ae13e44e744bb89f6141c5f044b58a6a14dc3ed44b39b660b9c65d44ad83a2326c63d82d1190507460e88d39059e333a013c537004e12ae25585050fc112ae4e784f7139512a62b785610bed120e29a85370a762f145e384fb139104be29a853717b6274426e812f1ab511de0238049009511be0068d3688b315ec2bf8cce804f14d44e88535004e2f3a0ffc3890a6a1afc1bd40c78c2614ec1c680c683e707cc0ff444da3b200a482a40a1813a02841bc420b8b1600ec23c820a88971ea43d288090e46415a210c609086e18aa20cc44d1019006e2c6801a881f2c8c59284c31641102e029861c880704948c943fd838a23c42d343f59ea20b4c79043f18142009208dc291121d023e28a811a80d701ac04743ef8e061a9a1f6c5c10a9a16fa015c02b00b90dee2d2892a820b0c641bd9210802b005408242b1802a0ac21d3c01508ed091e00a824683ab00540ea43a5802a47121d0c0150cb9047e00a811e873700545004397802a25721cac01512e10e4e00a8886872300548c64379802a475a1adc01521750d5e00a883a86ab00548a1434f802a42721a5c01520f90c9e00a90d08123) (ReplayFast.packedGroup 6 0x1f48bf419780a2013402e418b8af6123c4ec4189819a191c5a44187836e121c808413fa036124424781b6817b02f409f805c830335ac1688d1882f305e423a84891df505e63ee8f0282df0c44502894b062a281a001c003081505ae001837a821b000c086416780060dc20b2c0030709056e001846882af000c27241558006120200ac003002904d600185548267000c1c9412f800612c208ac0031315044e0018636821f000c48e40bd800602f2085c0030b2903e6001881281ef000c32040db8006479206cc00306b50346001919c816f000c84840b580061aea058c003069d02be00185a68153000c193407f8006419a031c0030e1d0176001818a80b3056c51f404b8a3e128a022c00308160ef2014c36705e9006e59284cb1645002e318820a8007006c0148003188630dc2278cbf00160f941d1810b03ea0b02001cc43186e113c65f80030b16002c29a853b008a0834228875b0e46115201bc72313f500a624685350a760afc6cd401b80fe02bc00d8c45009614d429c802901a22072014c44f182a002c34880030052011401d91988037061c0bc81030c96012c00d803716c230cc318847300b202bc2278c150076017202cc01b006e2d8461984730169012e2278c150016006c01b846d01521624057803b1c3e1ea4404805916c230cc41981870d96012a02cc64b015e304424f844900c60162054c01b006e311424b8c11015e113c60a858b003600dc62285091866002c4374029889e000c01488f080ff01fc05880a9016e0346227800b003600dc0c385350a7205e429b894b020603445b080d9016a1b2c24b8ccf1b6603e41d583a3094e0f9459c8b3b1356093c20f87190222109a06cc00b0a6a14e426884c7167502de00580a9021e252a05ac00b0a6a14e459a84cb166102a6348807f089e002c0c381790e0a000c352804501b600a405a915f015102d60169198816301fc00d8037030e05e438280d9016a02dc05886a481b3002c29a853908da103a05bc00b0a6a14e45918b250996252a05ac00b164101fe1f0800280c7161c3d8402b8e6200aa02ec00b21ae3112005c18702f20b1400540598a7214dc6108dcb1865012e00d9213006d002e05a806300ba02dc236804b025e002c6678cbb182a161c017839f0f461eb43d487210f8a1cc43e980f700b1002e0c38179020604bc23680d100ba002c1a480d9026600ec2c5839f0f461ea439087d300fe36cc1768c45094e044c26c877b0092135c38c8817075a167c34f407f88da162c01d812f073e1ea43e9807f18661364087c697000501fe236858b00760e7c3d68731021d012e05b846d016a017403f80af009603e662290870f7102be1ec800280971624236803b073e1e9439180af210e012c00140af8a16000c34b80ae80ff02d402e85390a76333c6598c15036600bc89e874107b6011c3d6873100fd02de005801b006e061c0bc8bfd020502d6005801b006e14d429b8cbf016a32440aa8523186e11b405b810b02ca421a05bc46d186e00b40978e1f0f5a1cc491a820d000502d602e8dc305ce32fa02ec00b003600dc5e590b88017017422780d9003600dc05a8c27182a30841708c11092e030490b800b181d02d602e801b006e02dc05a80d9003600dc08a8135001642e469480f918d104d61708d5e822b113c65f40b780ba02dc90e80a8816f02dc00183e100ba23c4100804501b215fc85c80d102ce0e6408a85bd0fea1ffc3b9876310162034177825d08c904561f0820108ee2f0c06c85350a72039c18e90550832097469a40b780ba006c01b80b5892e42e2058c49702050176227811500ba333c6b68dc3049e3114058847107b60ca2058c05d089e0814667405d8162357c0588c2707b61d043d68731089e32bc01685390a76017466f913d021e355202ec02d008e07d402e40b185c6113c08a8063016230543a087a90fa61eb439887a30f8a1c841ed802f08f205ac02ccc030c62006c29581b302ae012426c84570752135c02c8695016a02dc04b8429032a43642a14115889e018c65d8db305c6356a031c01b006e11242848b6100c5036606c82cd05960b240548c9b026a333a054c01b006e14d429b80a92172002c24b86d51899036690e82a101b2045485c416b838a011c03fc07f00b9045600d803717960a840b582d11b86006c01b815502de2f2c08a416f803600dc29a85371781045600180451baa094c08a83e1101a465c2f9416b826a32fc00d8037179604d4667800308b2305410980450d2e0f842de87fd0f561d0206cc16701b202a46574167990a006c01b84970a6a14dc00586d518b5056e1128a4682af32ec25381b282670c345e1412f878e0f2c61b40d981b235b41648d38822b31141688c2081ef129c85640d985a20b8c68d407f80fe30540f88c1880ff07ec1028c9e80c714dc29c84ad1b9612cc6464029840e080460a4027832e132c33b8104803714d40148b2d003601fc149401b805203dc2c6801b004e045429a80d900c62d3a08ac6ff03022044631834681b3061c38284ed0615018e29a8ab716b60d4c1518cf11a35009e00d80f70a6a00a446a8ab705261c3437f818703021c1401384bd13a2197c373835506d2346c1a183fd16b60c2c30f401b81ee14dc29d8d770a6a00a45ed8ab705261bfc0c485390302372c31e81151b02278c82a81330362)))) (q (q (ReplayFast.packedGroup 6 0x39a40a7802d133e05340568dd70106084c2eb838d0bca185c1788e6d03a2156a041c3c304aa098c041806d1cb5020e2be83c3042609542eb838d04ce09a40418e610166185c17889fb1cda1ff405b87ab022a20a423c8e64816701242cc802f0afa084c2fb84a90b1a39b405b85bb052a0794122846d091e11e425280b2816f00bc3fa87fd0e421eac50c88290316129423684790167393c2338e6481070f0c1c685ad1cce020c30b82f103a239b2041c5f901061b1c0598e6c81070e3404140ad806a017c12a8e691cc6068c01a805f04aa39a47318623005a375c05683eb22aa25ba041c113074d017e01a820f006a397c6fb8f4d0afa029c109805e80a345542fb4035849e00d41299017142e00d4129824f00a23e24016901704c638ac036c131052a088a028c253049e00d480b8a1704a6093c01a82511d2e08ec7d1802d04ce405c103838d011a35640288eeb00da020c0c3406d827e3baa028c06d016e051c02880d881070b6c1678fe3079a3f12027c11b00770a2c1468956806b00ec0f881b5027600b414782a7011a356406b803d0bae41bc0be817502ba06dc8e1824f01060f0c01a843f05de1474393804e836f16342a04083a0de05f48e1824f03ce0b7c21f860b02fa03442eb814f036e0a8404182bb0bf60c5c34580f88543182c0be80d1071a1574150833b00c60aec34690c707d10bc62c6810d0bf50a9e12785e9054d0bbe80083dd1c450a9e01d81f1027606d4016860b0bae0e340a782a70bf603e42d5831701ee204404642a78b1a04ec2b0803b005a093c0f881e70c160e346ac80d7007a0a9c0da42df8876066c0ae851b04722d9c148896c854f0a8419d806306060aea150c083036d0a3e0169155027509ee0cc905884c33f941738edc84970bc448841f1849e09441258e7103e200b409d82631d2a15fc13d8ddd07c2098213dc6170eca3772125c24f04a23a54016813b04f6455409d85f1005a182c128824f071a053c6ee824b07860f4c7478287907216b42a9827f873a0d52125c24f04a237740a7802d071a00ec2eb813b021a093c1288e990276185c125410d8be2043436f827e8497081c125427b849e094474a8207007604ec30b85d71bba0f742fd858d04963a6208dc11b1439092e13081d18e821a5c0e887a4841b083480441e7840e0814714413b849e00b409d81e72386110410c83d5051d02a61ca80a883cf079c01d81b5005a271c0eb85f9011a356440884a90575079e12782511d2a04ec16f85e4827704ec01d81b50bf2271c254808d1ab2204410e8b49043106de11c81b68277093c1288e95040e0f0c01d85d70bf217dc363858d1d32377413080b38d2e12142258740807708ec127802d224a02cc09d90b30c9a3e643db86170076081c2cc83c903cd04ee127823b016600b48928441050e0a9c2f240b38786093c09d802d04763e84103827b0c1642cc367808d0116049c01e8ec91f3e092c7c8857f090e02cc4328f9d03123e3a13dc24f027600b489283eb0bf2110c8b0808c80cf0bec100402d805a019c4cf82a1047a095c13d8f1a857f07b4087811923cd0a860168067133e3d3c1208f0f04f71184119c6290239079e2be89c4829b053411e82551cb9019e0338279005a079c8ef820f047a3c641ee8df0841f0afc7a641e7805a079c107825507ba375a107c02d057d079e7a682551cd1068e1ef855a8263011c2cd8213005e15f413d406780ce08f401682a1029e09dc1f582190262477c78c83e9038a070408e8625086e09dc2d68d4d227a3c5c18f82ff20f6083c0b281150d2e0c5c2c68f1c826309dc150802d00ce08f412a83eb04320474312861703de0f0c0a78e691cba375c88585d700e608cc06881311cc215f420089fa826309dc2d68d4d1cce0c5c18f858d041e1a5c7364067805a0bbc8ef8f0f03463d341e18277023a07bc30b83eb086e35640f38f430b9e019c6fb821905e63d042cc8049005e15f44fd87f50ffa1c843ab87ab075a18bc0988829094a3d1c236911485e70474312843704ee00b465682a1029e01542d68d4d07823d2418f907b041e045434b835523aa3d42177c02d1cbe37dc05382a392ca2562016c2ef005a094c12782a3202e285c13c42a38476093c8ef82a31f410bbe1278251005a3a5416f827884f71d942dd827b12e900b613b82ef0432047401691df08c218a2016c11d0c2e09dc0f783c30476093c7d08e0f0afe00b417a82f31f310bd6046827712463532177c24f04a23a546ee802d04ee08642bf81ef0786047430b82ef1d1e0bce3fb89fa85df093c09d825304a23a5c88580730bae08cc1f5811d0c4a034413b82a1029e16b46a6831704c20c7c2c6820f0d2e3a62176c2f71a990b7e1ec826085970f6c80842c585be3d42160c6991d310a8e11d82a304f327a4148827912710afe1ee8df6854f0f5c70742a387ba383a150c21d04ed0a4e05781ec825f04bc045427f815e0c5a130c40704c109b68d381f484bb0a4414a8b18849b01e401242258e0213c200dc01b1295087e49c895704fe243a106c2e71dc5082e1739012840303dc15d41fb85c60b247e740978222025c03e401b803613542668b3a83ef0c4c17382cf1fa507d64208aab154a132c55341d18e460fb20d9c38b01e601720d2c76d0681067e07a801481db020c1fa8eb480fb14cc1c384cd01da) (q (ReplayFast.packedGroup 6 0xac05f90e3008d010601a802f22a100d605f802f000e00ac8718040805f001c8b7802b805e00d40158041008f021c094404184ae09546f283dd1d5100be020802f04f100d602080070b1e17f4007910b005600bc01a804701560f7413c4039805e10d201ac041000e163c2fe800f22163604015802f047a09546ec8e7d1ca20f740698215007200d2020c04100ce4542020c067005601040178129010e1792033c00700ce020c6c080d9000e163c2fe800f00ce086c0ed80830c1602ca041c067000e163c2fe821b03b60034020802f017e00241de8c532249019e003858f0bfa00441c6821500ce001c10a91c30b1e17f40068041005e02fc00483d50d260ef42228271037207fc15240418082008412a825700560104754802b0082095c12a802f1bca0f742f24041800e020c12a823d005600bc10d80410172036c892864d0b69036e2c785fd0c16086c0ed800f016736040a785d7176e02cc18b40b98082182c04180070b1e17f410d81db001e3604017814f0f0e0d5405c80d9a30244d205ccbb7016705c406840418106086c0ed8255005602fc06d80b300820e3c48283691285020e12a82570056001c10a80831d5202e41ee8de48107001c10a838d0b1e17f4008808300cf182c859906f0bae06e40be85fb00ce03e2041c0070b1e17f4006821504aa08f4015802f017e03648e186930b6a09ac04140d9800e163c10a8c5304e102fe01785e481573a5411f8fa080a31c2c314403f80a20b2c1ee803e804702ac0118e1081570f241e58e12813317ec35c8316810f0b2c12c83dd1d2901b61ca86a680bf0a64751404190ee3a22017c007005e438c0df858f013100fe1208fa0805f00bc02083c3000e00fc04c858f0bfa003c02f910b00d9017e2c780d904ea41bc163403f800e00fc64e80d700bd01b60698087008e046c11f806d1f41026602083c3017204a404c811b04b201b480b405f80820f0c02f80ab00a201b47d08241202d017e11e82571f063ecc0368e1480a338ac1208e0e805f07bc020821b00be014400380410786098c09380b9013204a401780bf023504a671582591bb9049e01f90b680a3014402f411b80da3a52069c23d04aa39bc73e806d1bb10146003858f0082053c02890b309520d2a028c38d000e163c2fe8011001e01042eb8bb700a217dc2fd862520de03e40be806780ce3daa059c291016502e612b82551bca3aa4739806d80da09f409840ad815a0a4414a8b7481573e041208f88813339c412c8f88810f3e0411f8e70808f383c11f8ddc8083011c05c802b000e021c04c81bd037e003c020855f046e04648d54087800e45bc023c0b90056001c10a80d3008e0474115919b010e18a202dc3ef0c51011e0158007042a02e411580070056034c04c826903ae085490c862900b6011c35680aa81b7053c003858f01b212a415840d982fa05d46c08158817302e413b80b90e5a4544003916f0173017c01580d3013209a40eb8007042a016c05c8629008d02fe12c80a71c55011e02d8007008e096471580a70b2202561108094808f036402380be817318a405c40d9a432041a055c25504ae02ac75682d9129502e605c9219015602fe35680be81a7001c10a8d81020d02e61c780950b2202ce14a80d304b902ae12b82550659016e02d825704aa3a2a023c2c11d2900d6023823d04aa39d2015c007006a00ac8708087046500ae003803f0055017e1518291137900ae01581cc80b73a0c12c8fe2808f3a0c11f8f90807744f41f44035993a001a015c08721c1001e0038035005600ec0158007006a095c023402d92d60a445b2402b800e00b48a8802a807700ec6fb40479c0600ee1ed805a80730e3c16b8b12805700e42f240078072017c01a802d000e470c3588047016610fc045808d216641bc006803d043206d402780b913b61c9c1de400780be00d401680ab0c161b3c0038df71e9a083c2be82130116023401e812700563ad2003c05f005a00e401a838d011a001c4ed88390c9a449405181b5023209ea003c05f005a00d401c80ab011a049c30586cf011600f411e803b01b237c478c8eaf0afa001c78b40d980be0234016860b029e06d408c80d101b203e42d5835481b300e43c340ab80be011c01c802d01561b3c059c5f9088e1104045808d0336147489280a3007a446c06d81b4808f011c8aa802c808f00e402f80350bf202348b885e5086227d201cc039005a011c83781750306017c30586cf144a022a02dc0351eea095c7a4404b80960a441468a23144e132c510404b855204a414581ce808f0fa41f5805f005a00e430586cf011600f4046843713ba44f2017c02f008e016a01cc0390432271a01cc3eb00be00b401c808d007a054c06b9125122d00e6025886d00be023409383c3006a02cc056828d0072095c70180071ee900e643683c31bee00ae7a48007890e1d3401c87ad000e00aa059c0351d86095c75a404b80be02341f5802d029e17e405584a9138e1b3c0ed808b007a02cc13383a7095217e46ac808d07d2458491284430a2e0ebc235804b016f02240dd40b3a24a09cc221817d02ea14740ae40ad949a25e2041c0ab04e9016e02d83090e5615346b2405f80be095401a8e691bae020c1f0855a8107053c0168035133e053402f82551cd202b46eb80830166396c2f28617026102ce01a805f04aa) (ReplayFast.packedGroup 6 0x1c6c080610dc617f400683eb0c4a018c0248015001e1084052910b00220fa40b590ef078209ec05f4043800e0ddc1bf80150056163c2fe800f221600346c0814f0086086c393812703da0694180873e8087001c1bb80150056163c2fe800f221600446c08061029e1c9c2fd81270ade069415d802f85f60592015c015005609e410e8023063a00ba015c015043a086405d83e8804700540038c9d043208740e281c100461b8c015804b015e052c0a1810e8047327410c81c50382087400a91df015a001c1bf83770296050c021805704f2008c32682ed107235341a380fb119e105c02e4057993a08640e281c1043a015c21b8727057e0bf40b34057a3be233c0d282ed07cd013e069843d0779012e8f38015000e327410c821d038a07041bf86e300560a4a021c00d13f2065a01cc0e700b100be00a82191a9a020a015c02b000d008e00a89db016608ec8ef802280571b8c0e281c105fe004c031401f846205d44ad8567021d0056017801f0056013c00a9125005e42cc326801f0072010c8ac8037804608fc01b4043802a021c8594039805e0054892864d01dd00be01c8015029e0e34015860b216600bc34191510c560594178842c805f00ac8a88015005644d40c18175007242cc0f1860b03c2042400f814f000e0d2402b837706fe04cc39f89dd0d960c3415782f70322012c01781a505160a3436188cf083e010a02bc60b029e0e34026c5ef0be21b8c022c04900c500e600f8015029e0e3439690b3226a01340f5855d0ace15a42d5803907361a9417891508073001c00f80150e5a44d4859804d03d615740df85ab0ad20e3402287d70072007c00a872d216644d402684c0808b005400f80070e5a44d404d818302ea074c192810080731b8c0584015805600548a8403780ce0512015c01f0e59005600380150dc6175c00f89c7008a007c00380150dc600ac4e385f1037e053c2eb838d0c16018c024813d064a080c01b816f22aa107c3738373011a015c8e18275013e00e41c089eb009e034c0554039811a287c148832b00720aa202bc0070dc60d2408580af033a0d541c0839d0096284c50f4045976e005c0754015800e00ac2eb801f071a0ddc1bf8333067217ec2c7858d002a0a2c146894312d206c40cc80452272042c1ff40459286259c18d864f1efa3cfc0fe83251e1a099c0d94015803e001c015837f06ee08b42fc87270bae17ec2c6858f0c160ccc0a7838d033200544f5862b009e10e402280370b720e4404f819701e2015a01bca070522242a00ac01f000e00ac1bf8377045a0ce42fc83330332182c0a7838d0c56005489c810b03ba060c04f8036802b107c2fc860b000e0ddc19c838d00c619cc015837f0702066409d85d70bf61584199801503661a34133804b060a0c3446f890d144e281c0ca878a802b17e4305838d00c60664393814f02160c9434781dd01ea027c00a413d8c16053c1c6839500c503ae0a7838d0c1617c40758638827728a4148891a81d7018c057804903d5007e07580ad003e42cc89a804d0136060c0ba814f000e00dc1ba4131891605e2094c179091e44a2075c0ad003e42cc0ed913502fa182c0a7838d01d625fc8a880f706a903ae056801f216644d4026809b030605d40a7800706fe00de1c88102805f19ac1e181a50d861b0409384630aee14840178037165100be0178ebf02f20b3c07541278ba61b0418b4111873a1a2418b40a9a1be128a04bc31303ee27cc7bb402f962a0a444a2402d876a16ba00fc01f015a182c0a7838d000e00bc8a8858f1b02175c01586e30dd61b9c0318049072a02a42fe800f176e0dcc08881db04ce0ac408a839d20da128441c807720c200b44b9829113762e145a18b8116f62dfc5b3818d012d044600380ad22a21bac8aa91c3223e10fa03ec11100f900b642185b307ba00b2054c007015a007c01791510b1e053c305838d0dc6455421b85fd001a0fa40b5827f0781010e4b489631286259c4b084f90a7d00be0569151003e163c631401f824e086413381d903ae076c10e80ad0c16053c1c68007025245548a885d7005602a437183550dd603dc08a839d005e41b441c801f00ee41840219161087d010e0a78375045a009404680428253087410c826703ae076c056838d000e0dfc1bb822f066e0ce4191827b22a2182c1c680630c361a3a06ac983128e26044a780d512a9049e0038219015a182c0ed814f071a049c8a886e306aa0e7408d4127800e086413380ad071a0dfc1bb8199066e416408dc3e907d610dc89e40a98c16053c1c685f10151042621d862a81df008c120894881b7060c0ba810881b30e340b590c6819f033c23d848f1d3d033e72c84791ca9007e00f80ef0bbe033c03181150d1d034e0b583bc817f0dd41bf820112fd01263458687062d00de09e8525044e012441481e50f4a0a5401b40b98bba018a059c9db04a62522055c0ab04a220c2055cf3b07923cca043c3c3224a19344ed823b0045020e4ed814504a2019e3e583e1079e377a023c13d07ba1492020c1b904e100fe2eb8316807300e434e869b0b2e3df201cc1c304a23a2434b8e8c806b0ebc221402f829e0e3407e80ff0266017419b837480570cdc0398bb6800f00ac003802f006a10943144035808200e40178007005600d401f80470b62157c8614041805e4544020802f000e))) (q (q (ReplayFast.packedGroup 6 0x552018c031010b001c535403181da17240934017938e17e42548085023e20440cc8017209e00c40af8117176e09cc08e40178bf212a4042811f102203740708d8103320504370813b19f246445db8265002e087c82c81b4827702142fc814101ba03848b081f6823f037407089e1023e2fa413285d712b5047e4f0867101e6055a042c11f229d00d604283eb07d204ec01a868e828706640a78f1f024e2784060867101c204640d9809d0886061c0cd4127824e09040a182c51d69050e16c82d71d89049e09381431e7e0b94759419b8336125416c82dd1e89066e24a819b1e69090e0b4823c84830b6c16a82dd1dd908fe7508e3f20763dc42c388ca83ef053c1f481f707d5013e249804e8417082c27089fd1d7908f67748f4b05ce4052017c38b005d082e773820b1e9105ee0c3817a84770bec19a8062846f0e2415b423382de097c111400380e6000a118c6e1008a0c92117c499045611aa04fc3b9013e028c1dd41fb83f63c941668f6e845719242514229941a282c4858a0f1212140c2c14227844e160c77482cd1dad089e2c182e505a63f0a016c02d020100ce2428032844b193c716404f822a013a111d0c704e9033e42180a7019d08861d58f4880ef449403b8580829b053419240bb8176086210fc1d70431083e0e281c0840f0fac20b83e8810b02141f5414d829a00e2062c16b0781021610383e880db0be417d80c505d20172002c085000a12fc0364085897e0214002420da0aa058c24d409d813a0fc2103c1650c2a018a101cb6506be2702035c3b700d507fe00083db07b230ea0eec1dd05c6276a0e6c4af039905260a4810283fb3da423c8f7681d307843f78471090a03a47b741498292050402e41ed8dc2190c1f9404f932a139c02781ec83ef110c1d98417082209320f1c1eb03c604e20f5c1f703d5031602e833d018900b637e802c803300645aa41ed822a119a0bfc1ed091211fc0bf41e388fe078a0fbc47f0912404a0f8c68120f60c920f6c59d090a11c481b41eba01a121480a413b87d604ec1f441e78df61c0c080413b8762110a01bc671006e040a09cc13b0271079624f816301d904ee09d8f7905923f520f0c1e103c7078c166857883c73f4c1648f7683c3404c7e082d11e91077e37d87030e0e040203ac5d500e9019e03382ba832b05ac18b417b82f606547b382e51d7104be0a3812e83bb208c49e4071871a09da001c00300ba01c401241d5800e18320e9c4c5179d04d6060813480bf017c1ed83d91bc5074610d8106839f001c3e041cd882601720e4c1c91495044e08986df02d6059a0e4c1c914520d7450741c986d60d9450341c38dd645a20dfc65f0cce0c5a0d3c49f0972069a09fc13f08a6243a0deca27050a280a05cc45b096e02e2068d12301a2441a040c9cb010225ca0dbc43b0bf106d62db81a307d1041e1258107130e080a0d6c3bf002e06b20d8cdfd07a63d5a0d6d25d077d069e24f84a3096e11f20d1c06302d61a3a0cdc2e31fb9065e211903a824f098479840c5818a0af2032c065024e2c5a0cac2e30f6905ee1068f4482172c5c5878b37166a26a425f86b50a0e042a076c2c301d9056636f8044823f05ec0ac4111823e13ca062c0c5022100b601680908263271c8378276825304c409440c9800e0a6a05cc0b907ed019e06480c500ce0ae205cc5d90171061e0c3843312f210a45e4419186de0d8c58e418f81821e420c6cfe907b20f1c7f5404587160112095cea102563bf20c5d125220e16020c3c977178e10ac5f1418380ee270c928417f88ea40d20bcc55d133505d600381c882e7269c59683f9165d05c63518165074105660b981588267053c15840eb833204ca055c0ab0e75016602c80ea81570d740554037830a00da00fc267003d05be32283a482cf17c42f7814f062d02be0e280ae829b06b4397414b833224a20a1c2e105c63b7a025c47f090a012a09fc21f05020a5c576413b85c60b347944127970e0db44dd41239fd20eac79c411181920172085c18f0e2e26da05ac7170f32209a042c085161501b60d3822880b717c41aa80910739014605a8d3300a201b410d40519a66014402d40b58c56042c316405ba40e075402d80b5048d01b60e281c10be217bc086806c8217181c0a7839680c307140e081a900c10406088806281df29dc0778a6681d703ac40c8a9e817f02fc55b40fb89ce1482069c0d301f62a9c2698ad881f7133c2688aaa81e309bc33189310df619fc1aa86ee81df0d9c4c940eb86c20d7c4ce40e781ce03ac56c84c7159903ae07584c315a1039e56480e7158902be0e080ae81d71344073c4cb1581034e5518ac909aa2b1205fc6f7156102ce0bf8224816301644d28365135d02b61ac89a481570d341b189a2814b048c09086c480173a64748800b1cbd026e3f5809b1cf6090c733409b8492096c78b408785761e9a041c4ab17b62f3c27f89d080d71a242d7402d8d1200b2033c38900b9014e02980f5078101860ef805680b30d741b4836b137d015e2f785f101220112027c4b700c5012e2438f02808700f40354037818a080200ac11323a9001e0568021000e005413b402b80060f02011d14103d9001e0a780ad002a001c011802b1b02163c03085fd001a003c88580430dc6012c13c803702d6013c1aa83bf0c120e72025c14f015a010c2f7802b0b1e) (ReplayFast.packedGroup 6 0x6bc547403f813e01da002c059000900be00b8144805b0514011801a800b0014077402ba3fe0baa011c023005a00d41e8802e80471a84011802b1ee5008e01182d11c320f4c7e44035885e3932017cf5920520b447e5402d879e0f840118e1705a238da015c2d11fa10096076834300f5008e0d883e1079e37e200bc00703e9003e4a9893f038e2462006c18f004500160c880b080070014006800f0b1a000c02686df000a1a8c00b4003801a20d4001831d0049000e007800d0cc6197c36f8005000600ac90a803480570e3433186df000a02aa00bc013023a0e34031400f801e0c8c012400f801a00140128017001e0c7488f802b1b02005c0dd811d00d205fc1c6816303c61b8c055402b801a001400b8025063a003c8b98013037604740348129009609d40b18215012d003e0068835000a003400b84a3000736040018024801b17e4002c025064600940a780050bde17c421083eb07d21894017802b0432360400692150059003610c85f10bfa003c6258011001a36041e085690b5203e4020803f0cda44540bf804e807f0a241f180b302d500ae1f48553005500be01283eb0c4a0fa400284210be217bc0a786e1005608646c085fd001a485408080c480570fa408d92310201008e11b8200800b00941f58625086e01e40158117063a0fa4012802b04320154918867523aa0fac0db87270786053c011805700a6001403184b716c613ac0bf802f0ce203ac1bf80bd165100be4ee837f0106019411e8b28800b19d48ea841f0bc6053c37d86af21e6062407d802f01d644641bf9163000a07ac0b98169027100be4ee808d06fe03b40648b29009608fa015c3e90e4e00942c782150bf617f400683c1005e163c2fe80110bf6174c3938675007e43846c091d507d606dc2f1830d0576021c01580f30296069404480d480f319d48ea802507d610dc31281b707d21c9c0a780790172086408b923100aa018c34684b700ae127c24c80e301ca029205cc67523aa1c9c2c78d810bfa127c00683c1034e12e436540798cea475401283e907d610dc393814f0e02174c18b858f0432045c02a80bf0932128c05c845b09720124362831d00460de4072845f024208b403c40bf804a0fa4393814f0cea174c18b858f022e1bec1f58437036e014c365847c814b04442934071800e1eca02bc9890baa48b41fd404f800e1e3a024c08d007a04ba012c0250092013c13786df0d4616340a783e900e205940ca404f8cea01242c6866f004a01241f4814f00ae05dc38581852462013c08140578e4e05c2024c025127600940fc832107d22854481804904ed013e07280df02de09da026c4a90cd9012606c8274805f00bc0d0402587d600944e340178dd6005a012c14f0c4a00942f785f1009205641924049804a17c42f78625029e013407e83250556015c024811f23f203e409a404d87d2013c01285f10bde189421d814f242a128c8b78325009a015c078811f07fe2822027c0250be217bc312814f0461009633a91d5004900ae2e983e9242a059425b81a2804b19d43938625029e00ac07f83e9064a0aac02780e101ba0092027c625005610ec21b83e9009e0c940528987011a0dfc05f81c903d628ca052c2ab07d203fc33a8727029e08ac0728025804a08cc13b4025a2820bfc1ab802502ca018c05281b2809f1c9c155804f03e2030c1118276805745bc08684a30e4e10dc21d802b033202341bf80bf0392035c11c8242821b1c9c21b843b07d245cc01581990a52069c08d813081e70fa40159215033203cc29440ab895202aa079c1a7094603cc24f40bf800e02fc0868926824f391470c82d11bf9047e2d683e8822f046c10c410d900e042e1028213014e39a2079c52709ce068a078c0ed041643141ff814c81ab14a40858169044e035206bc229129503265968b290a062cba05ec1d30271015e1c5805680e717bc03940b783be1172056d1e1024d01ae307806a8117174c0f6401f82fa007a01fc1ab007d02160d482f080e706a4086406f829e03c201dc03b043500ae90a802a80bb121443a40398bae08d48c8403380ee270c0c54017938e005c0344003843207140e080df01ca03f407f814f07d245041f580bb06f2110c0019124802f07bc01c8d81002e17e42548085063a19c402e8835223e01bc4ca81e1011a01cc0458e8100660202045c1e1111211c40fd407381d22ac202ec039010a12a401c831d0ce203f407f8d81002e05e42fc814f04320fac1f482ad2282110c05d83af0c26081c892868f00ba0554039813906f22edc2018082810b360410e402ba1de0fa48a9802a807302b406480ad22de049c045832501e6284409380ed05ee082c042876f07fe00e2056c179095245cc056858f02660472056c069208e022c0768163016d022e045806881570fac1f48443082a0ebc0d1408b8bf220d4254808b22de0214076849f094607940c785130ede11aa045d215208e45cc2fc883502f212a414481e50b1e04cc01a4085888605ea03dc0ab161602b4533406f8a1e04da034c00710f500c60038a6c802f12a42fc8017193a00c401e806f01ae145c5f49161010a038c4f0803d011601a40a3815300f6050c09c80fd150a02f40c082088063005c6ac8c9d095217e490a81170062032208bc199193a03b409382bb057a0be417d8be90232055c8ef815d04d6)) (q (ReplayFast.packedGroup 6 0x4554550864d14d6001455e80150c9e01540824005801a059c03980f7003500060068007157600145478175039e000c0ed8013029e2adc535800f157a4544000805b15620074559400f800e0024535801714f619e40028927151e064c186800f0a5a009c4cc8ab10fbe2aca002c1cf083e4552001c009039e00140019150800b001c4938a8f0326007c0e7801304e245540029150803f00340038aa1039e470c009827120c609d40be8093155e005c53d814f22aa007c8a8843f0df6175c2f891610422040409e8999156a2acc03e8aba803f09c407c81b922a1006e10a8022803300241918174802f05d418e800982ea002410e40058bae00142fd4009801a05d400881cf0c16053c003821b038a075c0ed8017083e00640058009151e05b453d8abb156e006c55e80210002016c55980e723ea47cc14e401b800e249c0088a8f0326073c0058ab71436003c5588b1b133100660ba81cf0022086c0ed801922a201442c7867501b604ca00cc017083e05d40e780110436075c0ec814f000e05b455d8aa1031a193404f8937033e2adc26a8040802f072c008c0071105003e28380288017182c084400986460252000c0130012147c28c86e10dd61b9400d85f1000218aa004c0090016070c6c0821880170094007801b0012004c3158835087e00642f885ef001615a4035801f063a0c8c117820d002e00e4008401f8012006c009862b106a10fc2f885ef001601ac012831d0646006435e808f0de2007c089802f03a9005e90c821880230f8c00885fd002e00ca00fc62b087e107c2f885ef029e1c1c00f8065000e07d4020401f8be217bc07c83750b5e002a004c013038a0704012801b0bde18ac0428009003e059a004c5ef038a07043158085042a02bc2d681db0dc6075400481dd00e100962f885ef029e072c31280250df61b8c36f86bf00f600ac10b8061015a01c2015c5f1004a466c14440258bde053c01281bf015e086a012c0251b02128a012c1cb0c4a17bc0a78217038a02bc0e08167037e007e08a849880371084001814f07d60fa40e8803b0c4a16b4918805a801f006c00792148037004c046851f1ab217c42f7814f00360a240e1849b011e01da00dc0e30119002e0a781bf0015003e0e081c50e1618a40078c9d0431003e38586290036456415581f303820e2c383838d0d4a350c0de800e803748641c6802d03d200b40e081c50e160e3431481d1000607fc09f4019871a17bc2f8814f0c4a01ec0f3809f224a470c01f80790316076c09280d106e6059c375863f005500361c681ce8017002c37885fa8017174c04c4001888e1bbc03785ef087e053c00587070002001c0fa806504d9002e22386ef087e18240a785ef008a003403786f10a26040402b803f225e002c41c804f03a2360405d832480171bc42898101008a0034377846d001636040508007083a07d40b6807503c201fc091400b8202011400686f10a2611b424f80770022032c2fe802501da001c00b8068800b00d41c6801b0006007c04680050b1e16342b0855f0aba17e422384410d8e067441a8613014646142a38019018e426c00580ed011200c2005c447033a11041c680fd216207342c083bf03e207bc005804d156203a4535400b809617a487c8e81001500d6002811c8067026c029402d841e086200fc0050036000c02c401b8b1e020a002c58f000a020a00cc06d00cd001600185f10c4a163c2c685610aba001400f801907fe001c00d89ed05760af40ff823b039217a200fc02d000e27b44f38907003e07fc02380a701fa012402f402d87fe0acc14182b5000e00cc14f802d00920f6c08589248067001c48f829714cd00b6003803507b22a8200fc9ed13ce00d41ec81268037001c48380c1019a063c6ac80cf13e100662b0855d00322d22002c0030be218942c7858d0ac2157400d8323005a08640e281c101ea0c74019803d0bd20014003819909de442401b8149003e0cfa01ec879000e29a44928aab044a2ab2019c0f5038a07041bf83770332277408c815701c20374132810e805b0c8c2c78219038a0704001830d0be218942b0855d0bc620e418e868f00c61abc016800710f229a44928aab155a2a340c9864f016900b60a2802f000e10e43f9808106fe00142f4401b864615842c782191ab22d2404680030b1a00b40a8835114e202a400d8097000e034a016c08d0b1e08640e281c10006163401690b500ba2b0c89b402d8ac2163c10c8d59169211bc001855d087e00b40d68033139900b6001843f011a35642c782190aca010c01e809d0059010e4ee808c805b07140e0804304f5006e2ae858d0006163c10c85611ab22d240469137064617c40a880a90192277400d81ad005a065a041c21d020d014e0b080531331020685a843e80f70e3403180f90122076c31c40798836160421b809e80ef0454080846a80d33ffc80783c90441017602e86251ab2023433290b502b602240038ab080cb0edc05b404f893e0194027806280cb128c045849e80bb023402cc3c5088d01362f4805f0102096c0264057887e17bc2f88625029e00e402b82872385015e21f80570066256a02bc43f083a00cc0c1405580aa0f3c1f08e3680ab40a41e88e4c80a7014c72b812a80a73b9c749812d2019013e25b85a90c7e1a3a026c05d03f9012e1018b1e80832adc5358a7b1332) (ReplayFast.packedGroup 1 0x2200640068007124e2a3c0c9800902ea000c0e781db002e29ec0098abb0cf2000449b800b0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26089 : (runProg 6 (evenMask 217) (s26089,get4 s26089 0) p26089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h38 h68 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26089 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R Z7702 u116 116),(R u1 Z4 1)⟩,⟨Z980,Z5219,Z980,Z980⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R (R Z6761 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,(R Z4296 u86 86),Z261,Z261⟩,⟨(R u24 Z1188 24),(R (R Z5352 u86 86) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2148,Z6112,Z2148,Z2148⟩,⟨(R u127 Z3050 127),Z6960,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4732,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1381,Z5500,Z1381,Z1381⟩,⟨Z2358,Z6308,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z7167 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4887 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1553,(R Z5733 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2546 49),Z6594,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3574,Z7296,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7786,(R u65 Z30 65)⟩,⟨Z1025,(R Z5262 u96 96),Z1025,Z1025⟩,⟨Z2035,(R Z5980 u68 68),Z2035,Z2035⟩,⟨(R u24 Z2875 24),(R Z6827 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z344 79),Z4448,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1235,Z1235⟩,⟨(R Z2187 u98 98),Z6174,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3094,(R Z7027 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4786 u72 72) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u76 Z1430 76),(R Z5544 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2395 u102 102),Z6420,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3318,Z7216,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5093 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5765,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u49 Z2609 49),Z6652,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3620,(R Z7441 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3986 u72 72) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1080 24),Z5299,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6024 u68 68),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4576,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1289,(R Z5397 u86 86),Z1289,Z1289⟩,⟨(R Z2240 u108 108),Z6218,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7050 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,(R (R Z4813 u72 72) u90 90),Z704,Z704⟩,⟨Z1495,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1495,Z1495⟩,⟨Z2477,Z6472,Z2477,Z2477⟩,⟨Z3418,Z7239,Z3418,Z3418⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5148 u38 38) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1817,(R (R Z5789 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2673,(R Z6686 u108 108),Z2673,Z2673⟩,⟨Z3686,(R Z7583 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z194,Z4188,Z194,Z194⟩,⟨Z1096,(R Z5325 u86 86),Z1096,Z1096⟩,⟨Z2121,Z6072,Z2121,Z2121⟩,⟨Z3002,Z6908,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4620 u38 38) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1305,(R Z5419 u90 90),Z1305,Z1305⟩,⟨Z2315,Z6260,Z2315,Z2315⟩,⟨Z3211,Z7119,Z3211,Z3211⟩⟩,⟨⟨Z722,(R (R Z4854 u72 72) u96 96),Z722,Z722⟩,⟨Z1513,Z5701,Z1513,Z1513⟩,⟨(R u113 Z2527 113),Z6518,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,(R Z7273 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z960,Z5183,Z960,Z960⟩,⟨Z1838,(R (R Z5810 u38 38) u102 102),Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3760,(R Z7640 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,Z7717,(R u1 Z12 1)⟩,⟨Z984,(R (R (R Z5226 u38 38) u90 90) u102 102),Z984,Z984⟩,⟨Z1989,(R Z5935 u108 108),Z1989,Z1989⟩,⟨(R u127 Z2840 127),(R Z6768 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4310 u86 86),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1192 24),(R Z5359 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u34 Z2153 34),Z6136,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3061 127),(R Z6979 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4769 u72 72),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1392,(R Z5520 u90 90),Z1392,Z1392⟩,⟨Z2367,Z6328,Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R Z7185 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4898 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5740 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6608,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,Z7351,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7795 u116 116),(R u1 Z36 1)⟩,⟨Z1046,(R Z5267 u96 96),Z1046,Z1046⟩,⟨Z2039,(R Z5994 u68 68),Z2039,Z2039⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R Z6836 u68 68) u116 116),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z366,Z4468,Z366,Z366⟩,⟨Z1242,(R Z5379 u86 86),Z1242,Z1242⟩,⟨Z2192,Z6186,Z2192,Z2192⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7034 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z679,(R (R Z4791 u72 72) u86 86),Z679,Z679⟩,⟨Z1452,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1452,Z1452⟩,⟨(R Z2400 u102 102),(R Z6432 u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3327,Z7223,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5108 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u33 33),Z5773,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2634 113),(R Z6662 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3637,Z7460,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4036 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1084,Z5310,Z1084,Z1084⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z2961,(R Z6880 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4592 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,(R Z5401 u86 86),Z1293,Z1293⟩,⟨Z2247,Z6226,Z2247,Z2247⟩,⟨Z3182,Z7071,Z3182,Z3182⟩⟩,⟨⟨Z710,(R (R Z4823 u72 72) u90 90),Z710,Z710⟩,⟨Z1500,(R Z5607 u96 96),Z1500,Z1500⟩,⟨(R Z2504 u128 128),(R Z6482 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3454,(R Z7243 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z934,(R (R Z5157 u38 38) u102 102),Z934,Z934⟩,⟨(R u34 Z1821 34),(R (R Z5793 u38 38) u102 102),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2707 49),Z6700,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,(R Z7600 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4218 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R (R Z5330 u86 86) u90 90),Z1168,Z1168⟩,⟨Z2134,(R Z6084 u108 108),Z2134,Z2134⟩,⟨(R Z3013 u90 90),(R Z6914 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨Z1309,(R Z5430 u90 90),Z1309,Z1309⟩,⟨Z2330,(R Z6274 u108 108),Z2330,Z2330⟩,⟨Z3222,Z7124,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4858 u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1517,(R Z5714 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2531 113),Z6528,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,(R Z7278 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z966,(R Z5196 u86 86),Z966,Z966⟩,⟨(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R (R Z5814 u38 38) u102 102),(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116)⟩,⟨Z2775,(R Z6735 u68 68),Z2775,Z2775⟩,⟨Z3765,(R Z7655 u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R Z7725 u108 108),(R u65 Z21 65)⟩,⟨(R u24 Z988 24),(R Z5236 u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2004,(R Z5960 u68 68),Z2004,Z2004⟩,⟨(R u127 Z2850 127),(R Z6784 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z4388 u38 38) u90 90) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1196 24),(R (R Z5365 u86 86) u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2168,(R Z6152 u108 108),Z2168,Z2168⟩,⟨Z3071,Z6986,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1396,(R Z5531 u90 90),Z1396,Z1396⟩,⟨Z2378,(R Z6340 u116 116),Z2378,Z2378⟩,⟨(R u63 Z3265 63),Z7193,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5073 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1629,(R Z5751 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2576 113),(R Z6620 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3596,Z7423,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7830 u116 116),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),Z5275,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2049,(R Z6004 u68 68),Z2049,Z2049⟩,⟨(R u49 Z2920 49),(R (R Z6851 u68 68) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4500,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1260,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1260,Z1260⟩,⟨Z2212,Z6198,Z2212,Z2212⟩,⟨(R u63 Z3125 63),Z7040,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z691,(R (R Z4796 u72 72) u86 86),Z691,Z691⟩,⟨Z1471,(R Z5566 u90 90),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6440 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,Z7227,Z3359,Z3359⟩⟩,⟨⟨Z875,(R (R Z5118 u38 38) u102 102),Z875,Z875⟩,⟨Z1797,Z5777,Z1797,Z1797⟩,⟨Z2652,Z6669,Z2652,Z2652⟩,⟨Z3644,(R Z7481 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R (R Z5316 u86 86) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2096,Z6040,Z2096,Z2096⟩,⟨Z2981,Z6886,Z2981,Z2981⟩⟩,⟨⟨Z459,(R (R Z4600 u38 38) u102 102),Z459,Z459⟩,⟨Z1297,(R Z5406 u86 86),Z1297,Z1297⟩,⟨Z2254,Z6234,Z2254,Z2254⟩,⟨Z3194,Z7098,Z3194,Z3194⟩⟩,⟨⟨Z714,(R Z4835 u72 72),Z714,Z714⟩,⟨Z1504,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6497,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,Z7247,Z3462,Z3462⟩⟩,⟨⟨Z939,(R (R Z5161 u38 38) u102 102),Z939,Z939⟩,⟨Z1827,(R (R Z5800 u38 38) u102 102),Z1827,Z1827⟩,⟨(R u113 Z2727 113),(R Z6708 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3725,(R (R Z7624 u108 108) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4260 u86 86) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R (R Z5336 u86 86) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u34 Z2138 34),Z6094,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R Z3017 u90 90),Z6921,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4685,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1363,(R Z5461 u96 96),Z1363,Z1363⟩,⟨Z2345,(R Z6282 u116 116),Z2345,Z2345⟩,⟨(R Z3226 u128 128),Z7144,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1525,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1525,Z1525⟩,⟨(R u113 Z2535 113),Z6576,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R Z7283 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u24 Z971 24),(R Z5201 u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z1893 u33 33) u38 38),Z5833,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2790,(R Z6749 u68 68),Z2790,Z2790⟩,⟨Z3773,(R (R Z7679 u108 108) u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7731 u116 116),(R u65 Z25 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5254,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2024,(R Z5968 u68 68),Z2024,Z2024⟩,⟨Z2860,(R (R Z6813 u68 68) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),(R Z4420 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1200 24),(R (R Z5369 u86 86) u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6164,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3086,Z6991,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),(R Z4782 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1407,(R (R Z5539 u90 90) u96 96),Z1407,Z1407⟩,⟨Z2386,Z6406,Z2386,Z2386⟩,⟨(R u63 Z3270 63),(R Z7199 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R Z5757 u38 38) u102 102),(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u49 Z2597 49),Z6632,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3615,Z7435,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3884,(R Z7841 u116 116),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1075,(R (R Z5282 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2064,(R Z6016 u68 68),Z2064,Z2064⟩,⟨(R u113 Z2943 113),(R (R Z6866 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨(R u127 Z3151 127),Z7046,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,(R Z4803 u72 72),Z695,Z695⟩,⟨Z1482,(R Z5572 u90 90),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6448,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R Z7233 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z889,(R (R (R Z5139 u38 38) u96 96) u102 102),Z889,Z889⟩,⟨Z1812,Z5783,Z1812,Z1812⟩,⟨Z2668,(R (R Z6678 u108 108) u116 116),Z2668,Z2668⟩,⟨Z3665,Z7569,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4172,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1092 24),(R Z5320 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2108 u33 33),Z6056,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2990,Z6900,Z2990,Z2990⟩⟩,⟨⟨Z484,(R (R Z4609 u38 38) u102 102),Z484,Z484⟩,⟨Z1301,(R Z5413 u86 86),Z1301,Z1301⟩,⟨(R Z2266 u12 12),Z6246,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3199,(R Z7104 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z718,(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),Z718,Z718⟩,⟨Z1508,(R Z5662 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2520 49),Z6510,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3488,(R Z7262 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z949,Z5170,Z949,Z949⟩,⟨(R u34 Z1832 34),(R (R Z5805 u38 38) u102 102),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2738 113),(R Z6716 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3746,(R Z7631 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z244,(R Z4274 u86 86),Z244,Z244⟩,⟨(R u24 Z1184 24),(R (R Z5341 u86 86) u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u34 Z2144 34),Z6102,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u63 Z3025 63),Z6937,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4704,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1370,(R (R Z5477 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2351,Z6290,Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z7159,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4873 u38 38) u72 72) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5724 u38 38) u96 96) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6584 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3563,Z7289,Z3563,Z3563⟩⟩,⟨⟨(R u24 Z975 24),(R Z5208 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1919 u102 102),Z5845,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6755 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3795,Z7687,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,Z7704,(R u1 Z5 1)⟩,⟨(R u24 Z981 24),Z5220,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1978,Z5886,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R Z6762 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4301 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1189 24),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2149,Z6120,Z2149,Z2149⟩,⟨(R u127 Z3051 127),Z6971,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R Z4752 u72 72) u86 86),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1382,Z5502,Z1382,Z1382⟩,⟨Z2360,Z6314,Z2360,Z2360⟩,⟨(R u127 Z3257 127),Z7169,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4888 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5735 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6596,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3575,Z7305,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R Z7788 u108 108) u116 116),(R u65 Z32 65)⟩,⟨Z1027,(R Z5264 u96 96),Z1027,Z1027⟩,⟨Z2036,(R Z5984 u68 68),Z2036,Z2036⟩,⟨(R u24 Z2878 24),(R Z6830 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z346 79),Z4452,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1236,(R Z5375 u86 86),Z1236,Z1236⟩,⟨(R (R Z2188 u98 98) u108 108),Z6176,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3101,(R (R Z7028 u108 108) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4788 u72 72) u86 86) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u76 Z1440 76),(R Z5545 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2396 u102 102),Z6426,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3320,Z7218,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5103 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,Z5768,Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R Z6654 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,Z7442,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z3988 u72 72) u86 86),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1081,Z5301,Z1081,Z1081⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6026 u68 68),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4580,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1290,(R Z5398 u86 86),Z1290,Z1290⟩,⟨Z2243,Z6220,Z2243,Z2243⟩,⟨(R u127 Z3166 127),Z7051,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z705,(R (R (R Z4815 u72 72) u90 90) u96 96),Z705,Z705⟩,⟨Z1496,(R Z5601 u96 96),Z1496,Z1496⟩,⟨Z2478,(R Z6474 u108 108),Z2478,Z2478⟩,⟨Z3420,Z7240,Z3420,Z3420⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5151,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1818,(R (R Z5790 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2700,(R Z6688 u108 108),Z2700,Z2700⟩,⟨Z3688,Z7584,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4204,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z5326 u86 86),Z1129,Z1129⟩,⟨Z2130,Z6078,Z2130,Z2130⟩,⟨Z3003,Z6910,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z498 76),Z4652,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1306,(R (R Z5420 u90 90) u96 96),Z1306,Z1306⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,⟨Z3212,Z7121,Z3212,Z3212⟩⟩,⟨⟨Z723,(R (R Z4855 u72 72) u96 96),Z723,Z723⟩,⟨Z1514,Z5704,Z1514,Z1514⟩,⟨(R u113 Z2528 113),Z6520,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z7275 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z961,Z5185,Z961,Z961⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R Z5811 u38 38) u102 102),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨Z2753,(R (R Z6728 u68 68) u116 116),Z2753,Z2753⟩,⟨Z3762,Z7641,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3830,Z7722,(R (R u1 Z18 1) u33 33)⟩,⟨Z985,(R Z5228 u90 90),Z985,Z985⟩,⟨Z1990,(R Z5942 u116 116),Z1990,Z1990⟩,⟨(R u127 Z2841 127),(R (R Z6776 u68 68) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4312 u86 86),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1193 24),(R Z5360 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u34 Z2154 34),Z6140,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3062 127),Z6980,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z4770 u72 72) u90 90),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1393,(R (R Z5521 u90 90) u96 96),Z1393,Z1393⟩,⟨(R Z2373 u38 38),(R Z6330 u108 108),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3261 127),Z7186,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4901 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5744 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6610 u108 108),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3591,(R Z7395 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R Z7800 u116 116),(R u1 Z37 1)⟩,⟨Z1048,Z5271,Z1048,Z1048⟩,⟨Z2040,(R Z5996 u68 68),Z2040,Z2040⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z6837 u68 68),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4480 u38 38) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1251,(R Z5380 u86 86),Z1251,Z1251⟩,⟨Z2193,Z6188,Z2193,Z2193⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z7035 u116 116),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z688,(R (R Z4792 u72 72) u86 86),Z688,Z688⟩,⟨Z1465,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1465,Z1465⟩,⟨Z2401,Z6434,Z2401,Z2401⟩,⟨Z3351,(R Z7224 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5109 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u33 33),Z5774,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2635 113),(R Z6664 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3639,(R Z7471 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1085,Z5311,Z1085,Z1085⟩,⟨Z2084,Z6034,Z2084,Z2084⟩,⟨Z2965,(R (R Z6881 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4593 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1294,(R Z5402 u86 86),Z1294,Z1294⟩,⟨Z2248,Z6228,Z2248,Z2248⟩,⟨Z3185,Z7073,Z3185,Z3185⟩⟩,⟨⟨Z711,(R (R Z4824 u72 72) u90 90),Z711,Z711⟩,⟨Z1501,(R (R Z5618 u38 38) u102 102),Z1501,Z1501⟩,⟨(R (R Z2505 u108 108) u128 128),Z6488,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3456,Z7244,Z3456,Z3456⟩⟩,⟨⟨Z935,(R (R Z5158 u38 38) u102 102),Z935,Z935⟩,⟨(R u34 Z1822 34),(R (R Z5796 u38 38) u102 102),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2712 49),(R Z6702 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3719,(R Z7602 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4232,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z1171,Z1171⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨(R Z3014 u90 90),Z6915,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z524 15),Z4672,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1310,Z5447,Z1310,Z1310⟩,⟨Z2342,(R Z6276 u108 108),Z2342,Z2342⟩,⟨Z3223,Z7126,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1518,(R Z5716 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2532 113),Z6530,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,Z7279,Z3524,Z3524⟩⟩,⟨⟨Z967,(R (R Z5197 u86 86) u96 96),Z967,Z967⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),(R (R Z5815 u38 38) u102 102),(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116)⟩,⟨(R Z2776 u38 38),(R Z6742 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3767,(R Z7657 u116 116),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7726 u108 108),(R u65 Z22 65)⟩,⟨(R u24 Z989 24),Z5244,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2007,(R Z5962 u68 68),Z2007,Z2007⟩,⟨(R u127 Z2852 127),(R (R Z6790 u68 68) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,(R Z4396 u90 90),Z300,Z300⟩,⟨(R u24 Z1197 24),(R (R Z5366 u86 86) u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2169,Z6156,Z2169,Z2169⟩,⟨Z3082,(R Z6987 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z630 15),(R Z4778 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1398,(R (R Z5532 u90 90) u96 96),Z1398,Z1398⟩,⟨Z2380,Z6344,Z2380,Z2380⟩,⟨(R u63 Z3266 63),Z7195,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5074 u86 86) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5752 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6622,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3602,Z7425,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7833 u108 108),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),(R (R Z5278 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2050,(R Z6008 u68 68),Z2050,Z2050⟩,⟨(R u49 Z2921 49),(R (R Z6853 u68 68) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4508,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1273,Z1273⟩,⟨Z2214,Z6200,Z2214,Z2214⟩,⟨(R u63 Z3127 63),Z7041,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,(R (R Z4797 u72 72) u86 86),Z692,Z692⟩,⟨Z1478,(R Z5567 u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6442,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,Z7229,Z3372,Z3372⟩⟩,⟨⟨Z886,(R Z5127 u96 96),Z886,Z886⟩,⟨Z1798,Z5779,Z1798,Z1798⟩,⟨Z2654,Z6672,Z2654,Z2654⟩,⟨Z3649,(R Z7486 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4156 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R Z5317 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2099,Z6042,Z2099,Z2099⟩,⟨Z2984,Z6892,Z2984,Z2984⟩⟩,⟨⟨Z478,(R (R Z4604 u38 38) u102 102),Z478,Z478⟩,⟨Z1298,(R Z5409 u86 86),Z1298,Z1298⟩,⟨Z2256,Z6236,Z2256,Z2256⟩,⟨Z3195,Z7101,Z3195,Z3195⟩⟩,⟨⟨Z715,(R Z4836 u72 72),Z715,Z715⟩,⟨Z1505,(R Z5656 u96 96),Z1505,Z1505⟩,⟨(R u49 Z2515 49),Z6498,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,Z7257,Z3463,Z3463⟩⟩,⟨⟨Z940,(R (R Z5162 u38 38) u102 102),Z940,Z940⟩,⟨Z1828,(R (R Z5801 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2731 113),Z6710,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3729,(R Z7626 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4268 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z5337 u86 86) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2139,Z6096,Z2139,Z2139⟩,⟨Z3018,Z6930,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4688,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1364,(R Z5462 u96 96),Z1364,Z1364⟩,⟨Z2347,(R Z6284 u116 116),Z2347,Z2347⟩,⟨(R Z3227 u128 128),Z7146,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4869 u38 38) u72 72) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1536,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z6578,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3557,(R (R Z7284 u108 108) u116 116),Z3557,Z3557⟩⟩,⟨⟨Z972,(R Z5205 u86 86),Z972,Z972⟩,⟨(R (R Z1894 u33 33) u38 38),Z5838,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2800 u102 102),(R Z6751 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3774,(R Z7680 u108 108),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7732,(R u65 Z26 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5257,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2027,(R Z5970 u68 68),Z2027,Z2027⟩,⟨Z2870,(R (R Z6815 u68 68) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z340 79),Z4432,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),(R (R Z5370 u86 86) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6168,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3087,(R Z7006 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),(R Z4783 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1409,(R (R Z5540 u90 90) u96 96),Z1409,Z1409⟩,⟨Z2387,Z6408,Z2387,Z2387⟩,⟨(R u63 Z3271 63),Z7200,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z5085 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R Z5758 u38 38) u102 102),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u49 Z2598 49),(R Z6636 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3616,Z7437,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3885,(R Z7845 u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u24 Z1077 24),Z5292,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2073,(R (R Z6018 u68 68) u116 116),Z2073,Z2073⟩,⟨(R u113 Z2946 113),(R Z6867 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,(R (R Z4556 u38 38) u102 102),Z429,Z429⟩,⟨(R Z1285 u90 90),(R (R (R Z5388 u38 38) u86 86) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2236 u108 108),Z6212,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),Z7047,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,(R (R (R Z4804 u38 38) u72 72) u102 102),Z696,Z696⟩,⟨Z1491,(R Z5573 u90 90),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6460,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3403,(R Z7235 u116 116),Z3403,Z3403⟩⟩,⟨⟨Z906,(R Z5141 u96 96),Z906,Z906⟩,⟨Z1813,Z5784,Z1813,Z1813⟩,⟨Z2670,(R (R Z6680 u108 108) u116 116),Z2670,Z2670⟩,⟨Z3680,Z7572,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z164,Z4176,Z164,Z164⟩,⟨Z1093,(R Z5321 u86 86),Z1093,Z1093⟩,⟨Z2110,Z6060,Z2110,Z2110⟩,⟨Z2992,Z6901,Z2992,Z2992⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4612 u38 38) u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1302,(R Z5415 u86 86),Z1302,Z1302⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨Z3200,Z7106,Z3200,Z3200⟩⟩,⟨⟨Z719,(R (R Z4851 u72 72) u96 96),Z719,Z719⟩,⟨Z1510,(R (R Z5676 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6512,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3489,Z7263,Z3489,Z3489⟩⟩,⟨⟨Z950,Z5173,Z950,Z950⟩,⟨(R u34 Z1833 34),(R (R Z5807 u38 38) u102 102),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2739 113),(R Z6719 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3756,Z7634,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,(R Z4276 u86 86),Z247,Z247⟩,⟨(R u24 Z1185 24),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u34 Z2145 34),Z6104,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u63 Z3037 63),(R Z6941 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4708,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1371,Z5489,Z1371,Z1371⟩,⟨Z2352,Z6292,Z2352,Z2352⟩,⟨(R u127 Z3253 127),Z7162,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5725 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),Z6588,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3564,(R Z7290 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u24 Z976 24),Z5209,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1920 u102 102),Z5848,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6757 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3797,Z7697,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,Z7706,(R u1 Z6 1)⟩,⟨(R u24 Z982 24),(R Z5222 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1983,Z5910,Z1983,Z1983⟩,⟨(R u127 Z2834 127),(R Z6763 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4302 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1190 24),(R Z5356 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u34 Z2150 34),Z6128,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3056 127),Z6973,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4757 u72 72) u96 96),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1388,Z5506,Z1388,Z1388⟩,⟨Z2361,Z6316,Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R Z7170 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4891 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5736 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6598,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3578,Z7332,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7789 u108 108),(R u65 Z34 65)⟩,⟨Z1044,(R Z5265 u96 96),Z1044,Z1044⟩,⟨Z2037,(R Z5986 u68 68),Z2037,Z2037⟩,⟨Z2888,(R Z6832 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R Z349 u72 72),Z4456,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1239,(R Z5376 u86 86),Z1239,Z1239⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7029 u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4789 u72 72) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5547 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2397,Z6428,Z2397,Z2397⟩,⟨Z3324,Z7221,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5104 u90 90) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1770,Z5770,Z1770,Z1770⟩,⟨(R u113 Z2632 113),(R Z6656 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3633,Z7443,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u72 72),Z88,Z88⟩,⟨Z1082,Z5305,Z1082,Z1082⟩,⟨(R Z2081 u72 72),(R Z6028 u68 68),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u113 Z2956 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4584,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1291,(R Z5399 u86 86),Z1291,Z1291⟩,⟨Z2244,(R Z6222 u116 116),Z2244,Z2244⟩,⟨Z3175,Z7052,Z3175,Z3175⟩⟩,⟨⟨Z706,(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),Z706,Z706⟩,⟨Z1497,(R Z5605 u96 96),Z1497,Z1497⟩,⟨Z2479,(R Z6476 u108 108),Z2479,Z2479⟩,⟨Z3451,Z7241,Z3451,Z3451⟩⟩,⟨⟨Z917,Z5154,Z917,Z917⟩,⟨(R u34 Z1819 34),(R (R Z5791 u38 38) u102 102),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2705 49),(R Z6692 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3697,Z7586,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4212 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),(R (R Z5328 u86 86) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2131,Z6080,Z2131,Z2131⟩,⟨Z3005,Z6911,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z500 76),Z4656,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1307,(R Z5424 u90 90),Z1307,Z1307⟩,⟨Z2326,Z6270,Z2326,Z2326⟩,⟨Z3220,Z7122,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4856 u72 72) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1515,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2529 113),(R Z6522 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z7276,Z3498,Z3498⟩⟩,⟨⟨Z964,(R Z5193 u86 86),Z964,Z964⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R Z5812 u38 38) u102 102),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨Z2768,(R Z6729 u68 68),Z2768,Z2768⟩,⟨Z3763,Z7642,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R Z7723 u108 108),(R u65 Z19 65)⟩,⟨Z986,(R Z5231 u90 90),Z986,Z986⟩,⟨Z2001,(R Z5954 u68 68),Z2001,Z2001⟩,⟨(R u127 Z2847 127),(R Z6777 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z4336 u38 38) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1194 24),(R (R Z5363 u86 86) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2155,Z6148,Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6981,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R (R Z4773 u72 72) u96 96),Z618,Z618⟩,⟨Z1394,(R Z5522 u90 90),Z1394,Z1394⟩,⟨Z2375,(R Z6332 u108 108),Z2375,Z2375⟩,⟨(R u127 Z3262 127),Z7187,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5057 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5747 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6612 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3593,Z7397,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,Z7801,(R u1 Z38 1)⟩,⟨Z1063,Z5273,Z1063,Z1063⟩,⟨Z2047,(R Z5998 u68 68),Z2047,Z2047⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z6838 u68 68),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u24 Z372 24),Z4488,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1254,(R Z5381 u86 86),Z1254,Z1254⟩,⟨Z2198,Z6190,Z2198,Z2198⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7036,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z689,(R (R Z4793 u72 72) u86 86),Z689,Z689⟩,⟨Z1469,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6436,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z7225,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5110 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u33 33),Z5775,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2636 113),Z6666,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3641,Z7472,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4136 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1086,(R (R Z5313 u86 86) u90 90),Z1086,Z1086⟩,⟨Z2087,Z6036,Z2087,Z2087⟩,⟨Z2977,(R (R Z6882 u68 68) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4596 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1295,(R Z5404 u86 86),Z1295,Z1295⟩,⟨Z2250,Z6230,Z2250,Z2250⟩,⟨Z3188,Z7076,Z3188,Z3188⟩⟩,⟨⟨Z712,(R (R Z4827 u72 72) u96 96),Z712,Z712⟩,⟨Z1502,(R (R Z5620 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2509 49),Z6490,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R Z7245 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z936,(R (R Z5159 u38 38) u102 102),Z936,Z936⟩,⟨Z1824,(R (R Z5797 u38 38) u102 102),Z1824,Z1824⟩,⟨(R u49 Z2717 49),(R Z6704 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3722,Z7604,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4254 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R (R Z5333 u86 86) u90 90),Z1174,Z1174⟩,⟨Z2136,(R Z6090 u116 116),Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z6916,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4676,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1311,(R Z5454 u96 96),Z1311,Z1311⟩,⟨Z2343,Z6278,Z2343,Z2343⟩,⟨(R Z3224 u128 128),Z7127,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4861 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1519,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z6532,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3525,Z7281,Z3525,Z3525⟩⟩,⟨⟨Z969,(R Z5198 u86 86),Z969,Z969⟩,⟨Z1871,(R (R Z5816 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2778 u38 38),(R Z6747 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3769,Z7661,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7729,(R u65 Z23 65)⟩,⟨Z998,Z5245,Z998,Z998⟩,⟨Z2009,(R Z5964 u68 68),Z2009,Z2009⟩,⟨Z2855,(R Z6791 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),(R Z4400 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1198 24),(R (R Z5367 u86 86) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2172,(R Z6158 u116 116),Z2172,Z2172⟩,⟨Z3083,(R Z6989 u116 116),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z634 15),(R Z4780 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1401,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z1401,Z1401⟩,⟨Z2381,Z6348,Z2381,Z2381⟩,⟨(R u63 Z3267 63),Z7196,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5076 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5753 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6624,Z2594,Z2594⟩,⟨Z3613,Z7428,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3882,(R Z7836 u108 108),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1072 u86 86),(R (R Z5280 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2061,(R (R Z6010 u68 68) u108 108),Z2061,Z2061⟩,⟨(R u49 Z2932 49),(R Z6854 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4512,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1274,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1274,Z1274⟩,⟨Z2215,Z6202,Z2215,Z2215⟩,⟨(R u63 Z3128 63),Z7042,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z693,(R (R Z4798 u72 72) u86 86),Z693,Z693⟩,⟨Z1480,(R Z5568 u90 90),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6444,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3375,Z7231,Z3375,Z3375⟩⟩,⟨⟨Z887,Z5133,Z887,Z887⟩,⟨Z1799,Z5780,Z1799,Z1799⟩,⟨Z2665,(R Z6674 u108 108),Z2665,Z2665⟩,⟨Z3651,Z7488,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2104 u33 33),Z6044,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2986,Z6895,Z2986,Z2986⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4606 u38 38) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1299,(R Z5411 u86 86),Z1299,Z1299⟩,⟨Z2259,Z6242,Z2259,Z2259⟩,⟨Z3196,(R Z7102 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z716,(R Z4842 u72 72),Z716,Z716⟩,⟨Z1506,(R Z5658 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2517 49),Z6500,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3465,Z7259,Z3465,Z3465⟩⟩,⟨⟨Z941,(R (R Z5163 u38 38) u102 102),Z941,Z941⟩,⟨(R u34 Z1830 34),(R (R Z5802 u38 38) u102 102),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2732 113),Z6712,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3735,Z7629,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4270 u86 86) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R (R Z5338 u86 86) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u34 Z2141 34),Z6098,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3019 63),Z6934,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4692,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1366,(R Z5463 u96 96),Z1366,Z1366⟩,⟨Z2348,Z6286,Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z7157,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z5722 u38 38) u96 96) u102 102),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6580,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3559,(R Z7285 u108 108),Z3559,Z3559⟩⟩,⟨⟨Z973,(R Z5206 u86 86),Z973,Z973⟩,⟨(R (R Z1896 u33 33) u38 38),Z5841,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2801 u86 86),(R Z6752 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3793,(R Z7685 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,Z7775,(R u65 Z27 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5258 u96 96),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2029,(R Z5972 u68 68),Z2029,Z2029⟩,⟨Z2871,(R Z6817 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4436 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),(R (R Z5371 u86 86) u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2185 u108 108),Z6170,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3091,Z7008,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4784 u72 72) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u76 Z1428 76),(R (R Z5541 u90 90) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2390,Z6414,Z2390,Z2390⟩,⟨(R u63 Z3274 63),Z7201,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5087 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R Z5759 u38 38) u102 102),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u49 Z2607 49),(R Z6644 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3618,Z7438,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R (R Z7846 u108 108) u116 116),(R u65 Z66 65)⟩,⟨(R u24 Z1078 24),Z5294,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2077 u102 102),(R (R Z6020 u68 68) u116 116),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6873 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4564,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5389 u38 38) u86 86) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2237 u108 108),(R Z6214 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7048 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,(R Z4810 u72 72),Z697,Z697⟩,⟨Z1492,(R Z5585 u90 90),Z1492,Z1492⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3415,Z7236,Z3415,Z3415⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5145 u96 96),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1814,Z5786,Z1814,Z1814⟩,⟨Z2671,(R Z6682 u108 108),Z2671,Z2671⟩,⟨Z3683,Z7577,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4180,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1094,(R Z5323 u86 86),Z1094,Z1094⟩,⟨Z2112,Z6066,Z2112,Z2112⟩,⟨Z2994,Z6902,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4616 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1303,(R Z5416 u86 86),Z1303,Z1303⟩,⟨Z2300,Z6250,Z2300,Z2300⟩,⟨Z3201,Z7107,Z3201,Z3201⟩⟩,⟨⟨Z720,(R (R Z4852 u72 72) u96 96),Z720,Z720⟩,⟨Z1511,Z5688,Z1511,Z1511⟩,⟨(R u113 Z2525 113),(R Z6514 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,Z7264,Z3491,Z3491⟩⟩,⟨⟨Z951,Z5176,Z951,Z951⟩,⟨(R u34 Z1834 34),(R (R Z5808 u38 38) u102 102),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2743 113),(R Z6720 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3758,Z7636,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z249,(R (R (R Z4280 u38 38) u86 86) u102 102),Z249,Z249⟩,⟨(R u24 Z1186 24),(R Z5349 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z6943 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4716,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1375,Z5491,Z1375,Z1375⟩,⟨Z2354,Z6298,Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R Z7163 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4880 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5729 u96 96),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6590 u116 116),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3566,(R Z7291 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u24 Z977 24),(R Z5211 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1922 u102 102),Z5852,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6759 u68 68) u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3799,Z7699,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R Z7715 u116 116),(R u1 Z9 1)⟩,⟨(R u24 Z983 24),(R (R Z5224 u90 90) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1984,(R Z5934 u108 108),Z1984,Z1984⟩,⟨(R u127 Z2837 127),(R Z6766 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4304 u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1191 24),(R Z5358 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u34 Z2151 34),Z6134,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3057 127),Z6976,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4768 u72 72) u86 86),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1390,Z5507,Z1390,Z1390⟩,⟨Z2364,Z6320,Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R Z7171 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4895 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5737 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6600,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3579,Z7341,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7790 u108 108),Z35⟩,⟨Z1045,(R Z5266 u96 96),Z1045,Z1045⟩,⟨Z2038,(R Z5988 u68 68),Z2038,Z2038⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z6834 u68 68) u108 108),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u24 Z365 24),Z4464,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1241,(R Z5378 u86 86),Z1241,Z1241⟩,⟨Z2191,Z6184,Z2191,Z2191⟩,⟨(R (R Z3119 u116 116) u128 128),Z7033,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z671,(R (R (R (R Z4790 u38 38) u72 72) u86 86) u102 102),Z671,Z671⟩,⟨Z1447,(R Z5550 u90 90),Z1447,Z1447⟩,⟨(R Z2398 u102 102),(R Z6430 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3326,(R Z7222 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1783,Z5772,Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z6660,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3635,(R Z7458 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4016 u38 38) u72 72) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1083,Z5308,Z1083,Z1083⟩,⟨(R (R Z2082 u72 72) u102 102),Z6030,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z6878 u68 68) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4588,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1292,(R Z5400 u86 86),Z1292,Z1292⟩,⟨Z2245,(R Z6224 u116 116),Z2245,Z2245⟩,⟨Z3177,Z7066,Z3177,Z3177⟩⟩,⟨⟨Z708,(R (R Z4819 u72 72) u90 90),Z708,Z708⟩,⟨Z1499,(R Z5606 u96 96),Z1499,Z1499⟩,⟨(R (R Z2503 u108 108) u128 128),Z6480,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3452,Z7242,Z3452,Z3452⟩⟩,⟨⟨Z922,Z5155,Z922,Z922⟩,⟨(R u34 Z1820 34),(R (R Z5792 u38 38) u102 102),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2706 49),Z6696,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3701,Z7587,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4216,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1167,Z1167⟩,⟨Z2133,(R Z6082 u108 108),Z2133,Z2133⟩,⟨Z3008,(R Z6912 u108 108),Z3008,Z3008⟩⟩,⟨⟨(R Z510 u90 90),Z4660,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1308,(R Z5428 u90 90),Z1308,Z1308⟩,⟨Z2327,Z6272,Z2327,Z2327⟩,⟨Z3221,(R Z7123 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4857 u72 72) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1516,(R Z5710 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z6524 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,Z7277,Z3517,Z3517⟩⟩,⟨⟨Z965,(R (R Z5194 u86 86) u90 90),Z965,Z965⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R Z5813 u38 38) u102 102),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨(R Z2774 u38 38),(R Z6731 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3764,Z7652,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R (R Z7724 u108 108) u116 116),(R u65 Z20 65)⟩,⟨(R u24 Z987 24),(R Z5234 u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2002,(R Z5956 u68 68),Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R Z6782 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4384 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1195 24),(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u34 Z2156 34),(R Z6150 u108 108),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3068,Z6983,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),(R Z4774 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1395,(R Z5525 u90 90),Z1395,Z1395⟩,⟨Z2377,Z6336,Z2377,Z2377⟩,⟨(R (R u127 Z3263 127) u128 128),Z7191,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5064 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u24 Z1617 24),(R Z5750 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2574 113),Z6616,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3595,Z7412,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3879,Z7807,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1064,Z5274,Z1064,Z1064⟩,⟨Z2048,(R Z6000 u68 68),Z2048,Z2048⟩,⟨Z2912,(R Z6849 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨Z1259,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1259,Z1259⟩,⟨Z2204,Z6192,Z2204,Z2204⟩,⟨Z3124,Z7038,Z3124,Z3124⟩⟩,⟨⟨Z690,(R (R Z4795 u72 72) u86 86),Z690,Z690⟩,⟨Z1470,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6438 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,Z7226,Z3357,Z3357⟩⟩,⟨⟨Z864,(R Z5114 u90 90),Z864,Z864⟩,⟨Z1796,Z5776,Z1796,Z1796⟩,⟨(R Z2645 u116 116),Z6668,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3642,Z7478,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R Z5314 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2095,Z6038,Z2095,Z2095⟩,⟨Z2978,Z6884,Z2978,Z2978⟩⟩,⟨⟨Z455,(R (R Z4597 u38 38) u102 102),Z455,Z455⟩,⟨Z1296,(R Z5405 u86 86),Z1296,Z1296⟩,⟨Z2253,Z6232,Z2253,Z2253⟩,⟨Z3191,Z7096,Z3191,Z3191⟩⟩,⟨⟨Z713,(R Z4831 u72 72),Z713,Z713⟩,⟨Z1503,(R (R Z5621 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6492,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,Z7246,Z3460,Z3460⟩⟩,⟨⟨Z937,(R (R Z5160 u38 38) u102 102),Z937,Z937⟩,⟨Z1826,(R (R Z5798 u38 38) u102 102),Z1826,Z1826⟩,⟨(R u49 Z2719 49),(R Z6706 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3724,Z7622,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4256 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R (R Z5335 u86 86) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2137,(R Z6092 u116 116),Z2137,Z2137⟩,⟨(R Z3016 u90 90),Z6917,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4680,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1341,Z1341⟩,⟨Z2344,Z6280,Z2344,Z2344⟩,⟨(R Z3225 u128 128),Z7137,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4865 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6572,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,Z7282,Z3547,Z3547⟩⟩,⟨⟨Z970,(R (R (R Z5199 u38 38) u86 86) u102 102),Z970,Z970⟩,⟨Z1885,Z5828,Z1885,Z1885⟩,⟨Z2781,(R Z6748 u68 68),Z2781,Z2781⟩,⟨Z3771,Z7672,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R Z7730 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5251,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2010,(R Z5966 u68 68),Z2010,Z2010⟩,⟨Z2859,(R Z6809 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),(R Z4408 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1199 24),(R (R Z5368 u86 86) u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2181,(R Z6160 u116 116),Z2181,Z2181⟩,⟨Z3085,Z6990,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),(R Z4781 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1405,(R (R Z5535 u90 90) u96 96),Z1405,Z1405⟩,⟨Z2384,Z6402,Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z7197 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5077 u86 86) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5756 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6628,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3614,Z7432,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7839,(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R (R Z5281 u38 38) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2062,(R (R Z6012 u68 68) u108 108),Z2062,Z2062⟩,⟨(R u113 Z2940 113),(R Z6855 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4516 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,Z6204,Z2229,Z2229⟩,⟨(R u63 Z3140 63),Z7044,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,(R (R Z4802 u72 72) u96 96),Z694,Z694⟩,⟨Z1481,(R Z5571 u90 90),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6446,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,Z7232,Z3378,Z3378⟩⟩,⟨⟨Z888,Z5137,Z888,Z888⟩,⟨Z1808,Z5781,Z1808,Z1808⟩,⟨Z2666,(R Z6676 u108 108),Z2666,Z2666⟩,⟨Z3661,Z7567,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4168,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1091 24),(R Z5319 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2107 u33 33),Z6052,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2989,(R Z6896 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4608 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1300,(R Z5412 u86 86),Z1300,Z1300⟩,⟨(R Z2264 u12 12),Z6244,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3197,Z7103,Z3197,Z3197⟩⟩,⟨⟨Z717,(R (R Z4849 u72 72) u96 96),Z717,Z717⟩,⟨Z1507,(R Z5659 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z6504,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,(R Z7260 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z948,(R (R Z5164 u38 38) u102 102),Z948,Z948⟩,⟨(R u34 Z1831 34),(R (R Z5803 u38 38) u102 102),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2733 113),(R Z6714 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3739,(R Z7630 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4272 u86 86) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1183 24),(R (R Z5339 u86 86) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2142,Z6100,Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z6935,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,Z5470,Z1369,Z1369⟩,⟨Z2349,Z6288,Z2349,Z2349⟩,⟨(R u63 Z3237 63),(R Z7158 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z5723 u38 38) u96 96) u102 102),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2541,(R Z6582 u108 108),Z2541,Z2541⟩,⟨Z3560,(R Z7286 u108 108),Z3560,Z3560⟩⟩,⟨⟨Z974,(R Z5207 u86 86),Z974,Z974⟩,⟨(R Z1918 u102 102),Z5843,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6753 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3794,(R Z7686 u116 116),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7779 u116 116),(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1023,Z1023⟩,⟨Z2030,(R Z5978 u68 68),Z2030,Z2030⟩,⟨(R u24 Z2872 24),(R (R Z6826 u68 68) u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z343 79),Z4444,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1204 24),(R (R Z5372 u86 86) u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6172,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3093,Z7026,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1429,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1429,Z1429⟩,⟨Z2393,Z6416,Z2393,Z2393⟩,⟨Z3317,Z7215,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5088 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5762,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2608 49),Z6648,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3619,(R Z7439 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u72 72),(R Z7852 u116 116),(R u65 Z67 65)⟩,⟨(R u24 Z1079 24),Z5296,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6022 u68 68),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z6874 u68 68) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4568,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R Z5394 u86 86),Z1287,Z1287⟩,⟨(R Z2238 u108 108),(R Z6216 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),Z7049,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,(R Z4811 u72 72),Z702,Z702⟩,⟨Z1494,(R (R Z5589 u38 38) u102 102),Z1494,Z1494⟩,⟨Z2475,Z6468,Z2475,Z2475⟩,⟨Z3417,Z7237,Z3417,Z3417⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5147 u96 96),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1815,Z5788,Z1815,Z1815⟩,⟨Z2672,(R Z6684 u108 108),Z2672,Z2672⟩,⟨Z3684,Z7581,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4184,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1095,(R Z5324 u86 86),Z1095,Z1095⟩,⟨Z2113,Z6068,Z2113,Z2113⟩,⟨Z2997,Z6906,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4617 u38 38) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1304,(R Z5417 u86 86),Z1304,Z1304⟩,⟨Z2303,Z6252,Z2303,Z2303⟩,⟨Z3208,Z7117,Z3208,Z3208⟩⟩,⟨⟨Z721,(R (R Z4853 u72 72) u96 96),Z721,Z721⟩,⟨Z1512,Z5700,Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z6516 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z7266,Z3493,Z3493⟩⟩,⟨⟨Z952,Z5177,Z952,Z952⟩,⟨Z1835,(R (R Z5809 u38 38) u102 102),Z1835,Z1835⟩,⟨(R u113 Z2744 113),(R Z6722 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3759,Z7637,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z258,(R Z4292 u86 86),Z258,Z258⟩,⟨(R u24 Z1187 24),(R Z5350 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u34 Z2147 34),Z6108,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3049 127),Z6944,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4720,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1376,Z5496,Z1376,Z1376⟩,⟨Z2355,Z6300,Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z7166 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4886 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5732 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R Z6592 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3572,Z7292,Z3572,Z3572⟩⟩,⟨⟨Z979,Z5212,Z979,Z979⟩,⟨Z1923,Z5867,Z1923,Z1923⟩,⟨Z2806,(R Z6760 u68 68),Z2806,Z2806⟩,⟨Z3800,(R Z7700 u108 108),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26089 ok26089)
