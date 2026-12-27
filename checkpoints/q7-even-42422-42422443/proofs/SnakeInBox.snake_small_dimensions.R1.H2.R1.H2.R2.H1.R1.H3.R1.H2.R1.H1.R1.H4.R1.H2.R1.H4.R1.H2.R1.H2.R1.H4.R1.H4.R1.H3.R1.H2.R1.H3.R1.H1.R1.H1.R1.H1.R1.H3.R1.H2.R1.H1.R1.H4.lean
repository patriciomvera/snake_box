import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s34880 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 9003074065242245660740) (lf 90117)) (node (lf 22542605918217) (lf 963869282075574312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 122609640030268) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584194665) (lf 8117396136133673811988) (lf 7584194665) (lf 7584194665))) (node (node (lf 900799099506311300) (lf 1135019264605519939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 138550679928886) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650899) (lf 74770817515528) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 972878680487821348) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1080943082922999824) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 9150666034429723279432) (lf 1531963) (lf 1531963)) (node (lf 121510733389981) (lf 8707836055084459556872) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007735) (lf 7969876236634862157862) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 119852807913496) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745221) (lf 1004400583371014164) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642281) (lf 1062957271447273484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 1062950674377441336) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1062968266563846232) (lf 1335435)) (node (lf 10994736881380117200906) (lf 1080966172666970152) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 1004423676739420234) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 8707745989688981749780) (lf 16577880275) (lf 16577880275))) (node (node (lf 909820593553129611) (lf 6641530507245635469328) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 64324987297813) (lf 136353133035596) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901705) (lf 7969741112153366380552) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283577) (lf 107759119400996) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 327704) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 9298239990318203011150) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 81370839941132) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 801734199140040746) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 98966515908636) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 122607894986788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 120953259130892) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 972878681561825336) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 131948912214056) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076883) (lf 129757338239080) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582258228) (lf 9003001981259928535060) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9731956871) (lf 100065222246416) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 138554572243056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 801715507442368520) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 1098997064119549988) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092846101) (lf 688152) (lf 48932092846101) (lf 48932092846101)) (node (lf 1613893) (lf 14966128703) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 882796790993436684) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 945849387216158762) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 819740899725983772) (lf 2214830097) (lf 2214830097)) (node (lf 7315497035) (lf 1004418176765280294) (lf 7315497035) (lf 7315497035)) (node (lf 13429788191944845590604) (lf 81370840072212) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3260741) (lf 1062960569982206012) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 136350381572136) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 109963242962996) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 6124985639985762959368) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748852) (lf 93462515236900) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1204243) (lf 7527172381168909221904) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 927841584434233398) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 1062924286098374664) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 9002812839971183280166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 918844280247222296) (lf 12550643867) (lf 12550643867)) (node (lf 15503843529) (lf 14965571596) (lf 15503843529) (lf 15503843529)) (node (lf 16443547845) (lf 990893079265738764) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 7969876243231931924530) (lf 3375385) (lf 3375385))) (node (node (lf 55528894308389) (lf 12214255656) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928551661581) (lf 1004410480989077554) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 765693307493105684) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 8117477227315245695044) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 1098989367538286666) (lf 155655)) (node (lf 57727112241161) (lf 837769590141796392) (lf 57727112241161) (lf 57727112241161)) (node (lf 925775) (lf 14966128700) (lf 925775) (lf 925775)) (node (lf 17248952557) (lf 882786895388966932) (lf 17248952557) (lf 17248952557))) (node (node (lf 1138699) (lf 9663873040) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 112163608428616) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 972852292208590856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 1098979471933243428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83417800140907063963435012) (lf 9298140877041540218896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 8855365009061525962828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510666272924) (lf 1062924286098735112) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105583) (lf 9002893904764476096550) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 1117010363385823256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5973286921) (lf 1004410478975811604) (lf 5973286921) (lf 5973286921)) (node (lf 108807751488355205487820840) (lf 990902974870536204) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457321) (lf 7969876246530466807864) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 1053937981793255562) (lf 109956800512040) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026183699) (lf 1004421478253002834) (lf 63228026183699) (lf 63228026183699)) (node (lf 16309182643) (lf 9002920916466635718676) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000833945388945089052676) (lf 8855139796094808195088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025331) (lf 136353267253326) (lf 134702591025331) (lf 134702591025331)) (node (lf 136903762043081) (lf 9002758780282980319240) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315284664) (lf 990902974870536228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838659603) (lf 112155286634520) (lf 5838659603) (lf 5838659603)) (node (lf 1423171021246464028) (lf 1135024762163740756) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 843811) (lf 101158828146700) (lf 843811) (lf 843811)) (node (lf 17249050865) (lf 7969822195638356869162) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 113260167282716) (lf 1319067) (lf 1319067)) (node (lf 113813212455051) (lf 122609640030244) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726059) (lf 134148204068876) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 8707854095871248138296) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 1135039055815114792) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 74769206706184) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 765703198936973348) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 113259361976336) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 8855256909476329340980) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 7453313342881852227592) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 134148204068900) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210772) (lf 16912449560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97926681115941660810297348) (lf 1004393985495842824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 909820588183601164) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 828760191998033970) (lf 3227913) (lf 3227913))) (node (node (lf 270353) (lf 9298077833243826683932) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 1062972118746890278) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 6789149498030877360148) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244363) (lf 1098993765584617532) (lf 3244363) (lf 3244363)))) (node (node (node (lf 22541666230281) (lf 12483584058) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213615283) (lf 117659824472116) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632852) (lf 666607515668217864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 93465468026916) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570453523) (lf 8855337954478412857360) (lf 5570453523) (lf 5570453523)) (node (lf 31339772715033) (lf 9298276005921082507318) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605909) (lf 8117450172732132589576) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 8117396146029278461990) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627467) (lf 1080973869248479256) (lf 12550627467) (lf 12550627467)) (node (lf 15503794311) (lf 14965768204) (lf 15503794311) (lf 15503794311)) (node (lf 7986815079) (lf 107756703416332) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 9002956961756329164850) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 13825065000) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629963) (lf 122607492726834) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194343) (lf 801722101559345172) (lf 16175194343) (lf 16175194343)) (node (lf 3539287) (lf 8117513256112264724548) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 8707854110164899299410) (lf 1106053)) (node (lf 57728185999369) (lf 100061195714600) (lf 57728185999369) (lf 57728185999369)) (node (lf 925773) (lf 1004418178778546244) (lf 925773) (lf 925773)) (node (lf 7852679219) (lf 81370840268820) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 79170474541072) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286613) (lf 131954818023496) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401673) (lf 1098953083654012936) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 120952453562404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339626131) (lf 10469212184) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260109995) (lf 1135019264605585484) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297830044) (lf 747678904554258444) (lf 138553297830044) (lf 138553297830044)) (node (lf 2056415) (lf 9002956955159259398182) (lf 2056415) (lf 2056415))) (node (node (lf 87971467575444) (lf 810733698323644444) (lf 87971467575444) (lf 87971467575444)) (node (lf 13490495625) (lf 1004423673115541524) (lf 13490495625) (lf 13490495625)) (node (lf 108807751488355205353373736) (lf 972892974139195404) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309867) (lf 9002893914660080746552) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 112155823800360) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222074355730) (lf 1099000918718709842) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159669) (lf 8707809040083765051412) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9887797112474236461060) (lf 918813493921382416) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 134152768102578) (lf 16107044948) (lf 134152768102578) (lf 134152768102578)) (node (lf 136354006221000) (lf 7453250292487068925960) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410180837560) (lf 972892974139195428) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12282159239) (lf 136347495235608) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 1135043453861691476) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 115454224138252) (lf 1892581) (lf 1892581)) (node (lf 2105585) (lf 909820588183748650) (lf 2105585) (lf 2105585))) (node (node (lf 1269911) (lf 131951865233436) (lf 1269911) (lf 1269911)) (node (lf 1053962173398221003) (lf 129749620351012) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846250155) (lf 801722100888141844) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 9003074058645175894072) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 16174669969) (lf 109962840309806) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 882780298318807048) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028021) (lf 882796790993436708) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842263877932630150) (lf 131951059927056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 8043699249423435006004) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 828737105206640648) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084829) (lf 7231889380094826070054) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269787) (lf 963869282075574296) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 1004413776705437704) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852630117) (lf 97860561813516) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 9002839868166017318962) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 963856087936303132) (lf 303139) (lf 303139)) (node (lf 6241755205) (lf 122606955495466) (lf 6241755205) (lf 6241755205)) (node (lf 139104127590605) (lf 7969741118750436147220) (lf 139104127590605) (lf 139104127590605)) (node (lf 3244369) (lf 1098997064119550012) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79790579942186610048679940) (lf 1335380) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8929061901273753084066) (lf 138550545711156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713788950) (lf 8117233999950018412552) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130775) (lf 972875381952888868) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 8855355968876922372112) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 8855365006862502707272) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369941) (lf 9002920909869565952008) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 882796790993616934) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 963882476215304216) (lf 1286173) (lf 1286173)) (node (lf 117661570236550) (lf 122610042732556) (lf 117661570236550) (lf 117661570236550)) (node (lf 2023655) (lf 6979813388) (lf 2023655) (lf 2023655)) (node (lf 3359007) (lf 1098976173398753330) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 16107044904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129757137707210) (lf 1004410481391730744) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040943791) (lf 801722104512135188) (lf 16040943791) (lf 16040943791)) (node (lf 3490139) (lf 972885278631592004) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 9003074072938827055186) (lf 1138823)) (node (lf 58827831894059) (lf 900822184887795752) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583899665) (lf 1062972120760156228) (lf 7583899665) (lf 7583899665)) (node (lf 16577896691) (lf 7748515297854340235284) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 1116971880478343184) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 13690896460) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 747672308961034248) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554777) (lf 909834881834975268) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98966516703378) (lf 963856087935844376) (lf 98966516703378) (lf 98966516703378)) (node (lf 137451504287914) (lf 963883575726997582) (lf 137451504287914) (lf 137451504287914)) (node (lf 761945) (lf 882786895388639244) (lf 761945) (lf 761945)) (node (lf 1153058960071049438) (lf 990883184466690086) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 120956816408724) (lf 85767544438812) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663051) (lf 1099000914557960212) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 990910671452045324) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 8117513249515194957880) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 113255335444520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119861130453138) (lf 1099000919121363032) (lf 119861130453138) (lf 119861130453138)) (node (lf 66528305913909) (lf 8707836061681529323540) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301723147) (lf 1080943082922639376) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 6789203534629336137736) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266907) (lf 1098993765584617508) (lf 8255266907) (lf 8255266907))) (node (node (lf 13745439023113) (lf 12482723864) (lf 13745439023113) (lf 13745439023113)) (node (lf 17181376672) (lf 122606687084582) (lf 17181376672) (lf 17181376672)) (node (lf 1925351) (lf 129749620129804) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 882798992432857130) (lf 3227907) (lf 3227907))) (node (node (lf 1826967) (lf 783712102706954268) (lf 1826967) (lf 1826967)) (node (lf 1053962173398212746) (lf 1004403883113906214) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 110016824881924623630630988) (lf 909808493555646484) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3547567) (lf 107759119401020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 10940022812) (lf 1171591) (lf 1171591)) (node (lf 32439284441139) (lf 117659421818926) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 990866690986311688) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298276040563618513076) (lf 91266444738596) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1140957193) (lf 7527082309176361648144) (lf 1140957193) (lf 1140957193)) (node (lf 1107986675685277862) (lf 963869282075836468) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675162) (lf 945830694041911304) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 6789203551122010554406) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644179) (lf 1080963973643681816) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878649892996) (lf 122604674154504) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564517) (lf 101159096745996) (lf 7852564517) (lf 7852564517)) (node (lf 3227925) (lf 990889780730888242) (lf 3227925) (lf 3227925))) (node (node (lf 1368227) (lf 1134992876326518812) (lf 1368227) (lf 1368227)) (node (lf 6241755149) (lf 1062972119015325738) (lf 6241755149) (lf 6241755149)) (node (lf 1135039063399416012) (lf 6567806583544469602324) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3277139) (lf 129749620686908) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110510650499207) (lf 16644333688) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482805) (lf 113261912113206) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 747672307484622856) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1098976173398310948) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 9150512881256066826256) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 1117002666804412488) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 8707809033486695284744) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703836) (lf 1062940778772791334) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143888187405) (lf 981897974504865816) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 134155384815628) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 945863679390810124) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522847) (lf 945857082320977976) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981531652258) (lf 837768490630152232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731147) (lf 122607895380024) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 7231952420594004721684) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408225) (lf 8707854102468317904964) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 8117540281008563880010) (lf 155653)) (node (lf 57727112241189) (lf 981883680853491752) (lf 57727112241189) (lf 57727112241189)) (node (lf 647245) (lf 122610042732604) (lf 647245) (lf 647245)) (node (lf 8657969261) (lf 828743702276407316) (lf 8657969261) (lf 8657969261))) (node (node (lf 109960357789828) (lf 117653516222499) (lf 109960357789828) (lf 109960357789828)) (node (lf 33538661834789) (lf 112162668904506) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134423) (lf 882780298319003656) (lf 14430134423) (lf 14430134423)) (node (lf 66528440393833) (lf 990893079265738788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 1134986279256752144) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 927853679062138956) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 9002983960264349253640) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889000144529899582) (lf 8117450189224807006246) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 51131384569877) (lf 131948912214040) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933166948361) (lf 828743699524943892) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 1098986069003108364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 1098979471933276216) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3178869) (lf 1098997064119681112) (lf 1335443)) (node (lf 102816082649227) (lf 1116994970222805032) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026200147) (lf 122609103339594) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 9002893894868871446548) (lf 16577880243) (lf 16577880243))) (node (node (lf 42333143932939) (lf 7600761199080276983824) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025198314593337380) (lf 138552156323916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973286937) (lf 8117315064743311228936) (lf 5973286937) (lf 5973286937)) (node (lf 136905641107641) (lf 1062957271447273508) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691192343) (lf 98959536488472) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 9298276019115222040654) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 1062930883167813644) (lf 876647) (lf 876647)) (node (lf 1056889) (lf 9002812842170206535722) (lf 1056889) (lf 1056889))) (node (node (lf 188431) (lf 100066027552796) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 14965768228) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040960235) (lf 1062970465587003404) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 8707836081472738623544) (lf 3359031) (lf 3359031)))) (node (node (node (lf 107762072748165) (lf 3416479) (lf 107762072748165) (lf 107762072748165)) (node (lf 11745419407) (lf 136347495596072) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369477) (lf 134155384815720) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434528969722038816768052) (lf 1062930883168501780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745239183) (lf 102264245534736) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 138555109113976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374874) (lf 9002812823478508863496) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980598971) (lf 120953259130916) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092846089) (lf 14362001432) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681115943860034904130) (lf 122604673400840) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 972868784883023884) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 8707809052178392956970) (lf 3326211) (lf 3326211))) (node (node (lf 270365) (lf 900805693018800156) (lf 270365) (lf 270365)) (node (lf 5167996941) (lf 1004421475300212774) (lf 5167996941) (lf 5167996941)) (node (lf 13429788193594314358860) (lf 1062930883167944724) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3293509) (lf 1098989367538040892) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271623) (lf 11678277678) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617462112403) (lf 112162266251316) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995510293) (lf 6272559592575707807752) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 882798990016725028) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 7600959357463881646096) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 8855364996966898057270) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241869901) (lf 1098953083654209544) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245805) (lf 828753594928267302) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 927851479636181016) (lf 14698127515) (lf 14698127515)) (node (lf 13893181575) (lf 122606686879756) (lf 13893181575) (lf 13893181575)) (node (lf 134156258156740) (lf 101162049536012) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424537) (lf 882803390479368242) (lf 3424537) (lf 3424537))) (node (node (lf 10773132748219717271556) (lf 12482723880) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59929625468941) (lf 1004413779524010034) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927727) (lf 8707628896098669903892) (lf 7449927727) (lf 7449927727)) (node (lf 3408215) (lf 909834883848290372) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 8117540285406610391122) (lf 155659)) (node (lf 31338833158153) (lf 900819985864507432) (lf 31338833158153) (lf 31338833158153)) (node (lf 647185) (lf 129757338239036) (lf 647185) (lf 647185)) (node (lf 140753663541484) (lf 909808493555843092) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1006739467) (lf 810727101253746704) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 113263120072776) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 990866690986508296) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 107756703416356) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83418980732527781374738436) (lf 9150666003643397701648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 963882476215369804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 1098953083654569992) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 909818391173873702) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 1135026961187029016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028745) (lf 1004413777510744084) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 111057654333452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522857) (lf 8117450199120411656248) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 1080973869248479272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222141603906) (lf 1004423677276291154) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 7969939277134040809492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797105876965343236) (lf 9664004112) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322573461) (lf 138552290541646) (lf 134702322573461) (lf 134702322573461)) (node (lf 136354006221000) (lf 6789167505832317108232) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445854497302812229816) (lf 111057654333476) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5838921751) (lf 5637472280) (lf 5838921751) (lf 5838921751)) (node (lf 1423205656064114740) (lf 1117012562409111636) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 942187) (lf 4026826764) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 828755796904312874) (lf 2105597) (lf 2105597))) (node (node (lf 1319063) (lf 10469670940) (lf 1319063) (lf 1319063)) (node (lf 129207314784459) (lf 122610042732580) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 1099008059235991564) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 9003002001051137835064) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 1135043453861691432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045651) (lf 747672307484426248) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320629) (lf 801731996492808228) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 9664364560) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 7600959377255090946100) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 7748461248061741924360) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 1099008059235991588) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252196339615170568) (lf 819754091852234776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926681115943859833552900) (lf 1004403881100640264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 972870983906312204) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 7231952437086679138354) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 927827290783072284) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 1099000915765919782) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 747678906030800916) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260747) (lf 990910671452045372) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40133852274697) (lf 13423108168) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213631667) (lf 119858847760436) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 7231790284410349322248) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 828760191729549348) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 7600977371862391160848) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 7600977402648716738632) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 882780300735184904) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 828753597881057318) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111115) (lf 1117002666804314136) (lf 14698111115) (lf 14698111115)) (node (lf 15503909071) (lf 122608700391436) (lf 15503909071) (lf 15503909071)) (node (lf 7047274535) (lf 115454224334860) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 9002983983354093436978) (lf 3440925) (lf 3440925))) (node (node (lf 10773348927598900822020) (lf 688168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629957) (lf 1062972119552196658) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194319) (lf 7231925398996240449556) (lf 16175194319) (lf 16175194319)) (node (lf 3359067) (lf 945863680867319876) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 9003002015344788996178) (lf 1138821)) (node (lf 10920940896786378440740) (lf 963870381587218472) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 630801) (lf 1004421477313478724) (lf 630801) (lf 630801)) (node (lf 7986896979) (lf 1062930883168141332) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885804043) (lf 963849490866044944) (lf 2885804043) (lf 2885804043)) (node (lf 64325524332597) (lf 136352864600136) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901719) (lf 6272640657369000624136) (lf 8120901719) (lf 8120901719)) (node (lf 113643491687329514818043960) (lf 6979813412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99516339626117) (lf 918820090991050776) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260109979) (lf 8855401037858544992332) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 801722100888010764) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 972868785957175334) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 819740897712603164) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14564270217) (lf 122605479460884) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 115455700910092) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 7969903268128231079992) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 1080976068271767592) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 1004423677678944344) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 9002956945263654748180) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 927820693310341136) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319124) (lf 16643981396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354006221000) (lf 7748398197666958622728) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056315) (lf 990907372917112868) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 138546786926616) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 9150566962934502342742) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 118753161674764) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 93465468174378) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 136349911810076) (lf 1269903) (lf 1269903)) (node (lf 981897982156300426) (lf 129757338239012) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15772246187) (lf 828743699055018004) (lf 15772246187) (lf 15772246187)) (node (lf 3277117) (lf 909834881834975292) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 1974417) (lf 112161863598126) (lf 1974417) (lf 1974417)) (node (lf 64327135158293) (lf 909801896485683208) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 909818389160312868) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 136349106503696) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 8855355988668131672116) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 8707691939896383438856) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558109) (lf 7453250308979743342630) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1946378251) (lf 981883680853491736) (lf 1946378251) (lf 1946378251)) (node (lf 125907840311429) (lf 1004418174752014344) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 972875381952888844) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 882803388063383602) (lf 3260685) (lf 3260685))) (node (node (lf 319523) (lf 981870486714220572) (lf 319523) (lf 319523)) (node (lf 7315497029) (lf 1004410480452206634) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368016167116) (lf 747678908983590932) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162451) (lf 120953259130940) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79791760605864921497911300) (lf 14362632278) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8929043885775664726162) (lf 102266795671606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1540295949653041174) (lf 666607518621007880) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 16712130743) (lf 990889780730806308) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 927820693713305616) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 9150512912042392404040) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241820701) (lf 7969939270536971042824) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975724) (lf 972868784883204134) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15944730714125) (lf 981896874993221656) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457663258758) (lf 122610311200780) (lf 126457663258758) (lf 126457663258758)) (node (lf 16577781927) (lf 129749620326412) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 9003074055346641010738) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 16643981352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 1004413779926663224) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 8707664924895688933396) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 8707836088069808390212) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 990910672257384536) (lf 1204359)) (node (lf 10994520702000933650442) (lf 918836583665713192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 925713) (lf 1099000917779185732) (lf 925713) (lf 925713)) (node (lf 16846332147) (lf 7969876226739257507860) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 1134986279256260624) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 117661435084876) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 7231871349203642138632) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554745) (lf 945863679390810148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 98966046916740) (lf 981870486713761816) (lf 98966046916740) (lf 98966046916740)) (node (lf 137451504287898) (lf 981897974504915022) (lf 137451504287898) (lf 137451504287898)) (node (lf 1585337443753328672) (lf 909808493555515404) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658067577) (lf 1062940778773151782) (lf 8658067577) (lf 8658067577))) (node (node (lf 120957017759892) (lf 1080949679992406044) (lf 120957017759892) (lf 120957017759892)) (node (lf 50033081294923) (lf 122606686879780) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 118754235842572) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 945857083797553208) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 1080977167783411752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133055269986450) (lf 122610311299164) (lf 133055269986450) (lf 133055269986450)) (node (lf 68727329169461) (lf 9002983966861419020308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301723143) (lf 1116971880478474256) (lf 5301723143) (lf 5301723143)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278171) (lf 801715504489578504) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 990910671452045348) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945346069) (lf 13422362648) (lf 48929945346069) (lf 48929945346069)) (node (lf 565315) (lf 122608700391487) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 134148203511820) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 9002893906963499352106) (lf 3252619) (lf 3252619))) (node (node (lf 1826959) (lf 810733700471226396) (lf 1826959) (lf 1826959)) (node (lf 1679437) (lf 122606687060006) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408036) (lf 945837291111481364) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 1062957271447273532) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 327715) (lf 11208417415) (lf 11208417415)) (node (lf 63225878454323) (lf 131953073193006) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327403610181) (lf 74773770108936) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863540) (lf 1062940778772611108) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731956873) (lf 7600869285471334072336) (lf 9731956873) (lf 9731956873)) (node (lf 1107986675685277846) (lf 981883680853753908) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029609626) (lf 972852292208787464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 801731997163995174) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 1116992771199516696) (lf 6107389979) (lf 6107389979)) (node (lf 125357748953220) (lf 1062972116733624328) (lf 125357748953220) (lf 125357748953220)) (node (lf 6778560549) (lf 882806686598234124) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 97863514685490) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 9298140883638609985564) (lf 1400995) (lf 1400995)) (node (lf 7315496973) (lf 1099000916034355242) (lf 7315496973) (lf 7315496973)) (node (lf 1135037413930598604) (lf 6789167512429386874900) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293523) (lf 134148204068924) (lf 3293523) (lf 3293523)))) (node (node (node (lf 110510650499205) (lf 16912769148) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538930286643) (lf 117659958689846) (lf 33538930286643) (lf 33538930286643)) (node (lf 16577667287) (lf 765686706262540296) (lf 16577667287) (lf 16577667287)) (node (lf 16577781943) (lf 101159096746020) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 9298086833846011674640) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 1135017065582329928) (lf 16711622839) (lf 16711622839)) (node (lf 51132995575837) (lf 9002956938666584981512) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609204256988) (lf 1098969576328626214) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 33537319477261) (lf 1080977167783411736) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286981) (lf 122605478903828) (lf 5973286981) (lf 5973286981)) (node (lf 57731273269289) (lf 972885277557686284) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178789) (lf 972878680487854136) (lf 3178789) (lf 3178789))) (node (node (lf 1035923583015338118) (lf 918833285130780712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1062972119954849848) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 7453313349478921994260) (lf 1974385) (lf 1974385)) (node (lf 3440993) (lf 9003002007648207601732) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3309923) (lf 8707836091368343273546) (lf 548869)) (node (lf 31338833174537) (lf 1080962874132037672) (lf 31338833174537) (lf 31338833174537)) (node (lf 647241) (lf 122610311200828) (lf 647241) (lf 647241)) (node (lf 13577380161132323242088) (lf 8707691946493453205524) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 109960827576454) (lf 702640708586242064) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538661834773) (lf 131953878499386) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164759) (lf 909801896485879816) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926621122665) (lf 101162049536036) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46732801155093) (lf 9150548910053085855760) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232299) (lf 7896134317226884448332) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053652125) (lf 990866691792273416) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105595) (lf 882796793409601574) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 136347495596056) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259970569) (lf 1004403881905946644) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 945866977925742604) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 7453367412465659838520) (lf 3326245) (lf 3326245)))) (node (node (node (lf 729663413244969092) (lf 3195253) (lf 1098999263142936668) (lf 729663413244969092)) (node (lf 837765199679471754) (lf 918844280247222312) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026216531) (lf 1062972121162809418) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 909808495569223700) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 702640712344371216) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593337364) (lf 13825114190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901657) (lf 747672311913824264) (lf 8120901657) (lf 8120901657)) (node (lf 141303956054201) (lf 1098986069003108388) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838675991) (lf 100059182333976) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 981902372551442516) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1098959680723648524) (lf 942183) (lf 942183)) (node (lf 1056881) (lf 7231952432688632627242) (lf 1056881) (lf 1056881))) (node (node (lf 516111) (lf 109961632350236) (lf 516111) (lf 516111)) (node (lf 120410416455883) (lf 122608700391460) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 1098999263142838284) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 9002983986652628320312) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 138546787287080) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610195) (lf 1099008066416705644) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676543674628493180980) (lf 1098959680724336660) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892722831) (lf 109960827043856) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 810743596075876398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 828737102253850632) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1098999263142838308) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 16107044888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97926090784102505085681668) (lf 1004384089891045384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1089999768121016482) (lf 91266444738572) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3178761) (lf 972870984980430890) (lf 3178761) (lf 3178761))) (node (node (lf 2214797329) (lf 918820091528314908) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688581) (lf 1004423674323501094) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091627) (lf 1098959680723779604) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342661) (lf 115455700910140) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133315338247) (lf 12080930868) (lf 40133315338247) (lf 40133315338247)) (node (lf 133602945179827) (lf 113261777895476) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 6567707497755597504520) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 909820588183601188) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 900799095949033488) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 8855401025763917086774) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369947) (lf 7748515291257270468616) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 7231952430489609371686) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 109956800512024) (lf 12550627475) (lf 12550627475)) (node (lf 15503909065) (lf 122607492284428) (lf 15503909065) (lf 15503909065)) (node (lf 1892455) (lf 1062950674377408524) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 9002893911361545863218) (lf 3490073) (lf 3490073))) (node (node (lf 10773348927599102173218) (lf 13422362664) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 121509793849541) (lf 1004421476105519154) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 9002776801278559600660) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 8707773037675025088580) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3309929) (lf 9002984000946279481426) (lf 286739)) (node (lf 57728185999397) (lf 918834384642424872) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583948817) (lf 134155384815676) (lf 7583948817) (lf 7583948817)) (node (lf 1990771) (lf 972858889278554132) (lf 1990771) (lf 1990771))) (node (node (lf 1812045835) (lf 918813493921251344) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412501) (lf 13422461000) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401685) (lf 74773770305544) (lf 5973401685) (lf 5973401685)) (node (lf 66527500640313) (lf 111055640952868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840614172431630340) (lf 9298239956233342550032) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 981896874993287244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 9003074032256896827400) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 945847188192903206) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1117024657037197336) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 1004418175557320724) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751456828358694338600) (lf 1062960569982205964) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162411) (lf 882806689014251576) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 1135017065582231592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 122609640210514) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 8117513229723985657876) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474236461066) (lf 810727101253877776) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 134702591025301) (lf 14362001492) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376776) (lf 765686707470549000) (lf 14564376776) (lf 14564376776)) (node (lf 1121531563521802424) (lf 1062960569982205988) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12282159251) (lf 117653515862040) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656064065564) (lf 1135026961187029076) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 876579) (lf 107756703219724) (lf 876579) (lf 876579)) (node (lf 17249018097) (lf 8707691958588081111082) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 117658213859356) (lf 1319055) (lf 1319055)) (node (lf 120410282221707) (lf 122610311200804) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 747678904554389524) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 1062950674377801784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 1433745) (lf 98967723868206) (lf 1433745) (lf 1433745)) (node (lf 51132995624981) (lf 828737101985054728) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576181) (lf 828753594659684388) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706439) (lf 117657408552976) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 8855337974269622157364) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 7969822176946659196936) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 6789167522324991524902) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 918833285130780696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 125907840344261) (lf 122604673794056) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 93465468026892) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 7969822200036403380274) (lf 3326217) (lf 3326217))) (node (node (lf 1319069) (lf 7896134290838605381660) (lf 1319069) (lf 1319069)) (node (lf 51132458688525) (lf 1004400584847409194) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057823949) (lf 7231871355800711905300) (lf 132507057823949) (lf 132507057823949)) (node (lf 3293515) (lf 118754235842620) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134926016521) (lf 13691543628) (lf 40134926016521) (lf 40134926016521)) (node (lf 133602945163411) (lf 131953475846196) (lf 133602945163411) (lf 133602945163411)) (node (lf 1540295949653041234) (lf 7748299118475156291592) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 16712130803) (lf 97860561813540) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 918813494458548240) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 918844280784126024) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 8707745983091911983112) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 8707691956389057855526) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698373275) (lf 1135017065582231576) (lf 14698373275) (lf 14698373275)) (node (lf 14430101639) (lf 122609103093772) (lf 14430101639) (lf 14430101639)) (node (lf 1958119) (lf 118753161871372) (lf 1958119) (lf 1958119)) (node (lf 3490077) (lf 9003001997752602951730) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 14362001448) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 1099000916571226162) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 7748434233061047418900) (lf 16175194287) (lf 16175194287)) (node (lf 3391835) (lf 9002956971651933814852) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1062964968028962898) (lf 1204357)) (node (lf 10920940896786378440712) (lf 1080963973643681832) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 925769) (lf 1004423676336767044) (lf 925769) (lf 925769)) (node (lf 8255332403) (lf 1098959680723976212) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 981863889643962384) (lf 5033517067) (lf 5033517067)) (node (lf 31339638464533) (lf 138551887888456) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401625) (lf 6567788562548890320904) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 129749620326436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810733704834072708) (lf 927827290380009496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260044443) (lf 8855419052257054507084) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 828743699054886924) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 8707836071577133973542) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084564) (lf 900805692213231644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502109321) (lf 1062930883168165908) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 1062964968028782604) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 909828286778523704) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810447) (lf 1117004865827602472) (lf 61026049810447) (lf 61026049810447)) (node (lf 133605092909203) (lf 122610042863704) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 8117540251321749930004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 79170474672144) (lf 3154255887) (lf 3154255887)) (node (lf 134152566751380) (lf 16912449620) (lf 134152566751380) (lf 134152566751380)) (node (lf 16644776136) (lf 7969759126551875895304) (lf 16644776136) (lf 16644776136)) (node (lf 8389615707) (lf 115455700910116) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 12080021528) (lf 14429905047) (lf 14429905047)) (node (lf 1515681) (lf 122605479125012) (lf 1515681) (lf 1515681)) (node (lf 1990885) (lf 120952453365772) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 138548935098396) (lf 1826971) (lf 1826971)) (node (lf 1053955576194228362) (lf 134155384815652) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1941613) (lf 81367887282196) (lf 1941613) (lf 1941613)) (node (lf 3309885) (lf 945863679390810172) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1122439) (lf 10939924496) (lf 1122439) (lf 1122439)) (node (lf 16107552912) (lf 113261375242286) (lf 16107552912) (lf 16107552912)) (node (lf 51133264076869) (lf 945830694041518088) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664461493) (lf 972868784883023908) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9346855575561) (lf 138548129792016) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 927840484922605620) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 9002839845076273135624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 7969759143044550311974) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 1080962874132037656) (lf 3959660571) (lf 3959660571)) (node (lf 125358017413317) (lf 1004421473286946824) (lf 125358017413317) (lf 125358017413317)) (node (lf 7315693605) (lf 97863514603532) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 909824986230259762) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 1080949679992766492) (lf 352291) (lf 352291)) (node (lf 5167947789) (lf 1004423674591936554) (lf 5167947789) (lf 5167947789)) (node (lf 1135039063399416036) (lf 8707610881700160389140) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195219) (lf 1062970465587003452) (lf 3195219) (lf 3195219)))) (node (node (node (lf 79791760605869319544422404) (lf 14631067738) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8929061900174174208146) (lf 109963377180726) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564384979) (lf 8707529810309797806088) (lf 14564384979) (lf 14564384979)) (node (lf 16577880279) (lf 97863514603556) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 7896134284241535614992) (lf 14161207443) (lf 14161207443)) (node (lf 66524279021593) (lf 963880277192114248) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369933) (lf 8117513223126915891208) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975708) (lf 990883183661121574) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537051025421) (lf 1117004865827602456) (lf 33537051025421) (lf 33537051025421)) (node (lf 126458200129670) (lf 14966128652) (lf 126458200129670) (lf 126458200129670)) (node (lf 1892519) (lf 134148203708428) (lf 1892519) (lf 1892519)) (node (lf 3473695) (lf 882806686598266936) (lf 3473695) (lf 3473695))) (node (node (lf 127005875364007) (lf 16912449576) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137707204) (lf 1004418177973239864) (lf 129757137707204) (lf 129757137707204)) (node (lf 16040911023) (lf 9002812830075578630164) (lf 16040911023) (lf 16040911023)) (node (lf 3318163) (lf 9002983993249698086980) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 8707854113463434182744) (lf 1335431)) (node (lf 10994736881380318601250) (lf 927843783054671912) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12396716463577138528272) (lf 1004418179181199434) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16443662547) (lf 8117450179329202356244) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 702640709391581200) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299813) (lf 119860458373196) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385241) (lf 7453232278088559411208) (lf 5973385241) (lf 5973385241)) (node (lf 136905775325369) (lf 972885277557686308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810733704834072708) (lf 1080949679992307736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 137451504222362) (lf 1080977167783460942) (lf 137451504222362) (lf 137451504222362)) (node (lf 843877) (lf 945837291111350284) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1098969576328986662) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 1116978477548240924) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 122606955348004) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 1062968266563715084) (lf 7449960523) (lf 7449960523)) (node (lf 3309875) (lf 9002956965054864048184) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 117653516222504) (lf 11745452199) (lf 11745452199)) (node (lf 133055538421906) (lf 1062972122370768988) (lf 133055538421906) (lf 133055538421906)) (node (lf 112434676557187077582389332) (lf 990873288862040084) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301985295) (lf 95667175669776) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 7231925392399170682888) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 118754235842596) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 13690830872) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 122609103093823) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 828753594659684364) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 7969903260431649685546) (lf 3260675) (lf 3260675))) (node (node (lf 999887088542466190) (lf 8855247889082935050268) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5167996997) (lf 1004410480183771174) (lf 5167996997) (lf 5167996997)) (node (lf 13429734148749317144652) (lf 972858889278357524) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3195205) (lf 1098986069003108412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 1335336) (lf 1237127) (lf 1237127)) (node (lf 92487031301390908245950482) (lf 100067638165556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 1098953083653816328) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117027414004498612) (lf 1098969576328445988) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715081) (lf 810727103401459728) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685179542) (lf 1080962874132299828) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956382669815962) (lf 990866690986704904) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 7231925408891845099558) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 102260219002904) (lf 10537361555) (lf 10537361555)) (node (lf 125358017388676) (lf 1099000913752653832) (lf 125358017388676) (lf 125358017388676)) (node (lf 16443613413) (lf 909828284765110284) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 1062947375842558002) (lf 3293461) (lf 3293461))) (node (node (lf 1466531) (lf 11677319208) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 1004403883919212594) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399366860) (lf 765693304540315668) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3342675) (lf 1099008059235991612) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79174032212100) (lf 112155823800355) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638579237) (lf 131953610063926) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384919) (lf 801715503818375176) (lf 14564384919) (lf 14564384919)) (node (lf 16577650871) (lf 882806686598234148) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 963849490866536464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 9150548940839411433544) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 8117540244724680163336) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 7453367402570055188518) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 1135020364117164056) (lf 51129505521677) (lf 51129505521677)) (node (lf 7047028805) (lf 1004393986301149204) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 990899676335603724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 990893079265771576) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981061849222) (lf 927840484519739432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197967) (lf 122608700391484) (lf 13893197967) (lf 13893197967)) (node (lf 62129856946281) (lf 7748461254658811691028) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490145) (lf 1062957271447568452) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 8707854105766852788298) (lf 90119)) (node (lf 57728185999399) (lf 1135006070465789992) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198289) (lf 6979838012) (lf 5302198289) (lf 5302198289)) (node (lf 16175194349) (lf 9002839851673342902292) (lf 16175194349) (lf 16175194349))) (node (node (lf 109960827576452) (lf 79167521751056) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325524299827) (lf 136351925076026) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577650839) (lf 945830694041714696) (lf 16577650839) (lf 16577650839)) (node (lf 66528306077785) (lf 1062950674377408548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46732801187861) (lf 8855419019271705673744) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949035) (lf 8043708269816829296716) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944780) (lf 9003001974662858768392) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105591) (lf 8707745999584586399782) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 138546787287064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047159881) (lf 122605479100436) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487820872) (lf 972888576092618764) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162407) (lf 7748515317645549535288) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3277173) (lf 1099008059235991656) (lf 1089541)) (node (lf 1053944579064422562) (lf 927851479636181032) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618214931) (lf 1099000918181838922) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 8707773011286746021908) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 8043483056850111528976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101716973740181) (lf 131955220676686) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426767385) (lf 8707610875103090622472) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315284696) (lf 972888576092618788) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3691175955) (lf 109955994943512) (lf 3691175955) (lf 3691175955)) (node (lf 68723570810909) (lf 1117010363385823316) (lf 68723570810909) (lf 68723570810909)) (node (lf 843843) (lf 91262015537164) (lf 843843) (lf 843843)) (node (lf 17249050873) (lf 7453313361573549899818) (lf 17249050873) (lf 17249050873))) (node (node (lf 10551816850932691550222) (lf 112160655638556) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 129206509478091) (lf 122609103093796) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 129749620686860) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 990893080071340088) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 16040452239) (lf 1117024657037197352) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369429) (lf 666607512983797768) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187076642734132) (lf 9003074038853966594068) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222795) (lf 112159850332176) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 819754093865517108) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 7231952413996934955016) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 129749620686884) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054144109948558278664) (lf 16643981336) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 97926681079912863791333380) (lf 122604673597448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1098969576328445964) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1098971775352242218) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 8043699236229295472668) (lf 270361) (lf 270361)) (node (lf 59928551710789) (lf 122606687420454) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 6567788569145960087572) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162443) (lf 1062964968028782652) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852209159) (lf 12215148598) (lf 40133852209159) (lf 40133852209159)) (node (lf 102816485367955) (lf 12080283700) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 6789068426640514777096) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 972870983906312228) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 8043681215233716191248) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136309) (lf 9150666024534118629430) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869853) (lf 7969876220142187741192) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180253) (lf 7969822193439333613606) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698111123) (lf 963880277192015896) (lf 14698111123) (lf 14698111123)) (node (lf 14430052487) (lf 122607894986764) (lf 14430052487) (lf 14430052487)) (node (lf 7449944167) (lf 1098979471933243404) (lf 7449944167) (lf 7449944167)) (node (lf 3522841) (lf 9002920932959310135346) (lf 3522841) (lf 3522841))) (node (node (lf 10773348921001831055364) (lf 13690830888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130305886871749) (lf 1004423675128807474) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 6789203541226405904404) (lf 16175194347) (lf 16175194347)) (node (lf 3490135) (lf 7969939303522319876164) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 990907373722501202) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 927841584031383592) (lf 57727112224777) (lf 57727112224777)) (node (lf 630857) (lf 1004413780731969604) (lf 630857) (lf 630857)) (node (lf 7852679251) (lf 990873288056471572) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885787659) (lf 927820693310210064) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286629) (lf 117661166649416) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603545) (lf 1062924286098178056) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445950943288) (lf 118753161871396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371454885892) (lf 85764591550488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 1080976068271833164) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763637916) (lf 81366276538380) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056431) (lf 8707809049979369701414) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 10469310492) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270277) (lf 1004421474092253204) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205487591464) (lf 1098989367538040844) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244331) (lf 8707746009480191049784) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 927853678659469352) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1062972121699680338) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867123) (lf 945837292588253204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887797112474035109892) (lf 900799095143464976) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101167217918100) (lf 14630469716) (lf 101167217918100) (lf 101167217918100)) (node (lf 16644776150) (lf 7231889363602151653384) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315055288) (lf 1098989367538040868) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429642899) (lf 131948911853592) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 1117024657037197396) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 111055640756236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105593) (lf 882798990016872490) (lf 2105593) (lf 2105593))) (node (node (lf 1826977) (lf 119857237147676) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 14966128676) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 765693303332306964) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 1098979471933636664) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 1974447) (lf 102266258800686) (lf 1974447) (lf 1974447)) (node (lf 64327135158341) (lf 74770817318920) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 91263491948580) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 119856431841296) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 918833285667848244) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 8117396129536604045320) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 765703200144965670) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 98961684070424) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 112713432342661) (lf 1004410478170505224) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 828760191729549324) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 828760194950823986) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 8855364982673246896156) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 828755794152849450) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091597) (lf 7748380189865518874644) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211601) (lf 1062968266563715132) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926082057) (lf 13825761358) (lf 40134926082057) (lf 40134926082057)) (node (lf 6863008549520194945170) (lf 136351522422836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1540279456911474710) (lf 7969660047360073564168) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 16712130791) (lf 882803388063301668) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 7896125277042280857616) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 8855355999663247949896) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820749) (lf 9002893888271801679880) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 9002839861568947552294) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 112155823800344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 126458200178888) (lf 122609640030220) (lf 126458200178888) (lf 126458200178888)) (node (lf 16040911015) (lf 120952453562380) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 1062947375842918450) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 14630469672) (lf 30239724216359) (lf 30239724216359)) (node (lf 129756131049668) (lf 122607895019576) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040943823) (lf 7969795161945964691476) (lf 16040943823) (lf 16040943823)) (node (lf 3440987) (lf 8117540277710028996676) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 1098993765584797778) (lf 1335429)) (node (lf 1400875) (lf 1116992771199516712) (lf 1400875) (lf 1400875)) (node (lf 598033) (lf 122608700686404) (lf 598033) (lf 598033)) (node (lf 7718199347) (lf 7453367392674450538516) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 1080943082922508304) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 113263388508236) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426882073) (lf 6789149491433807593480) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955257345633878072) (lf 134148203708452) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85771907383428) (lf 85767544340504) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816283967642) (lf 9298276018015710412876) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827023) (lf 81367887151116) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 9002983976757023670310) (lf 1958111) (lf 1958111))) (node (node (lf 120957017759898) (lf 927827290380107804) (lf 120957017759898) (lf 120957017759898)) (node (lf 118760746287240) (lf 1062972117538930708) (lf 118760746287240) (lf 118760746287240)) (node (lf 8255283307) (lf 1098993765584617484) (lf 8255283307) (lf 8255283307)) (node (lf 3506479) (lf 7969939296925250109496) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852390) (lf 1135019264605519912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133055538446547) (lf 1062972122102333528) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867061) (lf 972858890352525332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301739535) (lf 963849490866176016) (lf 5301739535) (lf 5301739535)) (node (lf 134152768102548) (lf 131955757547606) (lf 134152768102548) (lf 134152768102548)) (node (lf 1794139) (lf 765686710423339016) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 1062964968028782628) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 12214255640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2105529) (lf 14965792804) (lf 2105529) (lf 2105529)) (node (lf 1876131) (lf 6979616780) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 7969876238833885413418) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 7379481341585722294300) (lf 1237135) (lf 1237135)) (node (lf 1053962173263995018) (lf 1004400584578973734) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 68727060930637) (lf 882786895388770324) (lf 68727060930637) (lf 68727060930637)) (node (lf 3350935) (lf 972885277557686332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 1335320) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 11677630510) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 972852292208394248) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135043461982863588) (lf 990883183660941348) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 18143082815497) (lf 7379508356586416799760) (lf 18143082815497) (lf 18143082815497)) (node (lf 828762948696850582) (lf 8855364995867386429492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8191345281055680184474) (lf 882780298319200264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 765703203097755686) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 900819985864507416) (lf 6107144219) (lf 6107144219)) (node (lf 112163609419908) (lf 1004423672310235144) (lf 112163609419908) (lf 112163609419908)) (node (lf 7852564549) (lf 1098976173398310924) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 972875381952970802) (lf 3326221) (lf 3326221))) (node (node (lf 417827) (lf 1116978477548601372) (lf 417827) (lf 417827)) (node (lf 7315628109) (lf 122606955855914) (lf 7315628109) (lf 7315628109)) (node (lf 1080994218402152652) (lf 9002758786880050085908) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3227987) (lf 1098999263142838332) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79791760605869320014209028) (lf 16107462768) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8929061901273685835922) (lf 112162400469046) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 9002677715489687502856) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 1062947375842476068) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 8855364976076177129488) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 981894675970031688) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 945830695518486536) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606910172) (lf 91266444918822) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129237069837) (lf 113255335444504) (lf 51129237069837) (lf 51129237069837)) (node (lf 126458200178822) (lf 129757338238988) (lf 126458200178822) (lf 126458200178822)) (node (lf 66527500755017) (lf 909834881834975244) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490079) (lf 909828284765143096) (lf 3490079) (lf 3490079))) (node (node (lf 819750800901554310) (lf 819754091852234792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1004421476508172344) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 828743699323617300) (lf 16040714415) (lf 16040714415)) (node (lf 3375457) (lf 990899677141106756) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 9003002018643323879512) (lf 1204363)) (node (lf 10994736874783047434250) (lf 102260219002920) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 1004421477716131914) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 882786897804951572) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 85771570872336) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299797) (lf 131955086458956) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426865689) (lf 7748380183268449107976) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956283609) (lf 990899676335603748) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 98966516703364) (lf 1134992876326060056) (lf 98966516703364) (lf 98966516703364)) (node (lf 1126002723126591642) (lf 9150666037728258162766) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 972858889278226444) (lf 876645) (lf 876645)) (node (lf 1056893) (lf 7453286339975785627690) (lf 1056893) (lf 1056893))) (node (node (lf 221207) (lf 1134992876326158364) (lf 221207) (lf 221207)) (node (lf 99739700883462732043010058) (lf 122607492284452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255266891) (lf 1098997064119549964) (lf 8255266891) (lf 8255266891)) (node (lf 3375413) (lf 8117540271112959230008) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 11745452175) (lf 119852807913512) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113170) (lf 1099000919389798492) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 112434676557187077582389300) (lf 8707854076080038838292) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956875) (lf 98965710602256) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 136355548954736) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 7969795155348894924808) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 1062968266563715108) (lf 16980599019) (lf 16980599019))) (node (node (lf 48929945329673) (lf 13825064984) (lf 48929945329673) (lf 48929945329673)) (node (lf 680003) (lf 122609640030271) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 91263491948556) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 909820590197129258) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 7379517370382741323804) (lf 2214830105) (lf 2214830105)) (node (lf 6241755211) (lf 1004413778718703654) (lf 6241755211) (lf 6241755211)) (node (lf 13429788193594314408012) (lf 990873288056274964) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227973) (lf 111057654333500) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 548904) (lf 1368199) (lf 1368199)) (node (lf 92487031319405306755432466) (lf 102266661453876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 666607514057605128) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 828755793682972708) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87970662170760) (lf 8855247882485865283600) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107986125593821334) (lf 1135006070466052148) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 74773770502152) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 801732000116785190) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 963872580610506776) (lf 10537361547) (lf 10537361547)) (node (lf 14430101705) (lf 122605478772748) (lf 14430101705) (lf 14430101705)) (node (lf 15906676933) (lf 972878680487821324) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 1098976173398392882) (lf 3326229) (lf 3326229))) (node (node (lf 29139809902597) (lf 12080021544) (lf 29139809902597) (lf 29139809902597)) (node (lf 51132458639373) (lf 122607492366386) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 7453250299084138692628) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 7969903274725300846660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 900799099506311300) (lf 1080976068271767619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 136351656640566) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 828737101985251336) (lf 135804250415255) (lf 135804250415255)) (node (lf 9150697582724241866934) (lf 945857082320945188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 981863889644453904) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 9298140907827865796680) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103053766861) (lf 972852293282758664) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056887) (lf 7748515307749944885286) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 117653516222488) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899512329) (lf 1004396185324437524) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642313) (lf 107759119400972) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 101162049568824) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174565) (lf 98961684070440) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040714383) (lf 122609103093820) (lf 16040714383) (lf 16040714383)) (node (lf 70926084186217) (lf 7969822183543728963604) (lf 70926084186217) (lf 70926084186217)) (node (lf 3514795) (lf 1098986069003403332) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p34880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x357a08ecd5f023a1cd47d1855f07aa3e220f3c535089e424a08ec7351f46357c2a3905d1f4a079c2af8f89211e42143e187410f061efc39d87511d0242bc0e88089003e004c057907d03d605c408e8dfe8e7f166c84547358b6a079c82e85630e6a0e4439f478d8a5e204441d88028e7f16641e090548e6b3e4c0f385b520ba158c00c80130a620e441b983a906ad079e82e8fa50a8e14dc29980551d02074485a90771f12157c01f8fa3004a428c6ff8037217e1e34773856b03ce1dec3c087350e7e200c41390c31f3e1f6419e85990a5d1e3682e8fa500aa14dc74090b520ee3e2401f8025217e428c6ff80370abe3e8c0e885470a6614c485e908903f63ca4117859b03d61dec3c087350e7e1e34413821f218602547cf87d99f260f943ec50bf8c1e18447cb80fb1e9942f674090a31bfe00dc82e8fa500aa42d40e8854703d21e0439f88270efe1cec40a90771f12157c7d190bf0776430c85e8f9ea1871b542328644a17f3a0482e8fa500aa42d483b8f89007e43123ecc7d9076d428e02a853720ba3e9474090b520ee3e2401f802501c207442a3853301de3d3430890a303ca1dec39a879904be0c048618f29045a42fc11e8ee6a17f41747d280551d0242d429b90771f1200fc01280ef1e9a074430885470abe3e8c85181e50ef61cd40788f97217e112c7cf8803067e15ac29785991f260f94862c39106ad430e74081d120ba3e9402a8537216a41dc7c4803f004a03bc7a6861101c2151c2af8fa3214607943bd87350f32097415c80f11f2e200c19f85310b3614bc2b581fd1dcd07960e881e4a1473a0402a85370a622fdc1018ee703f6090c85150c183a200cc0f550bf8f021cfc41390a11ef542f61f28f930c0242ee2cc85bca16b14dc150828b1bfe3d3401e90b181de009283bd0b5077641747d2853321761dec39a87d3216200f46af8dff07920f7c2338f931f3e41dc1db50b1a1761e0c3a087c31d0200ec19d805520ba3e942a38537004a42c46ff846706fa0d22858c0e10f061d043e1877b0e6a1f4c19d905d1f4a151c07780f11e9a3e5c308844f085a0d2423590b0a1773a0401d81d10a8e07aa85ace8100760cec0e8905d1f4a42d401e8dff21061f0c3a0878320f942d6740803b00aa41747d285470a6e009485a87c30e821e0c01d8f7b2173074485bc29d03d542d619d9083069637fc22780f11f2d42ce2cd85bca16314c41bc8374a15f157c740803b1f1142b636b8f7aa1570d1c2e090a98f7e429e4168814a14b17ec12a5097a12e07a20f3c1d30a8e3a0410181e6a1430a7484fc6d70c894276300858aa0bb15747d1909d213e417474085611f1200ec0e8855d1f46151c29b853117ee07ac81b82790406083c7738ccd00a642240fe81fb1e52090c8518dff05123d3416890a5004a03dc85081bca14b166c19d85470a6e14d400a82751abe0c041f0808f04420d1c846d08d0f19428e29b803d004a03ac850c0dd00f9427e2b0837d1f11422629b85310406422282ece810ac23e2401d833b0aba3e8c2a3909f20ba423c1a3505d9d0215747d18089003215847c4803b03a2151c29b85310f761f0c39a87410f1a1e0c81b82031dce07ec11e822f20ba3ca284fc3e11abd42763c187410f863a042b08f8900760cec2a3909d07a60d1a84ec561211e3e223ecc7d908ca114c84dcf9f098a3e5a3ecc7d9104e41dc32286d51f3d426639f88270c89425e14e8f7aa12b19f409a82daa1273e5c848c4c50879423e1be8fa08f8f1f1c846c83b0f75422e30085bca1133b9c11e81faa0ab157c7d18fa10a8e14c4044833d0c0242242de90550741422600c908787ee0dca842c33b068e00d46af50838aae00e4233834aa103189c3658274a0ff114c072810ea0fb156415081eaa0f719f409a8488a0f3070c0d3851b0ee221343fb5077896e13147cb833f0c1e03942175075821e41ce3c0875b903a1d6a838c7c710761d3a41bc1250cca170e0a686950b7f1d943ff8836823f16a42a241198662048c33382c50d2a1e8c426882e810f047c00a8118810b021c00880848a3f170c28f85bea0df03ac08a506d8b66027c1da506b8a46162a075c0ed01d606f237dc4870cfd10062fb84008df31be438286faa0d307741559044a0cf145c2005065847a0952831c83b0f8d418641d878c823b09e408e505f803e047282ec59b043d416e39f87d8a0b30fac1ae48098e6e202282bc3a10f361e4282ac7c710762042829c56106b94146077811c8f371d043e6478790761e1a3c7c79b0bbb20b43c74133825e04cc01245d98bba14cc2ec504f826204b4012504d8d82058c26c504b80be07f20d2c513074a10020d0c1a503421adc18686e10f5a213441f5049812e08fc1164661854e03bc139465b8cc214d432d5047893a126c2468988a08b03bc30f8272a08706ac0d88196a083057c0b183b6a07f06b40d98196a07b3eac14e8e82a0730e1c7dc503783a2079a81ad037207240d281dcd511a560a2c6ba5039a0723a5c13e8f5ea06f40dc149827b051e39e281cc281052e39b281ad035206f40dc143829d1cd540de74482831ea140d673d8f4905163e0a819c41b11c140c620988e8a05f110c22a8e2ca05b0cec22e8344a05740ac8168029005a343a816d02b18be00cc623502b805600c401b8c48a05340a46ce83df203940a61f083dd1b31) (ReplayFast.packedGroup 6 0x45ce0ed9172a24f0764893513583b644d2863c575218d43ee2d090faa1a318a486850838676420a8c5c555218142060ee90809f3f0cbc7cf504d8a064132112c1db044908a60ed8228844f076c11344d58a261352330c1dd0cc141160ee904483fb07640fe41f983b207e2115c1db045541260ed904884df0774137427383ba09ca0fbc1d903ed122628a848884ef077413b427183ba09c213ac1dd04e908b60ed822c89bb144c26e44d98a26136226bc51309ad136e28984daa227076c889507b8a2a41ea41ec1dd107946260209052a30f00f48958114a30b05248c1c7fb0ec720cc3b14f179cfa119c74441fb8aea07ea264c4c9037937466e88dd71e2e11747845181821e341c1a4517f8a7619623f3c7ff0fcd1e9641987a4a2fb45d4321517b82c206428bcc64322ef0d248bac7c310513c46071913a9b9f373c7885173847e025c11450598abe41628b8c5c50b9615128b7c05f0aea0dda065c0cb018e009285ed0bd22910d2619d8348a17f104485f516d88122aa28b5d139095e459a8b4d14d0c15459e8b3844508be116c70c5167a2ce114c2278e1aa2cf38ac2338fe6a2cb1b0428186f49ba3459478084671ba1459622f845b1b99373e8b28dcf08ce3bfa8b2c453089e37328b1c155031145862298fe8a2bf119c2298feaa2bb05ac05f81bca2b71c8c8ab84210fd61fb442688430fee1f8c874819d08e14566391849b09e645240e1880103121dbe3dc876ea2af056c35d91558842130a8a9c6c30631447e88f8e9b1b6e113474f5151807e0d6a8a7cdd11de605fc6a1514d8bd2179c2a2514b8ff620c64198830a293070c279851aa28f337c62d817f18e531c68a38c71030606146234c7198e205fc62c514798d2313c0c08cdca28b014c8a1c03d00f9450611e8226a27f388c7fa84471fd944f67208ffb08a2404a89dc33b007204346838348a27318a489c4f119bae3c442288f089f9338547e484511f7944e607d843aa26f448c2a251358b661512899c3e506b944c6078843ca25f448c893512d807a045c895c01b00f944a628a84aea24f014c0fe51258a26145421b51238ae615bc38c425d83ae0972890c0f1087533d6361831a99e733cc67a844719f933ce22c844d19e5447e88f8dbb089236fa88fc46308a23aca440c729110144763958338a23720343a5c7f50e95446601e8082a22f1b0c18e511582c2065a889c5b3013e08aa888d1032211443e2a6858c84370754047821aa21b17d42f88544868b0cec1a2510983aa023c11043cba2120f2c6be83c71b450f2e88483cb078a3602885c3850a9a0d221e5c3cb221336346c483dd1aed441e1ec83d507863f82882c59b03aa023c8708221220741843a751018e1a1c143575057867a168482b90faa1ff0f341e48ff8a1fb00d487c50fb83aa025411050f98aa60d2a87bc3e10aa6166c19d81d5011e00d4110908d06951f0e3fa87c2a1eb41cc086475d8fea1d72683c7c50ebf1edc3af4ce999ea341c2278ce8a1e714e429d86cca1e314cc29a86cca09715d482550ef820e0622876c70f0e1a07d416f90eb836e092a874c49b0a35439e39586f6a1cb0cec1e98553068d438e2a8802d217143860479054a1bf15542cd81d5011e430410f90610ef5437685a87270e31436e28b851506ed435e09f845f02191f362d080950ab200cc3e690b90fea1e0a3e6c33d0eaa1f3486b50d9812a087a86bc3a1081a02aa3ccc83b0f31435606280dea1a7434c2ac85552001434e75185511d49434607d843e85870cc416150cf83ce1ef2866c48d092a25ba865c02f068d432602c80cf06ed07ee0ec805f048a07ea863c2c7209543162468495130d09b6012904f04da0b6a85fc41b081223aa3c9c84d0f2542f63fc876990861da285ac6bf215f1af42a250ad8b5617e284bc1d903f5412e0ec904aa10b1b0428186f694b323341268a58a0bb17840f7823a8803145c06784008ffb1ffc3fe4f9f8d76056c18548818bce1c6243fc5130d961c6241ec62901f609ca0cdc6190a8a19bc32e4199833206a40cd4815851a119c071810e8f9f153c0f4474784021d0681b873b80e61cd63be81e7907a1d1a08ecfa1023a3334740820f0e6a151c3a0855f1f4640dc3bf873b102a079c7c9905d1f4a42b42cc86010b751d0608e8ccd1d02083c0e8873520ba3e942a39097023a33347c483850e6a079c7c9833d0a8e1e0c3a087c3068e0f246af46b18d861c62356c6b10e0e1ab239ac02d1d01079e0f3811d199a41747d285470a661cd419d833f1f123e5c2af8e811f46083c85783b7098a133c7cf86d507ae1804440887f0e521bc239ac1e7023a333482e8fa50a8e14cc39a8f890abe3a047d1820f215e0ed46af83f7041e40dc39bc77d0e6e1f3c1c583db210942be1dd83e51f3e1b5430090370a3e428e853877e8e6b079c08e8ccd20ba3e941c287350f861d043c1811d199a41747d285471d0207441079096a1371f844268760a1130f546af508581b2180420e47358a8e14cc1a3834907761184227909b076d079e08e8ccd20ba3e942a3801f1abe00a48448f8906760e14851908506921cd40f38f9ea14704746668d5f0052151c3e187410f063a04849c20f206d422608e8ccd1abe00a404485470abe3a047d1820f206e1dfc39d875120a941de36a83e30b81415601483db0fb30364055473587be)) (q (ReplayFast.packedGroup 6 0x1e3c12f47758f2a1dd2944c61f04e14a1e8e180aea50b023c057528386064a062cd9108a4ff1d443bf526da4da07a293ec68714dd49ee08690730f9d49e62918588a4ef157c1f58354a4eb00dc086907303d149ce078811aa4e31584937c39522a149b6321926b903a1e02925c05303ed23a624b924a91c723a420d840911c523a6474840b15e149a68d490368bcb189c2f252678d6e1b82932c09907dd498e0e58196a4c30e04887525f805a082c2ac829700ea1cd40f4525d809600bc03a90cf0689496e3328125038e49660a492578ec21f84239525582da1b2c26c51418e3e4502929c0bf01820092928c1550d6e0c2a927c67b05bd4936335812b0589492e092866508e149263d287aea48f095c31682b4a48b102449f524389f22912920c55b069120063d588009603413c012826305b52bce580841508122bca91cc2ed0246199c162496b9fa635c40c08e1092cb25944c2849912d5259e91c8966a47f060c0c28d1ea47b48ec55e84e7136948ee27284f9135d48e62519238923f139448f4afd838e05324b3d23b15fa12944b3523b892612544b55239894212444c452378cca1a42803c123024a29ea7f0c15d032103e61e5884d1fc20f8480340f581f203d40de52358b6e2b0a57cc4a3093a2be24b2c4a109362592919c03d022d13de27a84f709de2762918c725239548be0b081bc963f058418e43ab82c60eac26d4b019602101458f51e1845217bc8f048f991f2242c2058b1e91f3106c20488f8a45348a455f522d82be46560649194a40f04ac903522b8082046a914c41b11a5489e2d48228a44b100c209840f11c5488e0b08cf4a443187c32e521f836645cc18e521d825619ac0d387a9058505163b887630289486e2ae8658a433012c0f95217836e0b7a90ac101037e0622909c7650f5101fe01e807ea42304b416b4f9f84b23e7a906c4f1038e4832907c0ef04dd483624e91418a36450436f520b858648263d58702a40f19ac1615205a3fe0532901c1670379480626d81b320cd47fe3b18770a3fb055c26151fb806a0d1c8fcc0ab23ef1d5c3e251f58b1a47ce40487bca3e31ca48ef51ed833240fc0cb91ed01bd47be02a9118a3db00f403c91d4a3d703ac08d51e9807a43fc01251e7a1fe01f28f2d1410a35478e01f8356a3c316cc83351998d8246628e5c1c3093a040c8e59148a3bf17ac8eec5cf0c15476e01e811aa3b314cc29f865ca3af46a41a446238c4619fa186c155061947560ae815f00490c36192830ca3a7058c0cb51d1a2ca06548e7c61d224147360b09116a397460c0a751c98ac219728e3c7070e1a1bda8e2c5c123871d5c40d51c18cea1c622f2c6230e3108e62f28238a37f073488a51bd8b1a46ee404877ca37316c4116418b864a062a8dbc713049546d6387831ca3670554186c6b7061946c62d48226a35f200c3f28472a35b202440951ab83d246a63c287c4a34f413c16e48498d9613723bcc51109b519a633585e3825611ca0c5c6b702aa0cbc27c871f03861fdc3fc87ad0ed2209c186830b0312062c37086df2172023c2cd861101c602942de881120c21e64297821f04ba19a42f187788edf1dbc42451a580a6425a8d1c55f06a94686092814ca33f058c26d519d8aea0dd28cdc1b301bd46661d284daa32f462c85185c0a32b0ea40505193874a10028c8c103031145762008254a2b7179411d5141904e1fe289fc7c30eed44be3bc87f6a217025c04f9066a1ff013c02881bca1fb069c40250f98aae45e2874c5eb0c15436638f90d789f2146a865cc5f08a63242861c0fb0c5209d285cc6df0aa21b82855c33b21554286332915aa0fb07648974747805a1d1a41bc497106d41de8b3913ea0af00ac86b502d8e4643a208cc2ed0231047e0ed811e9103154486148538ab24282428c55120ed213e289915c909b0f3c87f484b87c243f2421c02f2215210635f88809077025482b483383b24502416c33b21f1208619d90ca902b168486c47ff806e41f23fac55921711f3e0e887ce8fe300e440a41e383a2078a11cc333047108760ea821c84430754110421f83aa087a162c331058907ce0e981f283e3074c0f8423b866608ea1d0c33d07410b0619882c086130cbc1844237866608da0f4c1d103d107ae0e881ea84bf075c12f434786760d1a3dcc03920590d0e19d834286970cec1a5442d867e10b2215c33f085510c619f84308ee71ee43b947b18f721ec23d5c7b90f551e2e3dc878a8ecf1ee43b341a78ffe069a3b6c7ff0ed91ede3ff87f08ecb1ffc3b2400f8f6e003a3c2c7b70f091d5e3db87568e9b1edc3a647558fea1d523edc7f50fb51e5641087948f1320843c447df90661f7a3d0c8330f411f9641987e4904f210c42047ed90861fb23bcc84d0ef11d0e42687428fd721343f547e1909a1f823d6c84d0f591e8e42687a2903b207441347b3903a1eca3e8c82d0fa11f2641687c88ea320b43a8452f907614ba399c83b0e651f4e41d87d28e07214c381480590a21c0a401c84f0e051de642587028a5f200c2974777900a14ba0d3c777034d1dd63ba81a68ee71de40d347718ee6069a3a1c771034d003e3a1800e8e7b1cf400747398e72003a399c733001d463e1fa83b6a16f07442a890b6a31b01041ae430b865e0c2a186c32f06190e7e19e839e87470cf41d1442f867e10ba817c45d205d) (q (ReplayFast.packedGroup 6 0x10c2415c54707b60e2c300851f0c6a1642414c50702c614423eec20f206e1e0c3aa87dd000e41523eec20f206e1e0c3a5838b25391f6e25a867109591e767238dc31c4e183c1079093076e1dec3c184b70fa61d2c1ba846b08620e2c06c800900e5143e19f80910a1e391c6e1860f03a2424c3bd87990f3a148c2ce859f0b42378c3ed8df3051603a412f87330602012c116823d1ba91f6e7238dc321261df44048781103a1dec3c3820f03a2183c5ca833f04ae1f6c02593270e660ae40938273056e0b8441586850d06482a3edce470fb6083c6ea87dd105220ae1c5858c9053375412b8b950d121a1434186351c0a1c0c16387ab05822a023eece470d9e18fc344932d1c091f6e14e8e128f3b424c3bd906301220dcc1fb83c30741143e2879063102205ca287d087034112c63aa905482f3151c6918d0f1a4a11142588d1f0efa2024107838b0c024a7c2c841738b32180495840658a6614c4013801300222204032817302f2348c6878d250c1e12c43bd90630fa6143c68d859906e60dd41fb846b085a002c1e083a08a1f0edc25b9315085512c685b8d1682f314cc2a38531262e391c0bc8dc2834f1dec81b4179841e183c1ba846b206e069c3bd8e270fa605e41db41a787864c420d0c0910b3243d20bcc4b7085505ce63a8c5f18ee311c307806723161e0440e885318d1019e14e8c6880cb151c298802700260044990806500ce323c624909f190104e636781710a1d019e0e892a72635019630780e50a66151c19f882b00ce04e40e882a1041e07a43bd87830f021f4c3ae8755103a10b4217905720fe1914321846b096e05c40c086cf0d0212c41db850f203a019480141398a8e14c498b860f01ca0cfc5d88e77051a1e7412e825f0fb620a432286430e361adc341931b0fba1d7c83f810d02fe05e40b9818102721b8442288470f4a069c0d0800f0d120b123cec79d0fb71f6c98d40678a8e14c403393230422082498b8e87265a396a84fc29f213e05fc414875d20fd4c6e30780e52635019e072833f03a20a8410780669057183c07293251056083c0f4877b0f061e043e9875d103a10b4217905720fe1914321846b096e05c436784ed0d02143c2588d9890574c9469c932b10554cb616381fc905720ac84f8d2aa65734e4307932501ca1d7c82b8d331a56427c41187d3085a11ac25653298d861bca993c56b24314c96150829f1a554c86990932518b942761c5909ca64b34ec1079323871628a2990c0e50a8e009c19f93211d963434107932305363f72991cecb03a23434033c06703d14c86013931719224c7c0728c9123161e0c3ae810f02fe338a98fc29b19c5019604883cf0e6602ac0328aeca62f0f6c988c38b15d943d61e783a081470b1c13940678f061d7408680a300ce28a2051c0a31461220629a8531004e0054008931121ea22048138ec91b524c5c98ec29b1fb54c5e072802723161e0c3ae810f02fe3f6a440c0e50a8e009c307931720423af40e882a126321ffc21787830f0212dc3ae881d20fe191444081710d9e143c80d53178a62009c00893171d8e0744953860f01ca004498d53178a8e14c498b531ba62a10b298cc1d1254d4c5e98b9319053e3a4a98cd3170c1e039498a842d0fba1f4c3af882320fe191444081710d9e144476153178c1e03940e882a10ffe1dec3c087d3103a10b4321846b0d0212c2988ce431c8a37046398d2126264c4498ac46b06e94c4e14e8e10a623183c8c5877b0f061f4c3aa842d261f002c82a50f58916107c1ba846b20f64c4487a8d09261e409a988cda918b64c3e09f9310a1eb039487a813f261d43d607293111d924c4c87a918aa62709e414482731ee14c46072860f085a1f743af810d04f20a3415082731ce94c3e6858c8d0c1e074421692a7a54e1ffa986c3e1068d4c2e32a86f2a6130dbc1bb8055072d4c1e01d81eaa60b00cc0168c50a60303a4141825f260207aa910c2ab24414c0e2ac861103d20974980c7990ef54bfe0748617085d4bf637792fb8aba197a97cc13f00e9205e2d385da81271a8c32d404d903a205a007c1d30126013400752f781e2045a97ac53325e714fc32b52f1827a0e1489d52ef869642a42de509f88a6183c84f52ed8a6a14fc2ed48518b362142975c4b907454ba61be8346a5cf0e141a352e583ca4b8e85185bca5c301cc88d858aa5bf050408642218606088296ec01106b54b6e30e843aa5b3039408652d783d24b568d48346a5a714fc11652d1805e0d248678072a59f084401787c50f7a1d34404807505da443a966c5390bb54b2e3d28770a593157432b853f0ba54b1e29885390bad4b160778276a587049491b92c18b7e052295fc55d0dde195a788c4671e214af629f8658a577004495cc01b02354ade8eb81e8a56b023c05552b38b66027c11652b1878216f2957d1bb0b150d660088358a55b16841d051bd8a9e46f43e74905920a125444c52ab8e6a40da954c0bd034d028e3bd87830e661d74051810ea54f1f6c3c152a58aea07e293dc037052a04f493d52a38abe0d72950c39122a110363bd87830efe418c3aa90a7074202ac20685bca53f1a0425a529d81b201ca94dc05506e94a660489054a52f024405752958d0e117c321529381f618a413b52918b4e174a947c03f06b14a3685385ba83c7078c945d27f0155088600080030442) (ReplayFast.packedGroup 6 0x155c307844f0c8a45d41a5439b8a26145c1cd8979080625ca1cdd20b1846244c9108517262a0e6c2108c2c92272e4c48b920b1226308a1cdc96f073625da48dc4931309244e6048b93035e06d4289851716ea06440bf891312360e6c48a4917923e0fac60b8b75113614149588c0902fe245a44dd221037606bc28b897d0816101444d896d01be0e4c8628c34a667144c99953378a2a144c86853358a2a144c28b836f06e214e400c83b8a66300ec934834aa65f0f7c1a5495381de046a48fc7110e16247c37a8952a64b44a461a495398764cbc61d85132661247e61d8513264a254c9919335123e139c27c898aa66b145428986510c9a44942578c2d186a1104999c98109ce245a998c98b09e226024a9cc3b0a26254c270894ea65f13944a4532b8c3e197a992cc3b264609e42898b75010e2e4c0c0891b09c2245a991c1af036a065a11cc0bd04714c861c9919aa6371c44385918d2312157c379531380762eba47ec5150a2e2c6420588fc960b08045d748f5a4162dd41f08c4091df145428b8b0511de100c47a4b058a2a145c205841316094ac6233845118864a669758c2c8e931d443a452218a2a250a87ad2ab00ed432e2508c3507162d5239bcb750e6e2dc494c92b121961a043468b67055a06e428a87150a2e0bfc87a916f05bd43d62ae9220a1971cdc5b89299263a4c6c5ba90cb0a9a43d440687c326260d2298ec443262a2dba98dcb750a2a145c5b0820316c54ac694c873716e22dd4865854d0e161c545bc86a708b61a1c958827926364c4c8bc531b8a2a144c306860f16de4c5e078843ea56329bc5b4829d16c14a665af8b750e6e2dc422e8039219615341a487c50f0a2da45b0829b260d1cde5ba90cb0a9a2da494c92b10e6e2d7c01c930f06921ef440490f50d0200e498783490f8a1d7c98b8b79053e27fa98bc55d0cb61974377861d0c3e2dcc5b78b6503060394142810e8e6f4ac45ba873726264a64865854d0a2a06bc0da8513010e12bc0cb86810dde43d4283880d07761f0c1a34737a62a2dbc5ba92992196153428a8b792626113c1a487370f794c5628a851325dd4ac6958931380762d82988c6a922514ac69588b74a61f119c2288b7916de4bae30e9124a56309e494c854d0a2a2d840f4877d0e6f202439b90f4a53f06442845299a196153428a851325322d9c94f827916c200ec9588b5f055a0a9c5bc8b650c224bac2278b6f25df03c421c52eb8a2a1cdc8bc52b196d22d8401d92b105522de423383490f8a1e143fa52b181fe145415a92a78d4612ba94fd29f1686083c5b0529f96c200ec5b0929916ce2da4865854d0a2a144c94f8b5f053644a434086a316f2119c8bc860f0c222dbc8688b64a53f4a645b38b692196153428a803d16c212bc34086a316f2046c14e80f116de183c2279178a53308345b05295854207a293cc68122512d8e8b78b62a417144c28b919d8b4e0ec2865c5150a2e432a8cdc05506e143d62a685150a2e45bc5b1856b0b1a432e1bc838506e201545a1509f89ca274a845c6cb02da0c72843c55325dd185630a86b704bd415e02f919ca01313c431a902d22961a4248fc91f12353d1e39686ae8d631ca43584eafa3e6162a73bc3810a9a389634682070b19378e07a843a9b7306a48cd4905894a241269dc54b2529343604883cd25d510360488599081933c629f822a98c71cb43538c478e26182a5d8c78d0861220620f84df11012e5636084d49103135425c83cd1619211e2d485da908b16a42eb47ff847a489a39bc681095d11ae14d817f20ea07aa1dac5a707690d4e0e887fe86a308f40bcc2290a72425a033c5b3076d01968dd903680c700fc0208027002a004c00885310a8e14cc2b0855f06a60d44032806708a61cdc0318d0d2196317498f918b0efe429c0bc852b08630f6c8454179a3161dfc853877b0fa603940b98cf1076e12dc0bc40638022004c00a802700ce114c39b80631b56114c2a38d3b041e14cc81b877d101214c42188525213910c610790370ef60dd4235877f214e1f4c0728431096e0edc0b98d8e80c700440098015004e019c226844708a61cdc0318ecb1d8a3b045da85330a8e14c44228eaf076e132c423821104123a245ca8e5c908f0f6c1c58a24908b4a64415c757103605ca031c01100260054013806708a61cdc2a3820f206e1e0c3a587550716036403b8073000e040c03180a68fbb0f6c06c80b08e6f14cc29890271d9236a4685931d0e6d1e7604883cf01551cde008879d23161dec3e9878703a203940138013067e1cdc78e804b0e66023c0488f4720120edc25b87dd045e07c429281788fbb004c114473780221cda3cec2011e3a1cde84b822f047a437c7a340678a66019c7218e451b8231cc690931323161dec3c18755253238941db84b71a421f4c30785311089143e25a87db0e5a1c620bcd3150861019e298817918ea317c63b8c4700ce462c3bf877d214e202439b86010a1d1cde1018c61212e08bc11e90df18c5143e2a383db0a3e16f431a927882f314d429985470a6205e4287879d0fba3714714820f076a40dc1fb87368fbb14cc2a38531088a112c3ee8db91b7a36fc1db84cb096e2ec43078531110220ac408884710312ec65bd8211041236cc6d68b9583fa425c12282cf0e321a9425a4881900e2034423c7d30eaa21161ba846b261e)))) (q (q (ReplayFast.packedGroup 6 0x12e497f47738aca436a309c61f01de0aac13a43f997fe0a0c5df8bf317c60b1c83443838ab64c1a09dc3e9241502ee94291f71059003e3098c35001e4bac61680bb0e1606bc0da8715027630ec1c1844117261fbc35782ad032e021a09dc00f0276305c2b085150a2e2dd435a83eb18820fe4020835b06f21dcc0b8916f218a2f1c5ac8b05009600a406c87dd0e931d2403947ef894a145424a8b268ee71c2c0d78087055a0ce21fccb750c2630d4604800f25d630b405d8515035e06d45c9819102fe111c1fc46b5835e06d42899189253d184e09d8c17098314543f843838706146461a43838276305c00780bb0a2a49c42578b590d4604f45fc413b98122ebc2ad803b001e4bac616813b088630d428a84af0d462fe41c1828f098207ac3c187c3068e0eec44d44c1975e156c01d800f25d630b409d844918760e0c28986ef0a0e0eec96a81ea82771304989813a8983156c5d743f9892a274209dc13b001e145405d84af0d462fe41c187f303721c5428b916f07262f1c16e8b59040a04f402592d11726102c834917515c104ee1c18349186a1f143ab87bb0fa6003c9758c2d01762d0438585150e2a144c28b8495094a2c644418b25164e1abc57a8b2909ca30ec283850b077613040b887ef184604ec5c982ad12f2261c5f48617085904ee35a871f092a071c3e9833f01ca04ec21680b90c261dcc1fc870295eb02ec24a8515094a2c9c3e9800f25d630b43288ad9130e10b430b8be912f22e4c08089d1035e06d40c84979801e145482280ef12f1261e00792eb185a145407080e501d22e4c5f4904512f3046c163803d178e28f45828b588fe702ec28a84ad15ea125461a43838a2a0de41c184ad1869003e00783bb16ea0f0c1ed8c2324163102007c00f182e43143f949138a2a0e5425647f396ea003c60b87f318861c440dd870b035e2d644898c2311ea037c1f283e701b230ec62086f10daa240a39ed05b0e79244e4898b5916ea003c60b87f3037606bc06f80d9130e25e461d87170e1623b420483eb0c1624024bcc4df097225e461649878a262ccc1c7840511cd25e661d8b75035e06d498a8b9303260604452491396b22dd40078c170fe606ec0d7851701be036447947f3988614544898b9308be1fca489cc430a2a4c5461684450fe730d43f8c38f0959003e6218913001d1856385871505c24c42007d3131886155c1a587c1103a003c30786150fe2190c14f8c088fdf25743f744c18982056c611895d07d22f5c62090f716e91fc605d8c43001e183c2ab834b0f761f4c30a80e5264a10b23f7cbd7250a2dd230ac0bb0c2a1a0489484a518691856621800f0c1e261c2ab834b0f8220743e287570c7a190c30a87ef18821b5c60447ef97261b3c61d839b04f21fbc0b880868fdf0fa45ba9297184518562898517097213b436a8c231882169c1dc8b75011202ba007c9871886155c1a587c1103a1eec3cc87c501762d0428a8513185a43445f489790c221d7c2ab833b051a1fc407186450c8606fc0ab861504be097427684c3064a048c3f787f30f4a1ec43b99239001e46ca4c3cc430aae0d2c3e0881d0f8a1d7c28a8513259a30b48688be90c22261c61d931517260a343f884f90c891dc63f28770966702ec38585150e2a144c61a86a7094a1254599498798861f0440e87c50ebe155c4c386cf0a2a144c8688be9262a142c5c981710fe1261e62185150a2643445f486110c7a1a0459284af130d4b36621855706961f0440e87bb0fa602ec307842b085e0394966933f267a18f4992c681092e4c9299fc0bb0e161c5417086a9092a4c9299ec0bb267704940e384950e3e4ce68c2851aa59b310c2ab834b0f761f4c307842f01ca039c00580bb085604943e0881d0f8a1d5c5a0870b0e2a144c28b8b1b130e071c24a91290d021aa431e82e109f205243b0874316ea02dc05452b180aa436a489c467089e244c5c9529981be431628a85172189426684c87c0a44314c4966517585762fa2862c05507220dc2596c3eb13b3157c8c6498b87920d2a4c3c5130e161c5461a86a709262caa4bec34b23524c1a4bcd315172525be28a85130a2e0ecc1d8801f0a7e10fa4b6c51313b2139c596495d8a26145c48fc09f0b660ee248dc61f04e9245e1f288f4912b1b3c28540bb817630d491081bb0a2a06bc28984ad122a30b45ba839301be2d6406c88950842224248ac513224a145421c853b0036436a05dc915253202ec289891f0d9e142c0d781b503221c54245870b122e1abc910895d122a02ec48d8c0892bb144c246898092370ab438881b50842253c191895d05f641a418d491589161c2c38a86a7122d244e98a8c2c8707145428b837907060dc402a8b588737144c28340bb81760e6c48f92210e221c2c2898507113625cc4b78421185a449430e86f29137310444d8c1711ea308c1e78b7491eb144c28b83b30762004c299835c913723d41e38c2281770e6c48f87170e16145c4898b931136141430580bb2562305c5ba891b122a05fc604491ba44212342048405186a0e3c4b440bb8a2e25dc2048982817302e405d873292270e6c9108513262a30b4489898b0842261a489c917123e141404386511225245e9108515095e30d4823891a92271c4438586f28737247c489839b07760fac44d8c1716ea14143778035262a021c6218c2d04f2) (ReplayFast.packedGroup 6 0xf7c07380d5183a309c224860f06961eec094852f03a22e9a094c5150a2e15ac0be40d587be003c2a6833b262a145428b809108562cfc618839f08c20e1442180d50f761f143de878720c61d5c40483a301ae04a48b78bc10ad6012c99381f124ba16342c586670bc2048c34284be88570f7c01a84491a1a1f1c1a5439fa62a10aa073c42710fa229c006800f262a039c60e8c3101220e7c215c56716a50e7e98a80d907be118401a854d06961f143ab80a9030a300206ac3850a9a011c06a92d10253083c5d440e78a56148c213887d114e00341ef8035001e153428a851708920d2c3dd87d302522cf461387c916a212ec97f842b085e002c00480e7073e1ae40bed16f177d035e1ef803502fa035c05446b9870a1eec3c383df006a082499381f10da24b3c05e921c873f144c28b839e89770e1459e83df006a1534224834b0f7a20243dd87870a46145428b86b9097645bc5df804b04124c9c0f8925d0b1a4b442c586670bc2048c34280d501ae43f23e4c567114d1d9e3b387028acf145428b9320873f0fb45834129884e21f4453800d07be00d4007854d08920d2c3dd87d30a56148c245870b0a2a06bc0da8715012212e43f8842b085e0024070812917da2ed41cf8b5d007a0e4c2598b130d510e7e3de88090f8a1e143a683df006a15341c2820f0faa1f3c2c586d100ea1c8417992c2825314ac43e8427114e003422483df006a003c2a6834b0f761f4c25c842f085604a4070906301220e7c3de88090f8220743e287570a46159c3e487cb0c7a1b645a687d58a9a0e14107858c8f971a2424583ed0a26496c4b947c98122122c2898061007a1f24341868907da25cc92b814a8f93190c13c81150e7b05c420580a88acf14ac43e8427114e003422483df006a003c2a6834b0f761f4c25c842f01c21f0440e81af036a159c01e873d0c8609e4586473d8a2a1a041c984b28acf21f421388a7001a112400784b90a26159c5a3838515ed159e43e8427114e003422483df006a003c2a6834b0f761f4c25c906301220e7c3de88090a460de42b386d38812161a2b3c48b001e1a14341852b166e1b4a006d3150916003c28a8c0f183630442a5860f0896159c34084b307261d24006873d1749003625c833d1a1a1f2c3cd905b0eee003421747498a2a145c2b5916f17791cf659d800f0d061a142918379089612e4307854b079a02445a7820f0da61f543eb88090f92162c204839e8da716742cf88050fce12e4215842f025211ca368c17d01ae1d24054456798364c54608844b0c1e003c2a58b3b09161cf44118be1174a07442b385230b422f4c58a882510121634101820f041a2ef45a78bf100a60b1c2b4c23d03ed159e22584b90c1e152c19e8d0d0f961e6c40e905b0eee18f4215842f0ace15a436886d3025246ba411c44b0c1e1fc43e98823162b18f436c8bfc8e7b306c98a8c11089612e4385871506f222dc35493151822024428a81af036a145c8b78371177a0044022801b00aa074c5a780290e7a2f84589c2a7161b065c08a473d867a1fc4074873c914f109c43e800f0e161c5435388a7181e306c609868708ae22dc25c89c7a62a304245bc513165512fe25f84bd21f9229e38a887d0e161a9c213800f0a9a00d44e3932f0f8a1e1445b88a70d0e2c145868b550412012c86580d925a12c3601e8bab04061f3c13c828b12a62f92582c5150a2e45bc5e148b7938e309c38a870b0d4e229c58288b70a762c32587c03d00a6020a586c5150a2e4c22582cc390a2a144c6188b038972124c59249c788c2115461c49878a2a145c8b78bca914f229c6138c3908aa4c542898c3111fb12e459548b78a2a144c98b48a78e221c2c28984611656139437a8b30913703bc13a442790fa109a3b9c51506f212ca213c42700662eb2213cc3f262a30ac307800f0a96308404888a7116e226c4ec8c15089e0f2428a85130a2e2c2c5868b030696109c1ce87730f7522de98a8c2b001e1c5c38585150a2630f41e7860b0c022c545898421161d229e61f800f07e24c546158c21114e3054020855f06b60de445b838f186522de22288fc914f0d041f6489b83a22eb2440d16f178921f6007889b114e261c4408c1507da21f23b9c33d0ee521f61e48035001e15349758c2b01220cf428a85130a2e22dc5858b0d160621f41a58425084e0e743dd87738e6614bc0228772916f0f249758c2b0a2a144c54e8421153522064c38091079a0fb4440854d006a22dc1be83470f8a1d5c27980ae916f0f3445b4881879a4bac38881af036a144c60884b9110213cc0cb89c695eb16a42ea4987a5d630746108c0f07be11241f688b7835e06d42898b0d09ce065c4e248a78ac201041ad837925d6003c4c389d1114e30ac47e8c33001e06ec28a81af0a2e12348b790c5178a037c5ab820901b222da47ec091067a06ec28a81af0a26145c8b790c5178a037c5ab81d30096082447e802901b201cc47f8745084e1cca453d2eb114e146461448a789722b8422088a701b243145aa48a7837606bc94c84f3114d2b8625c81bb035e144c28b8b1b08164a6447f49d1983e146461049878ac201044bcc38f06b5229e0d781b50a26065c453489ba5d606ec0d781b50a262e445c58193171a12e444189d3089211045c48b8f24e22d1406f80d9114d220e5c88185170d1fce2a790c08fe3)) (q (ReplayFast.packedGroup 6 0x4a45a886b9218a303a35cc54907c24ba2094c77d101204a42a4820f213918fe1c2882081cf003c6138bff262a307430785490dae42dc14e8781103a191431f84450d02039a342c7c50f7e1d5c85380af0b8205c444a41f18ad6012c10481f0834315245a881731022206483187550342102c3ce463d806600a401a8ba5218a2d1a0d3c1a700662eca0d3c63d16b6003c0d387c50f0a2ecc2b4c54f2125069e31e8b5b184a15a40078bb3041e153c0d3859f01220cf40e8854f0e66038408d804118320f24973463d8c7a3092341c54f206d18f601e85692572003c01e809100fa034c1e180ab0eae1f148628c190c1b1534974456981220cf498a8c2f001e09e42b482a717662fac0e880330fe603a43bd87830e661d54022859f16b600f403e80d3078602aa2cfc5150a2e012c2ced16f179115a613c9315185e003c0dc871517f616741558c0b17660b6c5f581d10a9e00cc3f980e90c2e4c043bd873306061e640228bd904ba0aec2b48bc88b3b2fec13c9315185e003c3858715188a1aa42a5860f0d122ecc3f98781103a190c2229129186d14b61c292ce885701f45a3439d8a9e10aa1acc00d01aa2cb4007839d073e0d64215c54d17490e7e01a8ba486b3003406a839d073e1f14007875708562cb498a8358897b16a4115442b8a261bbc215850b077605c40578091174d0e7e1ce8b2d262a2e941cf842b0776109a215c5130dde141a213c00f25d22e921cec39d165a4c5400785130a9e00cc21386ef0a0e142c1dd817108561f149748c0f17c22ff40488283015e49fc3f9442b8066153c3ab8785015e40dc3f9809107f3083410183f8884f00cc007854f165a109c6138c1b01220f241cf87c50eae1e14055903701a6080c1078bcb228a2d72213c033001e153c1ce8b2d084e0e7c3e287850fe60a741458bde884f00cc007854f03a20e74596870b0e2a303c608874917c20cf404880e90c2e0a2c3f9877b0f061e64399852f0f86097c2c985a106022f4c4198bbd0406012c5a784270ace1a9a1cfc42b073e30742278c26873f003c38585150e2a0f241cf83470d4e0de4256442b87aa0d2a214c56b084745bc5cd439d87464cdc596800f073a0d6628b8ba5176a2ea45d3854d006a113c04883c913162a943e2875706b10e8e30f82ab25f90e7e1e4839f068e1dcc211439f87920e041a3439d8066003c2a780ef266e2cb41ce839f054e10ac1d18203041e2ef45e58bc1177e2d241e4844f012200f44c581150f8a05c43ab80ae87470a9c21582e1266e2cb421483a28857187c97e4429801e153c01990370f061f0c17d84278a2a27b44f984932252108e6098c1f187230a4227898a874714544f682570e161c5483489e10cd604ac90387a90fce11cc24584930d4e27ca1cfc70b035e0ce21cec5150a2e45ba1acc40b0155075e8fb834682fb06bc0da8513253d03565c5800d001e06ec0d780d502fa2e248628b4503ae2e5c2af83eb06b20e3c5c780df01b20f0c446849511dd0d6628a851706b20dc20ebc5170a2a45bc5be90c5168a012c1048029122a2e340e98091067a12fc2a4859903ae201c84e41d78e6610a4297417d801a2e2c06a85170a2a45bc5be81d301220cf400784bf0a9a00d41e480d7068e1f0c0eb8b970b320e743bb86cf0c1a44945c6842302f9075e01a854d01ae0d1c3de88090f8a1d5c28b851522de2df425f851303ae162c1cf850b02e2106c054439f81ae153401a83470f7a202425f85170a2a45bc5be81d70b1a1a043778b990d0e44a45c7439d8f7e429c1e4854d0b3218042dc41d784062dea0bec00d1716003c1e480350a9a0d2c3dd906301220e843e287570682144c2da83ef0e7a143206bc5150a2e0de41c2837100aa2d1206ac1af036a064428980d5171243142848b45001e1c5c0dd870b035e144c1f580df172e182c06c8601120d035600780d5171e02442a6803507920e041a387bb20c60e8c2cc8b97171e003c38587150a26142c3778b990d4e1a1c22d8b2a81ab145c28a916f16fa02442898567168a00a406a8b8907920e1406b854d068e2e643dd90630a160e8c377817c81af152c025820900520e141a387c50e9a4a72006c00f0a2a06bc0da851710fa00345c88b8b166a064c5cc833d01220f342a5839f171200d4230932f0f761f143de878720c61d343ab8809084e122c25f81d7074614b42ce859f22de159c5be8b4500960e1406b82090e66443c03a81f3024e1a0c34486850ece05220ebc4bf08c2152c01a932f0f8220743dd833d166a145428984b9097a2e348688b8103ae184421586830d0a14bc2ce839d100a1f9c23685150a2e139c4e644bf8a2a145c2b5916f16f910ae308863d0db22e1a213cb9917222e24230800f0e161c542898b8f0d4e1a1c2138b2a873f2e64007870b0e2a0e7c5c786a70d0e115c45b842789ce275a1cfc915171a12e406a417d8b322e5a06ac1bb035e144c1c790c5168a037c1c5839e801b21f4213800d01aa05f4260842a89771454256442ba62a1c2c38a86a70a32144c61c8c29089623f20bec42710fa003406a931524f205f21cfc0d911cd05f628a851302fa30e46188441160505f600786871852112c57040e7a252307a06ac9d1262a3074613844b00821c4438583d912f2157c3788c2507e21b54588400d884e21f400788a7262a003419d854d006a) (q (ReplayFast.packedGroup 6 0x145428b916f167112fe28e8525097d15de2b58045160a0e6c28e852501aa10a498a863d00761f2c4c3844f097f12fc8bc83490af246aa25fc51d0a4a15dc2bd926c808b12fc2b58045130e1a1c24587150e161a9c3ce8984897f1c54245870b008a1a9c3ce87ee808b15ac022842da5d61f2a022c79d0a2a12fc022849515b1011621690c5085215ac3b9851d0aca00b410781e90f061d2c022410d806e043225fc42d0f3a0e6c2b5851d055a10a425f803701ca1f9c086875b0f0207a410787d68fcf04fc3ebd0c50ee510b63a483810f3a15ac3ea851d0a4a039401c913b06921eec3e9849508591e762b5879d0fae261a3cec56b088a117c3ce87ca8faf15ac97587cb088e1f521cdc56b07361f56006873c8f3b4c5406a4777a2de2eda1cdc39b0ad62c143a381410e2a1c2c357868d0a2a26242468984873715ac3a3851d0a2a1e7499b85670ee60e6c3e584ad0eee039422892f08f97145428b916f17810e6e1cd80d48f9308340f4479d8ad61d1c1cd84bf0ad614742b285150a26145c8b7836f21b6159c5db8b4906f20e3c00d80e3027a1d2489d845108722f02022c5150a2e0dbc86d8379008a01d23b9c5150a2e45bc5a4439b8ad61d1c07f8429041a14543b39129095a1a041ce839b0ee600ec3bbc38f0e911dce1bc851d03d21df440486010b211d9e38585150e2a1aa4257474f8a2a145c8b78bba8e8f145428b916f17711cf628a851716c51cde15389528d73080c1078b488d0b00ec95b44298a2a145c21440d781aa003406b8b728c7b1a8c894459f8a2a145c8cd44ed89da09f41478bde89db2fbc1418bdc885703bc5b2439d81aa4c542ae800d073a035c5b58b6f16e601048c483e706b62db41c78b7108822b821cfc493094a25421cec00d0e6d069e39b8b6a81af1cdc5968b6a81ab2d7c006c00d12ba035c06a920b07ce2dec1cf8b9d034e144c28b85a707720064044801324160f9c1dd813b001e0e7430687c50eae10ac05481710a26145c2d383b90863007c00981168857034c215442788162aaa1cec3bb182a2ff40c292850eae1f141dd800f073a109a0d3d20b07ce0eec09d800f037606bc0da806101be069c3ab87c50c1a305406c8bfd032e061444f41a781b2069a1acc185015d069e90583bb2569035606a80d716f503561ac80d7001a003c06a8bad034e0fe628c8baa834f003c4ae8b9d01aa2eb41fc8ba50b36152421888190eaa43840d343f987c6166c0478549067600d41fc8bb5262a2ea4224884b21ee1eec3e287bf06021f4c3ab90a70c2602bc2e08b9f09da4bfa06ac95d173a245c06a8ba48b3b0c7430940d587c200d42a492e90b36023c1f0803501a914be8f9910e884b0e0493091f3068d0fe619d846110a242a442543599766035e006800f07f21a1406b8b9707360d6498a8c2e8737145428b856b0b390d661ac803307362d6c2cf820f0ad21e0c3a5929c8737144c28b81d10a9e10941cd859307620eec1dc801f00260d64019852f206e1e0c3be875510124ad420d858a8a5f0eec019820317924514069863d2569109604780330a9e144c28b874f0ef640dc3f98569040609e45ad8bc9007a451406992b5014e0eec0b8905f07650e6e19f90610a5e442430b860f06022fac3098c4486b30de499a40d78d0a0fe4007854f03a2166c1cd84bf01ae2e3400787170e16182c212425b80961d1a06bc39b0d0a00341fc800f0e2e1c2c28a81af036a144c868896f17020eec06b8b8907ca2e440c986010c160d644d840d7897e00cc2a7833b04b6035c1a3425b8b3607443dd87c520c214bc3c2928104b6462a212c33f0a2a144c3008bb1156e109455d439b8d0a003435c839a8de31f143ab92b48737144c28b83b3003e004c00783db0b36153c1cd877f214e10c21cdc59b0066153c0d781b5231609e437885c10d9e0e6c58646f190321d54942817102291ae6342859b0066003c2a783bb0d7205c437846b987761a142cd8033001e153c35c86f1a50a1d5c40d84308d7300341fc86850d72166c019800f0a9e1c4438585130e7a1bdc60286f109ce2af239ec3bb07ca2ff421890a925d11bc6289923a8d73003c38b870b0c161ae430089b08d73166c2a784311022206c830878525020c848c54685801a25741fc800f0e2e1c4438581b516fe2f6434286b9063a2f44305860113622a1419283210a3e428c8c546d184f2021a35cc51307760f8c2848bd48d0b05c4019854f12ba1c440d781b5032e0c745e886850f06462c85b828317b6184c5e6468592ba1d543e1868507760f949748bd28d0b2574289851707660ec40448533015e46341f08bd287f3003490583bb0066003c2a786850f8a4ba41fc46858a26003428b85a70772007c044801324160eec09d8033001e1d5c3c280af0fe609e40b8811511050fe6289800d0a2e169c1dc801f0112004c90583e70276003c5c48c1507f218f63aa87830fe609e408d43f9877600cc057818517f90d6628984e71575069e4898b4683430d2c073d1f7015d03562898684801b003406a8359034e039c1e78599012218f400785490a260fe436785c110321d543ce80af02e214241f780d9218a06821fcc00d01aa0d640d3800f0a9218f40738091079e144c2858171105602ba094c03d2256046a073c63d001e069c2a48ba701ce04a481b83f9231504a600787830f86) (ReplayFast.packedGroup 6 0x4144ea4bb9a09a2ee44d0504d8202040c533500988364022509c123024a284a822c2fb0d51402620488c89d5f1c8c5234ead8e3e13c428d4c23884211c20a6d09b029902c609182ed184602c20c9c01f02be064a73bc1b105bd378e09189009a73136c26a8167087534363328472997f048c0a44c4380760d2a620c0eb026d30ee33382ed0d2929ee34892370cce29ea61ac49d094a2aca619c02d21e930be1af85f8985b47fc0a44c2581ee06f22e1c6670246170a611c5bf0299307636d86d71f55305e0b681650879303e2528723029a16fc3484c0b826a0b72604c03b03d12fe601d8bf8980b4a343bf4bffa042366c1f08ff097f703d421e4bf9a4d2275a5f9c03317d24ad25f5c033015a2fa693f903697cb100c5194be3926a48c4533419d806e40da0a7c70f0e124c2a0a5c14f033a052a573c19f03110fce1f989e695930a842338818931b2b5c20588de92b325645378ac905da25524acc98d05e60b9c4ac498d95ce0b944c64be1917210244594bdfa1860b7a5edcea31a720f247564b7596ea3a8c1ea8d38965f2cbc1c4837b19052cbe644837f1d392be657c898d093a2cba5ecc05f212d01de867807697af012c5c948f791ee100c4784af9894a126c4c1496595f225925e9c71b0c6e1a425e8c229179b004c00c80829797124c4a14bc985e6277a5e3c02b19052f1617682f513c12f0e0828148978303bc1394bbf93c227cc1768920977b1aec8974bbb94ce2ad431b8ab2977304144d54bb78d4612d25d8c921092a27b2058c6670d2902b6058800101592ebe1538190972700bc5c94b9ba27e420a5cbc40b154d2e4e0398b8ba19e20825bfc1610635207e418881e96fb2df474c83cf1a592df61f083c71a5d2dd61e983db1a592d9631d863915852d8e079827296b3072c0c84b4980aa0dca5a0ceaf068d2cfe0bf89b0967b00641144b3b813608a259cc89f11860c9446a4071805a01c2212c54d08492cde2aa92e4966b185c9804b33a5d6378a206c3c108191f361e187cc9663154c8554359811e0d62595c54921392ca6145930292e71c6c4b947dd80521f72592c71f24192c7624990a09107070c44148198ab62062216c54f08592c6e01990368a4f00dc293498b806a262a58cc50526352c562b58e7682e715240b94b1386664aa257cc4a515f12c36199905c93af156c4eb4569805a15a2583c209264d2c0e01d930495c30c9492843ab8a020eaa555c4ff2331212e19d884a90870cec421481583aa205251ec5132099275e01d834693a321bc202886a8c7f153431f49cd8ab6118c40c4997881628ba4c4c08f0b36087a4c3c4c5076d26062a18367004925f60e591ec92f301541c991188f93153401d87c892ef187c154865c92e7126c80449018cce0b0a471c90111c525be0b184d8925b0a5414c8c908c571c4c387862b2299244e3628912922b01741b8491382c610cc28084d8920f16ac1dc4901882e105420288f691fb15b41b948ef80b206f2475c40f082e101447548e7882e105420788f0916f22dc6f782831b7922de14d82851ce1064e08d819280e308049558070914f179413a489583b215d485a488389ce146a43ec49d09e638d2428cc89197e0a0c66d482b884213ac71642a584b20a92412c5ef0a89208e30f8656899b027426683b6903300ec4be48058e4e1a9a3f8c51324051fbe0e590d48fcf073419c4773888e117c22e877318351f86150828d173d1f5e90583db18791f5615482728f971024545479d892628f23bbc61f01451dce9758c108e9f00dc83a81e88e930a544ef473d801a2daa2bdc00d168515e651c8409148115de20489968a531f844174527852a07a225fcbad03062e8a235c46b173e0a6c5ef446b85120a145d14429963a102c480417d87d605f21cdc459089a30a2070c0e10735108e4ae87110e1606d428985170dee0c742d38275003e0ee21cdc5150a2e108a070c7d50a2a145c2358b0501c224543e5845308a2261c8b78bbd071e158496e837081c303842358b0508521dcc016820f0a9e149c0f48781103a49ec3a3863d130e0e6c93c864281c3039407180e10f9618a425f452788d62c141508295130e18f43a3446b88521dcc09f820f0a2a24b4246892a81c3145428980e101ca10fc3e544298a2a145c8b78b9b08524bac29380d50f96039428b851522de43145de8567160a11742a680390e7a11ac5dd452781fe1f52214c70b0a2a1c5428b898722de159c8628b050d4e2ef4343845b0fde26121cdc5150a26183c30887cb21a212fa05cc0e5088e4b7a022c5650ad601149588772808b01141078428808b01141cd856b027e02e407f81af036a1cf40c8817f121d02e62b5874e808b01142b580b9130e10a414e874e897f145428b8776817315ac582863d0ad601140dc85150e2a145c3a38577130e02e406a842904fa45bc16e9069176d02e62b58747027a15ac2bb898704222c1425f8749070a00bc2bc851d0a4e14a4289851725d644a43e5868108a203941a4897713021eec3e287bd01721d7c3a68809021601d42c8815709ce01243929078897f159425f4577808a0a5c214439b8ad61f52022c56b0aca0114582839b0e9212fe28a8517071e0dba216c20f03d10e6e2b585770736119c228842d130d0e6e1cd856b008a2c1425f89870d4644a458244bf8aee00e425f84288af3))))) (q (q (q (ReplayFast.packedGroup 6 0x11842248cfa9947328c64582031a094ec620489a8a75f34dc1008d44a75b073c88e53ab8e1e1c2437a53a987d6157c9014c4b9896080c62d53a79a6e082469353a59d86082472b53a3881221da9d0cab108122a929bbcdcf04024dda9cfc24d039e43549c24ed58ade073c76a51d78706156c01d91d6a73b459c760907722ce110c75c4eab8aae3b22729ceab0412394a72dce5b04123b1a6fecdf91c0e113c6fe513b81ca114489d539b870646a44eb5349856e4d241585399a1162132813c2b7058e0ad2652c54f204d325e9cc8c97191a31e41038c7e992f325c10681ff1949325e64b8cd0a7334e641088205041639629ccd3991c9a08247425399841e080477553978aa6153476353958a9e15542ad8ffca72715bc84b5391840600ec8de538f8e1e1bca9c6c56f048a425a64bc203192d4e2e2b59389840646f29c3c02f21f14e162d1856d0bf14e0e30790f8a7034e0423384511f394e067c884531f0d132638b80f5087a132421d537fa6fe31ac636844f18ed4dfe9bf846708a233ea9bfccef08a6339288cc4511d711cee100873a932f0f4c4cb50f5a23243d4284537d9d4239441048c82a6f732dc1018c92a6f3183c32247c78f8e337c640820319311f1e3e38e930412393a3e3c201041e3bda1d0c7c707414dde6e782091d92457c6e053759d3636dc2298ea4a6e7008c0ee936f822e0ad288cc6ef0a12137407880fb056901c602580709387105443b49bf8caa4dba4dbc9c3136e44644df53718e1e1c24379814f26df19348a6536b804607748a9816ea6cf3b9c7d0820919992bc6208840315e14d16512841114553b5e32888049dab09140fc82f7223939a670f837f18e539267348209041e3922734ce6904023b5a65accb519be0df466b4cb587160dfc7dc473b80961cea62bc3790d9e09e49b6856d26d2315c0ed85ad044e4d142a24c5798ae32d4699936b1ccd32d69b38ed498af315c9b58cb4a6cf012c9b34ed59daa2fcc6a1536da0423c5475f8d010096153c39d536b97e647140148c88a6d315542a48ebca6cf155439d53659b7a04f4740473b805a1cec0f4536387f642b203bc821005e01da997c1dd265d4d8615486f2a64f18a499341e3811e078a9afc03718d54d762ad8bf2a38b166c04791c501554d6e2a990d2a6b319542b153578e1e1c2437b53558222483282ec2ed20b94d4e55084a51279132638b907b026a13229a8c71701ea10e25fdc71717f54d3e716844f1c394d362a78bf297f3156c5fc534b88122baa9a4c0ef022d4d1e617934503ba20929a2c269185d08de1628795046d4d0e282887d9b72498a40fc10310f9181640f8604a6831bd499fc2ad033149b6210900a964f19443544985964e12544c24bcb894a2f2a617d15324da33d2612c1ab036e037a3b7c717109a03ac15a46e18ede1b82426cc2504ed1ec62b68c2e8f431e841524703865e199c17382590e061eac3d883cb9202067c18540f9879603e442683e307be3f928c8c4fd2321435e38d84a521ad4cf617984a515cd4ce632682b49eef3dd47c083c71eed1e9e3af880e8f2b1e543d35335884238aa7a4cdf71e920a2473d532f984a0092993c0fb08794c9691288eb11c14b3613092cd06354aae9558074a643166c598531ba376079268fcdbd0066347a4b1c41512c5427627c909c975f05845d7831a984b1c5c0798c24a62f14f42a085f8a62715b41bb531186be12ba985c3c91c414c1e3c38b06a60b187c1394741805a1d02572c6650cce2b92981c56d06dd4ba629892e8a6030a147a852f19f0637dc1468f48a5d314cc2fc49978aa62e4a459c9971166100c45852e78022004c06852e5880a22ca96fc05906e54b762d68228a5ab096490352d1813606f2967c451108525fe249897ea59b06c416d52b785da4ada5dec71b094a13d428d4883977a220a961c4e702ae41e2960c5ad044d4ae6092866523db127c17991eca56f1c6c0df849f020618d482e52a9820627fa4b1c40912c54a768c2819f22b3040c8ac4499893a126449d486b90d6151294cc1ef2499497638f925ca52f105c884528d8a7614fc2fc505d8246199c82e527b85b60b64098909696770c6459d831aa4db05a41144ae78e3e040427c8ae6a4cf199c60751b38e46499a61ad1b3186a251a933c1232309498648383eea1df055419090eea4bb071c24e810509e24ce292dd1830a35495e0e38972a4a3168c2ea523b83b2077416c5231a2961a4a573c1bf0a361fec3fc87630ed22b9c0a4521d8e1e1c24379520d8e2e063408992530379480e2d185d6a3ff00b439d8568904b17cc41251f38e2e03ac08b51ed820a18e482e51e583ba18a42a251b3893630d44a051af90ae15128d5c8790a89467e14f8ec0a3330a347385185893a071c0819185229145e61bb805d05bd45d62bf858513e144fe5dc89351282041c48846978c3a1972349c6970dfe1a4a234c63b020e11a2892c6390c6e291288cc1ef1b9d44264648405118943de04b8228a1eb10ec26e50dba4260b0a867c1051331432e84d8afc8edf1dbc0c450ab8c7629ba850c6370c6a27fa84ed1e524cd420e8419093881e101454b50839516100c54450758a0a1bda831c503233d41769608690a0b7007c00d80d0a09b04d416f411983de04624cbc413132d04ae0958470937b416c82689bca0b704040818adca09b) (ReplayFast.packedGroup 6 0x1ca430540bb87c202ea9b5c11303314d6e2d383b8a68f15c438c5125a24a4d1a9acc55f06b54d462248461202d4d1e5378a430c76292a9a0c1d9049546de8db82dea0e700dc0f48109a0e60422997cff7089a3faa979c55d25e61752933c61d086d49869e08ffea41b14c429c85d4a3e70154040516b80820d5a8b2c5a50ba943d638787050c152f7e09a907b17b22f7a831c0e1001d2c762708b1ca08f156c9cb50038b6a4d6a6f1c2ed1bc510b6016842c9fcb155458d4fa78d82418a605c67d18152f662ba8bd887571b241d54ee980aa020a76bcfa11d02080c7734b3f967e08341038e54967f3af40ff8f128c072cfc3014ed59daa0f4c1ed8d5a9dab3e3c1ea8d649b1b1c8c28d4bafa1520d0a556cfef1b320f2480149c18de20d1a010c02127592616103820d1cad25fe77782031d1113267748fa704063a0a08cc0150036020a010c253004103f68238985094a25fa010c021023203f45fd84c90caa193441249b79282128c54640218992195408c80fd22a200849ab8bcd210613fc930411981fa0e4408c4883928212545564717891a12744a1414f8a8a46bc24a88728233046401080fd0be617bc170806126b2132432686510a8a0d7c43c91af10ba21dc43987230b02071c41b4119938203f403d802105c2018436780d30e263b5408c8ed7099218b432a835d0776220c12682f7029e26dc62b8c350e2e4da46cd8ebd1e8a00cc8e247178c0229f44a281230e2d26de62b8c3520423afc1018f1489931c24010938e82331c244e080fd00424d5c38787131dae1bcc32689b701b603742b693090992093485683ef186a0462264c4c920f526de010824d0ada42b41f78603109b2a5c2048a9e82332cfc5508a9f14a629dc49e811913cd180e30183c307aa3f92301cd81077a363208cc6010c06046238bc84d0e2e251453e9267157d2136204858115511dbe20a840f080a2c22010d3cf004203f43b78883109a03140e782f723e62ebc4db4bfb802e00740414baf8ba245443898ed712ca26e42fb9393077609e402a93cb01060fb400b86ef104a0ad43148a11277e4f241be88191d79284620a89f093733f341be8fb6936f1c4c76b896501fa09e41dd85f7272617448a889b900aa4f2c04183ed002e1bbc41282b50c5228444db914f151a4f149ce9167143f080c9e04a11a1ea28a24dccfb71de64b5c747484d81fa008442648838a0a4d02426c05511f91dbe01093cf01fa1c3c3848713240614d429b8655049a073c17b92e9179a036c913876f22ca2ebc5fd884d27a2122415a811302651dbe07e91f3273100869e785a301fa177c1bc807900f609340e782fd05ee4e4c06d93850be6008437793a906be1dbc1dd85d109fe14149a3937323e64d444128c3504f2220c7798a11279220646de8d3313723952508c2b5276a4e748b582032045220e4f8872521ea284451f8999143e0cc44418667148543d69ce92d720ed1dbe07e807900f609340e782f701b64e1401083fb06be1bbc38792030a6a14dc87a8baf109a1dbc15a8137241943d690185350dde168c387936b185e4cbc0b490f4a6d721343b7936e8e2f070c0e3891c804317cc2d1870f0e2e1c2437a93410caa19342eb8545023e0084011835f026e06f49b583a51a714f5e83b916708ba110c7194ef39f9a3bcc1018e8ea7ab17dc98953d3a2260fb24dcc17f13714efe9df8dcea7a317cc94d53bfa77e0df49dd93c0a79f27049e6c2fd0969416601f9058a3e700f48f953cb8ada0fec5a4539380a64e4a4e0c39301f926e64e081ef13714f269e289aaa78f279c20889f0a78b2f940bf8dcca5af156c01d92d69af3114c6bc53c3877a34ba9e0d01708a23912746ce8d1a554eee22784672776080c71753bf9b9e4dd49decdcd0406457c7ff5119a77644646e253bb889e119c6dd53a58f8a1e141c1539f9fb63bec1018e96a6db3bc474582031f714d867ff82031e1137366db8dcd0406387a5f2cd411a5a080c6bf4a2f97ca104451740fd84a603f29aacc7126aa061410793a6a6ab1f1c8a393af02fe37041008dd29947328c9d2820f04023c622b7c56f03f14c5e82391059256129452147cb8f962a4207ec0fd039e4eea07ec0fd2759315e62b89f0a20733fc65082031911053e3878709029d329e1f08b30829f16b49609361185d03f638980fd1dae053a5f2cbe51475315e20489e8967f0f041ed83d31aed28be2048a2e829f03f43848ed51b720b849cf86cf01a61c3c379935505520ab467a902b049a073c96090d5029e1f1c6478b3f194e30d467f414f829e15b48568379220630d462b83db0782361a881c279186a4db2653ce49275e329c8828555060639d207ed39f0e1e1c2407e86510de5396e87091031311329e72493af07b6471207ed39f0e1e1c2437982a9055a09340e780df21aa12bc98b838f01f92cfe3008b3f157e2ac44a289b10e46472a59fc20f041236b459f8d26991f323c78d8ec704023422647ce5b191e080c6534e5b841e396a07ecdb9184a010c929847501f94d06387870926814d560e58c251b72037c86a8b59032e030c98b9354a777037c86a80c111f94ee6974920292d3258c4b4534ba6962bba956c09525594ede2238459202538b622f8457088a38b29dad33923ca373a9d9c30316693a3674583c91d194e6638787090dea0ad49cc85089a0b)) (q (ReplayFast.packedGroup 6 0x8a411285b10635510e04f83eea2ef15c433883769b4f0f5401a8346905f20bc6d3882f07a635fa322d1770c8951065d7851ea87f19c4244543d9c3e117c7ff543b812202aaa1ccdc1050a39d2a1bc039068d10d61b2812f091210d42a2543587aa358aa19c3d51a5150c62a6856b168150be74286871d1124064808d7090471574411542d845e2f621d7c3af20cd4a461f492908d0b156c342542b8dde174aa14c40b12f5432e24982f5024a432c68654278bd64c4a031c35700c60d52a12c50507e907ce308828103e5508ea119425115601bc444542580da01ac490542393ca2314034893aa09b19f4826452f870a14bc31f47598eb23a92924c4c5264d3e7e12c8f9f2492481a712c56b1c4950862e0916ea237446c2c645b3813e16cc1145419a7b610f2033c4b700cd503e2b0865ea817187484853ef85160a741508de8a75f4ebc144829b1ebd4ebe70a82831be9449613c9124a597048c9658de2a0eb1cac83a52b3844a032495953818a6614fc32f5341a5060a0c830877b23154b4683193cea38314548e0523585ee07f28fec5e504ed47e61219096a3ef488c18d86c70cbd476e0e58194a283450423284591d814506762845f1d75428610282090d29400610793ae9d571b0c8734dfd8b023a4a6f6c72f1b57073c19c4b91844a089c00f8b909abb1cbca054c418a6214ec32f4b3d83f207dc29c8b3c987f1cbc3f341278646049a61ec72f283130ae0b18503032d308628286f8982b089404b92d097cf0bdc6054bd585f619cc3574bd3898e10da36ec5550db92eb69c08dfc972314e429f827524f52dce8508a06907f20fc6d583d31b0528d651a8a6f05ea27ea51ac2ef05e628d25abc39523c508562c0821496230f641eb8d8092030f0c7df488187860f5474c483f87aa0f6c800482f87aa0f6c7fe48078e264e4c16e47d98b4e0eda3ebcc4103791ebe3d78d5b077a35723d7c3d507863e123cfc3d5006a0d1c8fb80a88f330fb49ad83f4867b0f4c19e4759a7be3d941448e2283af0df41ea81d68e73156c2a78f8c8e671534755471b8886116c6cb4703806607ac93f80a683af075c05646df87b60f4c6bd46dd8066503a347d235157d17f60ed93408b8341ec825459d97b2302a16bc67305b5098e13182d689eb47540c844a1806205fc057442f8aaa4b8c7f2434b8ad6162a19ec3d507a2368a185c0eb23b50aee2cd85c084bb271427c8b1083e715ac15d82070b1a201c3c3879903e6002412e40e381c62eb2184d1c32509038e18580e2858300649f740e381c62d5c16090c518290b065b980330ab640dc3c187c30582262c1848c2085830b0461f92eb1856114400642c188ce113c1608b9086130d2c42583bb0679038e5b98309187e15640718c21061600cc81b87830eaa25745ea842f2416438461e442f92ba2f541dd833f81b22fca19ed20b187907468fc882081c70c2461f855916e60c2c048833d067e00cc0e890370ef61ccc071800c86130c2419fc5150a2e012c440430996e60c2419f83c318410cfe1dd87d686132dcc38881b5061230844ae8bd5011e4bac615833f085e038c07484a117210c265b9833d012210bc0718308894316745f3442f8066074439c87510fb10f2e1be800e87430ef41d089d685834c5461540e381ca038c160430b801e080c0704309801a2dca160cbe7266e30aa152c0e508a6183c21742a3854637d42278dec8547119c2288f6882b3157c948412785ce096433386b70e3618dc1e5879f105e20fc15282a317a61a3c36f86dd006e11642a481270f5e2b84185830902b2166c38185fd094a042c3ac90a709ea16f2093c6370d6e1c6c12c82e7079620fc36e86df0cce20bc34785490f3e0a945e982a3006e1e941608de31202080c2b581270e0617f422c84f90942042c3d3858a87971e8c3d683ca8f43096457081070f421eba3f6c4f903864502274c4e922ad1bf627591fc88e31bfc37e842108e2130c3f1c7ed0fc517d62fa871882cf05ac0b3541fa62212d2a0ec5610cad506e1c794128ba715742e9541985f61f9aa0bc16d0d960c6aa0ac1ab0321504e2b08354a823063408b53fd8aba4ff20b3c1670049503e206918a909305b4424540d8b6a0fbaa05c2fd06711b2636286c90a8950262f59066a80f1b0437a540580820d6aa01c0170046045aa00c475098a261c29f8436a7ff08f45ec46e182061b829fec5a70a894fee3038718a7f31cb430553f78e5a4fd633886a69017015440553f38036045a9f8c03f072247ca9f7c01300f94fb6150842ca7d708bc12a53e98232045a992c0d30109202e1c880828fa31f444055225805201ca296c56b00961eec29687872431442e2f5910b244d16ee36b85510b752bae992922508162baa959d2c12566419a9f3c6490c9e20929f2c6730e31019e04f8066a7c3017c9f053e38ce21aa29efd3df05420a2c6f553e18aea0dca9efcdb7051a39ba9eec5e504e142ae31a90aaa7b718943108718a7b3112c74d4eb3889e3aca4b0c96111c201a451253d18fa21efa9e7c61b0c321c629e0c1110226032a8adc0bd22b52fde5fb81bca77f1f9468653b58cde19b42a253a98e5e0bf43f3539d8e5a45c433686490d513e5e7cb8fa5089e3e229ccc665092e1a52686c125092e34329cbc70d09522014327938f86ca42d29c2c1cb01bd4dce3248804a6df) (q (ReplayFast.packedGroup 6 0x1c8c252818905c20bdc43386670d224b2c11a880283130afc0ee94a9055d008e42c81c303ba076c15f915310d2055411b8251066607640118e4f1cda08cc118818910ee1c9415e8867258621746fe88788313007400b825310aa2174a3a8856804721640e181dd03b60afc8a98869046e09440ec802304323b6c1838253039e21dc88e85e10e4a0b8443181890f2e08ec0d185430a6e150429e8871230a46ba0c4c7b70eda1ff439281c303ba076c15f915310d205540ec84111dea062428d886d09fe21c443a84470df90866128831f03ba0764826887304a621dc39292c310ba215c43c81ff0402080c41b402390b2070c0ee81db057e454c434823704a2086443d802304a22cd418fc31f10cd2cd60ee81d9209a21cc961885d10ae21e40ff820104061c8c41b4023802e215442c81dd057e1b3c01181d91db634fc052886d0b9e3be42aa919704f20a2491c487ba7d6094211bc2370d670afc12988550e56104c205886d23be21ba11bc85d03ba076c15f915304a208bc12a8877039e178488e823722ae474a11bc2e104a2500c17b885710f2219c0f781230cce08da30bd4af1a55088630b822116690c7e0f7885c857f09440ee802303b2076c00b831f1cee217443d81ef0e3a0afca41831910b21acc90494b710ca0c9c0809239822a372a15fc31f10f61c741288e7710ba07bc0ee81d910d21adc90482bf10ca096476d520984a221740f785e10666500c43c88570cce482491c4e77a73239dc433539990ce094418f85e1066607740ec904d10ba21ec42b886910e61c7435b92c310f2199440188310b020bd49cc52c383ba0764a5d51d383b2076c76794ad1cc10c7e18f91ab84a621da73bc1dd03b2076c18c83170e1a39da607c1cd23a50c7e128833303ba00740ec81db002e52e442e887b10aa52dc38f80b5039201f4a5a8c0f10ce07bc0918c79192a324c141830310ca21a4a01831f290621e443a8859094a4b0a607c54303ba14dc2a081d90a7a4134439814f181e46aca5dc2fb04bd303e092871f05ea19946078afd0db2496aa5cc85510ba01a4a5bc5430a6e150429e91aea14b08bc8524ed7967e3b5a72ac2051ca9500e9d49402a96b07643e3540383ba0bf4a0182aea2af2194434832110b10afe432887b064621a215ec307057a0afc87e486389e621c2128c86322ae094442a88630bfa102c43751dd8e524772a59ceed1f5a52c61018e86a7473b9c1018fa0a2af218c2fe93a310dd312e8008c4b189117f606785f70bf91f8e3f1915689d319ac27454af840635c2a56c2031e6552ae034814a9eb33f5c748828b1eb152a6a389402a8eb01f40348c809df73bec74b820119c50c7e0b6831e8be317c4125524785ee1f9a6f1c70d0e0e51d418d46918cce048c3b187a5106205246f1869101fe491aa53c72d22d114a69cc85291a19529634c869f0e311e7624d879c9f33118c2288f98a94715ac2a782030b19528620d88dca8ef1c4c38486a6a2cf106c20888c6a0ef459c83b93d728ed020601f8080a93f00bc5984fe988b611147f4444188ae11542208fec863f07740ed86cb063d527626e84d70d821442a4dcdb903214dde9bb937ea933200492654978e5a1a9aa4ac06926fd04ae335812aa1df13cc8774b278e4e2c9aa49c1ab06712e6e33982dc97171c7c28d4633805e2e2a317c6330c5e2e6a92bc66724ad363e1ea844f1b1d524638686f4a4af0bb492b44e982561f8c274412b884204aa8c1d1831b19523e17782f514dd2ef60e38bbca91b1cc43f35163864a458aa45c1a906394a661719298a913111c7f45447888238627ced44708b6110c7ce40e98c2e03a27e1c3c91f85521e223845d1f69262e2ad898aa90b3d9c6ab83c91ec943ee0da87189af71c6c6bd4c09855a046a3c7c55b1811097e33982d881d303a4181825f0f1e43eaa41c161062d4cc62ad9330a8fb0a7414d8e3a955b2ab4a3e8fdf079a35ea7a6cf4d05163e92a40c71f258551fe016855525c640daa3ec3c507be361a789cf1304023af2a3dc20f04123952a3cc5530b7a42a44104b8b971601d2a3bce3b08a240329f7c70d0de54f5e24593d6a75f4fbc9d753a7859e07f2800d001274d51d60d48338a8e7323c65186db0f8d51c60e6911ca8df403c2288e3ca8db402c7f7844f203d51ae14e8e70a8d3189421b546789524fdaa32c1cd0329518e2ae85d69d2b384c74a82a11fb95186a30829d275d5186a308dc5050e36c2a30c285053e39e2a2fc719099e5062a2ec6ed0dce1c62a2dc3e920cd4f469e8841c9f37380c7c684511f35516632986aca8af15c433e929aa7bf15c4338929a8eb34f7c3ac54558b46169438c5453894a048c1768afca67b0c9c99e52698ab649a2882c61d0cbd37be71d8dbd051637ba4aac49b220924764de891d020e2552a10c7270d5d45068a08dbca57b13142854bdb880250825cbcb9711a12df65be8bda947714cc95e45e3881628ea0a6c4950cd604940a685e281f7413407d907aa8a33a7475884511b79513e097943ea72b187421e50478e261c2435743af81920eba751d395208e3a8c2a48ea0a89b19243278544a4d300ec93448df8826237a934d2690691512e75e86891d812f563978bd4818f031c04e81bca89319c433e82fea6531cac99454479f0e11147c84d9f9c46115c70e471b8e3636442278d9ea88b) (ReplayFast.packedGroup 6 0x3fc97e802b0a922eca4ddc00f071a418c10480450a9e26ec2c6880f0f0a15a24ddc2090a2a1e72015c00f071a23ac022851501aa00ac5e5911a92db25b45da8c0d053600345bc496d92da26ea4e5c02d0096080403a49bb97460a843f0496d853a0a7c44c43e3883e4bac98a83e28da7007c11544ed8da61c5438586a909da14540dd81b9035e06d407e84af17ed1b4e276846b17ba06e438a906303da0b7483486d288d711ac14282831131257652781ef14e522660068b6088d7095c23587e09127224c24988988fc300345b444eda0c613b417086d289db0b8438a81b903da0b7438584ed0d5244a41708715037207b416e84ed0e161f84484c6ab11eb145407e44ed85c241a42768b9f04f62e8a3f0cc39052e2eaa388c28d1e211b4e3698711170a0a3c5c34711852a0a6c5f746d397422dec1488ba28b3f2ea496c8b7a897f06ec0dc81af036a2dba08ac03d02290886181822089730e2c2cf8b548847145428b8c13071a466c5a7410f8072043c683834483a303640e843f994d6139453843e38a2614543f090d111ea2e321cdc60f0c220e6c5d4439d8b32166c5d3895d17390e6e99b8b9e86870e744ed863d20c6003c21189db073a003c02283f9073625b448483e30776145428b8bf10a9a12bc51f84ad0d0219441bc89bb010e0d0c06a87bd0202202436989ca8847081c388439d873a418c00785150e22080c07e8baa873b1c444ed839b12da19444dd86490d02418c007804507f24bac48483e30776137c289820317562e941c0854d06861ef4404858717020e7423584bf084612e44e94b818c022eca5b7cbf716aa04f45c74b358f1e156c8d48c429667003c35c9062961704fc0a08b4a947f0e6c484933287f3003c83183f904061c461cd89090a261c421fcc4c107f11ae60f686b904122d1a388c99909ce28fa1cdc71112da1c2c26f839b0ded27460079063040a18fa1cdc9db25d625b41f181bb035e145c2ae85cf161627446088b6f2542003406f839b071e238a4e8c9db25d62c2c23189d0961711341ce89db8e161c4426f86f512db24244ed8b0b12d9276e270851309e613c44ed4b0b9212144c27c909e937724242898adb09ce26ea575c03727112b9e2ab917d18852af6216800e955f004c00f811a93a300345b749c3956a1394557497189e2138455e490989be4c8a47fc8ff09e2242225ccba709722ea21f1c51307c62a642708a9c92ab43344b8849d161523d661882a117511f863f08b9916f60a2c5c047e18fc22fb41448bb491df14fc29a85d687c70f8c1df88ee87c7482c1f148ef87b22db2475c04b01c10f8e47a88eb18320f8c5b548eb87ba0f7c5bb48838936452243dc43d0c3a1af437a487986ae0d54008853106e521de17b8de3259a0b6c382949290eb1cbca4982d690e718249fd48718b8e17342a2465385fa4eb2325c6530c961512437c95514861274498486d8e624f6a435c0ef0556046a322c55b0076113c322482d8aae11841ee86d5213220b2434d08b04ed20f641e884890cf38d48178e1c8e2f1c5c441486580ba23ba0b6c16d0d96495489c831a90c73a5c1468e6c90bb07343958163147a140c8e84857819a009242acbd908024f822c8c6c10de5163e38987090d5114762c8851d0b1d00ae01592f8906f15b49a347e38fc604aa3fec49d17850e7e1cf8a6e8feb0fa48ce47b7874a06223b6d04727f10516332912f02891d0e0ee81d905f2097a399c37d1b4d1bf670182031b651aee724937b18f502f605e83ee8d6713643cc46919a7a080c6b1423b838608ea29ec1c321dd14b622b8fe8892f00f460443af818a516a102c2050a590c7e4758aea82b7150c0ad43078c4a2f4a182c0330fe90afe2ad873284c704b4131415987ce056215ec66d26e509b62f783ae819708bc12880ca84771c7c84e41e38066078a11bc1bf232108d61bc929684671c8c94e4231864e2b9a10cc20f23fd068e30e8b3282b719dc136414f88be4eda0a2c1bf21ad02f61fa850107710076359801c804714141f8401d804621dc10c801d04a207740ec81db10ba07bc7678edb060e0964432940324121c8443c402390ee0afc011947105c207740ec8867209a30f442e887310f2215c39085810a51007600e81a310da0afc2a185370a8214f44e8886b23e2270a00ec01d00460afc0d1886d0a0a498c6dc8061033203fc0a88251066607740ec885d10ae071c0a7904d10ce0ba40918145017a0d7c437414f90ae007401182bf034621b428292631b7201842a185370a8214f4439814f02b5068e00e84112355056e0928023057e071c0ee81db22a621a400e8251066607642829263208606640a8816301fe21d40a386bb0ec21d8c3a180bd10de47c443b85e10e4a200c331866b02b503e61dd8199032e410407c91890df10626062906682b70b7c433401d90aa217401182bf039a30aca3882190462068c43c887502b6094405a8333003a005c03e818910ad068e12880b505c20ccc0ee81d910f221d4433815b209a21cc0d188568463008c10c801d002e500c61e807d10ce09440ee81d903de219442b825900d2325210cc1dd03b60afc8a988688313071496583030311068e24b8125038a01a4902418984a207640ed81ef00d2324a011c237004621640e181dd03b60afc8a9886902aa0944199915706060c14a01885710f2)))) (q (q (ReplayFast.packedGroup 6 0x108e00487d687c700248f543cb801230521d9c00923f90e7600485f486170024185439b8012229a1c6c00927b50d0e00493ce867700249f241d380121ac20dec0090a1d06ee00485e48373002491740f5801203d20dac00923d1069e00490fe82770024420410f8012448a075c00920f9038e00490dc81c3002483740d7801203aa022c0090e3100ae00481bc8007002c00180aa801f00240ec86e30dd2172489b400d8a7618848d282de80130024006800900560f8c28a80d716be4c745b89129095a1a041bc800f20c601149c88b6081af2d84004834301c2035c5bb40e180560f8c1e988188013043c0158039001e038c30687bf214e1ef440487c50ebe153402281b9037603fc1a0833b00120f8c09d858701c2074c1018bb3073a16e42b3862f17562ed43b984a525d6167a09dc02b0072003c071860d0f7a20240dc81bb0c0216045d994a301c1043e09d802b01c606ec1a0800907c6159c5d58773071a2ed40da80e5021e069c0bf8ba2871b00ac01c800f01c618343e0881d07c60e6c69d413b805600e400780e30c1a1f143c283e30705038e01583d5077a2db401583d507a60d0c071813b16ed06e60dd802b007206e4007854d1b4e4c3c1a441b987661a040dc80090a2a159c1c643b38f7a20240dd802b001e0114887438da62e2eaa0ddc3cb005506e601583cb07c600ac3c787830f86156c6d3930f0d0906d600792eb20c62ea401583e304061a120d7d28b0fe505f60bf870281ab462c019928a805700ac5b5800d01aa00ac609851501fa00ac609800f0846011483183e30d022bac5d240d58ace0022015d0c5001306ec0be802b0012035430a4009805606ec10583e30686038c00483bb036a0e3496b8c1307d60f940d741b58e2a00ac170870b01aa2422004c71500560b8438580d50d5606ec10583e30686038c28a851301fa141c2848c39071a05c42ac81b5097e2e3c92f800920e506d636783e30686038c98a8b191852304c307864481ab06ec015820b037203540da80ff147e00341d98b6b07a62dda1d9c9d10e7906d61a180e3005a0f8c5968041122e15841ad8379035e003c02284ec835f0f8c1d940d5837206ec1f1834301c606d40d786b507d60f9406a83b3986e307c36e8b7081ab06ec1f19129001e418c06a8681008a2baa0dac51506f212b41c641af8686038c01581bb04160f8c0d781b50a260ecc96b83bb253d0ece0dd802b171204f421541b9837206ec0158143085506ee01582e10e16145438a81bb0c7a2eaa0ddcb470056226409e84c10766003a015c1bb097200ac2608ba4805712e45b08b47037600ac1f184bb0d021a8c007800d176a0e141cd8467270d12ee89481ba897305f401681bb07c6003c022820f225212e425d417d87c60d0c0718b430af603fc28b8b4f122e2d440be86dd16b505f61a1817d01c5145e2bd8b4307c6145c9d2834301c6262c4258b5102762d6a28bc46708a22d749758b5289db49e48de44b986f21a048de43b387c62e942a6838522762ea49759337176a13b45cf41bb837612e4609838d16aa2eac01683e30686038c28985170d722dc406c8711183e04ec1f283b3186e0224055927f23151c4606c83e30686038c36e8c3707d61ad461c85590e762c1235ccb710686038c289851707b60f0c61b87f5183d12e61c68b5517560f8c2ad8b050e7603645b8438d86f212e400741bb83760e341c3800e871b23d45a383e30d02003c8318b33008a528c8de8aeb101e00ec5a28785169e2d1c1f1834301c62cb45a1918b16b506ee01588f50e2206ec3858715071a035415686a6871b0e3409f800f01c21ae4495438d83760e345da92eb055a2ea422380d4871b06ec1f1834301c61cd4156838d122e2cb46138b790dba311239ac1b901aa04fc21547118e161c5431686a6871b1dcc1c68c1b1732110c98a8c30871b1dcc22d8445138e2e220ddc68103720f8c3858715001e1a9c02280e125d61ae40f38ba9113204fc22381ba83cf00b48de41bb87c6253a0dcc38d001d00ae0dd81b90e1614540d781b50e2a00ac1bc84bb17ee1abc4b3402b835e06e43888b4b174206ec0da81e716162fdc2608bf101fe003c015876683cf0f8c39a81e70efa2af239ac9cb0e8d10ae1f1800f20c610ac2164711801a2d9a31ec6af01f913b62ab8710897f050c25f4075891a2542015c0e1008a4bac28a80390a9a00ac5a58b5309da081c22884ad095e0de44ed402b8a9a00e4022851511d60e14104802b0c7a12bc340910f101a1d2c3e18075108604f42288bf48c7b06ec0dc81af036a2fdc6148205259d13b601c83e316962d4c5aa8b150f4e02e224bc53b0cb9108e1bc8381084511ae1f08bf888571cd44e543e389da11ac4b689bb13a60f8c14d80d5001a10ac24b43e392da418c00789d30406153c27689bb0c7a0f8c28a8c010fc2300c01b8447218a2ff41c083490f7a20243ce94a2947f0d0c06b49db8d0247d41a449d389da25b44dd863d175611ac5cf861f04f222641f1800f0686038c97e90c5174a0e045d98549175218f45d58447008a2e9401c834925621ef4298880912ee1a043008586937726ec5a68b47053615ea4ddc9bb12da13b44e989db001a18f45b849db92da13b428a829b254e300a4e9c96d09da14549538baa9377003c4b69063041211ac13c834301c626ec5cf88990c3e) (q (ReplayFast.packedGroup 6 0xf6c6b45045872612d2547c93b092a2a3a801d4b11dd940063328a9a975f154c5d785bc9fd33a047d0820f199906be01981ae9f573e847408d5f1dce153c3f9856b04064aba7b4c03d27d1301660281ea9943082c0ff8ca08f2b07bc162879522b52c9e9ce866f164d192e2f385e90c96163a788c10f03f1318e631864f294d241e30590e9120d3be626585069dc72f64826481787ce205a767c54b11413a5e8838d7c9cef3b8c1018f7e9ca700740cb8199007a4752599c36506ce2cca4ccd243133139060d880a1209d38ce8ea84229c4f2e6c2574e19862603dc13b4dfd808a2d9c2574def8b96171430493b514e61b8c2874d8b8aba195a6c4d04f004a00ac07b82de987715746424881910230ec6964d77877a362a69fc2b522f609da69dcdb923b5346e65183d907a22f92683cdb921aa2e721dfc3d9077e0f446bb4d0181ae045a4a8c1a712a1267e27984f1133d314e8008c529927442c913801906ed32161a1865698f700e4687480b807e202a63ac37b211d311e7728e7d04063e32622c207041a3942621c1ff1e3930ee44093c298730f441ea8d608d231a446944c378abe4a3a618ced104063ce2614c5ed2725309e2858798983f153c4504c1998320e2c1bf8f8c98371c1c6234c19998e0df46684c15807e020a1e0c3c11b15304601d856b1821304e35492710d5d304610188ea914308244504c0d9ca6321230bc6171a7d3026298853b0cad300e04e8167077130061bf8bd6932f0dfc4cb4bfd87a64f448724bd78ab608045eb4997809608044cb4bf7844a2c2c1e54bf19df233841048fd8949704d433e8bf1005524ce503893305e6292a5facebd042232225f8c31521f52fbe39486f297db0d0c0dd82b497d3189c1584bdf8b8a172c85a8b8697bb169c8334bd380824d624c0c481008910d621a89808d2b1c8434a45578aae156c8018eca97970d0c32e4bc3a0ee25025dacb431c812ece9da86a697331ca45cc80449757169c0504ba9877a36225d3c4bf0ba92e9625f86cc974704d40154ba18582489a51dc55d147617525cfc5d10b9224122a0c343243514de2a085370ba92c2e00c8b0a973b145c1bb4b998a260dd433a9170971f0e3421d4b8d8752419a4c1c9bd123a260a30ac72f0c292e2602d81f6970f24140224b8585f2192c3544b81872e12a49894b7b8ce60be45934b798e4e0cea5bbc10f03f92dc6022810f120a07f25b7c2cf00892db62338dc096d7118c3584b698d62119c89e46c78b4a1b1c2a24b67a38219e42a241f39fea3e247b08ff103e63c023c7cdef0f1e46647604903896a4f8c25648ff91fe1384272890296c351342c74b5f8a2643225aec40911e5050e0a18c750282340248fc4c5123d1a266c186891afd2d6e22884671b2d2d561c68b5381ea10ea5a8cd191a4a113c68e4b4fa616389a1e3cd191a460f1c68d4b4d8a224af41f74b4b9696118c2328f9096973e2c2338faa968f11847004b4588ce11947f74b4388ba117c22c8ffa9683144c1b949058cf619dc2a24893920a224a599c6c902ce136a47bd0bf11ed2c662d7804491ef104c47b4b158d361a840224ad795ae358a585c01f026d2c160dd866095c71a74352804495bb00849284ad786fa356a565d02f1f96118c7064abd9e4a0df47954a8ba15e176a539d3b50d51293e088925283e71a242a581f2947f12fc21585da944f11f41cb49dba0da180a4e5c9cb0e1a2c9a4e9c573274d242648485d48287050c09e8e3885a706ec16984bf0a892746a4e8508939719444e3c7270de526ee0fe91d5209e00aa4c5c70d0e0a1aa24b6d4a115b9254609b802a92573e0c1508df6922f03bc3fa4909a76a038a47ac6e9068523ae2a68b409143012c2b592e089870a6474b446d9e8e1ab42ae93b4833f1fec3fb87e50fd611b42378701033e130a448c5612209222e44888a11116041c44248a18206041445048919122237408088a4914f444495a48998d921f8211ac235221121de04e802a90e7059c26c4865882a219226ac6c909a921b6079813690cb10145714235846a102c54548638ab200dc94a484b80662fa4421c033287521061508fd08feb06ec13947738ee610143fa4837853a0a0c7b447f58ee6105456b47ed89a61f862d783b889a3134487d47d78db6147a3e0c8af0816289a3d3c31504591e7604880d4875b059c1d680a08f1f37bc15082891ed5135e1d684d68ee72b342048aca82d305a40b2c16500491d9e20b92e48e9702741db4747a4a6037a39ed08b264d1cd69d788631b691c6613088768e2b44d42d483ee8e23156c62140cb8196092a385c23d0b65016e02d80570055074601783d503a11ae606e802a8d6b0c3c015412f891204bc08d46b18d621ad471984611c311ad6224844b1c451ac69a78e408d0b1b0c37a46458bd6419c20090f68c7b12943918c3b0b7e514a317c09b0055185633990448c1f1adc19287ec8c1b07348bd45f58056475407045e58aba4bec9c086190c36143c2ea45b98ce212a4357459f8cfa04d45ef80fb004a494c0b4802a8af71c4c2b8818906e5159e2b3857b028604fc6d9457b98fe050462f4567a6ca32220f2c55503c90026004886c8a2f002443245158012479a289c009106d143e004887289db0024a5244c180124f72063c009018d12fe004945489770024a2f44b980125062215c00928b9) (ReplayFast.packedGroup 6 0x112471a4acb95963eda22ac45516853c067808e9d04063fc281cc44d1fcd3fe688984008fc30fd41f784cb0fc13bf6530841514d92a368f58a8c9afb14fc8e048fb91f624324dcc9b906f640e257fc4e109e22bfa5a6c0bd16992c460bf8dbc943f4e6c94f927f17ca373425080911fc6080c77e48fb9b9e287c47d433d867a2c447fc83db1af9243688c937491f74ef46e74835921a102420d88fa8f1344b428ac03d031e063428a4215842a16043c488350d294a5e29c91270be1287e9dd8a1e9c17345c1e18e0a9fbf080c7e94f61a84e182a783c07b01b60f8a74cc2031e0d398e7378e9b1cc603a474c4735a8c21cd26bbc3d51aed3cde7b08fe71fbe03a479b4d419a824a5c44052af92860642953cea91d253ece7d983c31ad134669538d7d03063462953c18502fe387294fd1f103d54a7637486e3170d4a5e5f2820307863f8a94ac90707dd4a2e30485cd190949e61b083a70a89497e0d89414a4b743242f84405880a2a9a8bfc16709b9223e447841b28510e0e14d838297b72f6c5ec4b218a6245fa4a5ca6f129629bc4fb82ed12452436486840b164149665e282e914fd460601c9180a4ab100c553519d81e600925b5d19d0bb11ac61c9907a89ef13dc358846516d5424633986a69a870f846a14e17946a24a24a5c2f512952d3e4f28a930b022a421e3c3c7169e0f3c1f08e169393157425f86e30ba90ec62d583b0930f261c29f909089a313444e450c5a60a03ce07b80f3005542fe2d583b692b70b8c4ad4a17a91e0b9450b4bc993e62f244904b198e564312519c65f13ab4a341a145ab8b562c62452c9d508362292502c8ad083628124bdd345082a28ca4b4ca41083622d24b1c96912c610144bd44c58b5616bc5714439898a10e2584c59b114d23c685f88f108162c22921c413082222e24c6c76f2695236e4c6841b0812236a0a5c14b038e496a032d4a30a9e01924fec9fd08122812920d19b253617cc0c4523b86762dda91cd1e91511167e2cf81dd209948be21c9076912f10042f1488f912e102444752158b6216b458a494b85d6252a905c6ef14752b4e33984be91b32b4c20d88d8a4131764393919d0d4d47c601d91f0a40b1c9c53951ff8e4e2eca8fecd9902fe38d28fbc0210855286618792d304ed1c5629c85330a7e1c524caca2d1432183c4ca51f5898a499a74bc5b11d2e08aa811cff11c6e119c8114c7b806a31ea8f8c033006e34628f5c415156147a620a8a9ea3cf1c3438286a6a2cf459c54f51df93d616045594b4d969a0fd28edc41b1181247e1f7891f07e9474e224900ca3a33edc9cd8e8ea1bb1c9c86e51c18a6a17528d7cfef27363aea8d5c9eb13ea24844f989e1256e263a5f0cbe1131d208e15b8823055d2f864fa823b13c5273e9fe83ec9153273c20588a88bc72f842f1841b17c146a6519841b1161270601a89c0a34f157c1f3928ea33b157437484bf0bad43ce879810ea25324148945199a0f64c9c771512b802a44aa8a0d14127362d0a8cbca9f13ce16045504ea99d520a6c1418df09d533d6c1448e109a5f347c0188d32878b34bc1e28e9f079a34b21e2c3c5079234d2697cd2f1d320f7c754519194d2125449a4aa59196102c552517d853a4e6a0e8c37f03a1003e2e8800e8e7f152439f417d853605f20f3c20f03cd11a627e84688ffb071c3fe513587c244d23d0c63b0f4113d600e84f48df715c437d40eb8e0e03aa5a2c45f16892b761298adca2e3155415d50d9817e037a05dc03501751f560e190d889af187c3ea416b82d6135a8b0c72b0d09220e391888290eb0bec43a515b80764902438c01d10e138663138e18a2af13141f28533076e007c29a843ca27b172c2e2913b803a151289bc2a1263d363e1de8d8ea26b166ca3c4ff382c247da3d0c3250f41075e2a681d6960348ec5804d9f803a4dc254bc40117b1231e463840b152d350677e83c31a812bae2b58aea9b3b50d47c64bb585360a7470349db8776276a36fc6df1fe60f546ce445588aa2ed25a1d1351686367a89acfef1fea119470d4bb588b62ed27f6cff307ae3fba739c15524292ea614e82871ce50b6e16d923b209d0efe1df8ba896d711345b58feca25f14e400c9096982f50cc73e46298c52305c8615129a476469a884cc3922120f646ad5123803a494a88dc72d0d51444630f831aa217331c1f08cd2a21330e47c55107916e383474782891ead441637c85910a113a5e18882b496d304cc244479d879e1e7227bd13d16d24584358425d89ee09724e4c0f50971097612e84f109e627225d4ce97220e2ea2881c5cb0e5245c485a91c0a1ff45340224b6796ce011211dc325047543be2f6856e81d70764386890501d543769da8bb30dc6011286bc05b212d434630e82b49287058c4a1506da0da2aca4dbc1ef14b9126624c89b6a19b1c8c31c9231110543163608044a15f2f6464b509fa00e0522593cb27139542769df87fa801b4c9c006843c9e2704440898024974b440ca3d8f12928743ec0b08ba48f271e4c8ad4491951e1244251894292fb00744be5099824a071c8c281030dfe496283eccdb07163f32839c921093a27aa837d06f20e63a4c1058cdea0e708341088c80a0df3dfc73d820f1989075e01a81d69cef39dc73d8e4f040e3a4a73bce77041a07fc77b4fb588ce114c7da506d928e040c4d9506387a6))) (q (ReplayFast.packedGroup 6 0x9e412f872d0ce61aa41558b7b173606ac1308c9704a606c40c892c50bf6062a43fc36106d612b236ccc1d1f621b647d447978b660fb2325c1430e5a093c19c81a91a06192c9f186a9131619b43378f4719260c72325c14327520cec1278253003a2c9c32582790e5a4b142fd86991c2e325c4f089210f2e062c4c788ab13ba0cc4091887f016a52044f74e17803a050c9d48b27192e2784490898f13d627d4091871f230937f644f840b1351340e0a1801d0c964fe2056c75501592fa60e48b8a97c32fa47a34baf8b364af25a5cc6f08ce340a5a3cb4b1bf22d1c7034a5da21631324bac59b210d1f0604c83b68acb40a47f641438aca12d40a147678ece1f02456d0a9068d1b1620988ac8acb15941cb86c512e926760db8e4093270d844594823933a0bb44c946c594ba0e5c3048607095e325c129835f175e208c3f388b30b9a1b125d7c01d122f0d9488146c58b9e10c436248eb86ca1b1c5b346c58b8e00741af836516ce309c36288708acb29741cb86090c0e16d4962801d0aca1ebc88485a711d6325c1dd824f0fce16cc286908b17c123ae2e586e71bf9159652e8379175e325c70b86090c0e15043048607067206ac64b89df206a06ec2b2887113cd159664b82530bf615942b882dd122e1fd4077902b11d6379e06c88aa975f29746f38bae9c2f173c4f34de78b9e379a5d7cbaf1bcf325c4f34baf94ba17342e383970c12181c00e84af25160d945b382b10c4e21c2475cd6311d6356a51ac8f50dc6144c89e4975975e24924a6ca351c2e25341788974975f302c257486d90da1ad252ec73121d22972595c287053e379a52ec253192e252a4edc5b313b60fbc4f34a39947229742cd8baf1f1a331c77285490ad616f48d68b2a94733cac7928a391d9929767d68f8f1dda28e652e943092b728e445a494b93d222aa442c1c903862212492c92512b6252a92cd25913cd28e62058a38a59f3e2c96b8e82a58b122c19d4f9d9f1a331c1078e7c9f2f3e747cb52bd8aaa4b8c0f5507399aa0a846335007a00e0a5c1408c7ca00f330c13e8c909e8f0ac496282b6924b24944a54de380220dd2644c6c90a152f1624d8a6e95033dd45fc8e7a942f034406b485f8b062afa3cbc94913ea0ba454042398f2e08e2242c48516a50dbe9f0836e90b703cc1394803a4d23dd22cec73121d1159e2b38c4c8afb510c01245679ac6083c694433b942e050c19d857d0ace284449086ad13d6071c32889f51d5a1fec3f28bd50e5e278435785b90246198c23989ec8afb050c2b389f3142224840a189f10e4a285c2be8bc50e32278c197885b275a09344fa89dd0b3a1adc2f089ed0cca4efc401457d86f2050c4f8833b142e09e46668fa10afa216c069824d1d021cec5ec8ee690b7050c4f8841b11551dc61af89ec8acf4af419dcc350e5e4b3c35742679d0a4e6c7c6414384a6007450b877128b23d1c9da85930ce219bc396904722020cec356865125d617ec13c824f275207e46448921115627ac4fa898f0316401c081871f1bc6099c8c28413055641cc0a1856728fe31ba0c5c85b10be22ac4c789f513c6062c3ea4771a5d6094c3b892bd1f57279420b88aa8ee30de43988a170fce093c97582530bf609e495e89211156071c4f989dd131e0ccc05a8bd91f562f1438c859d13c627b40aa81250ee234324f4c40b13d14bae61a92cf1e8d2d7e8b78b5f0be1284650889e4a48b49144a2525995420bd449e512fa5d6234a49bc4d100550bae92c894705d624da48ac90505b90dbe605836f122a44ba98ec8452406092a515c8af083628aa644cc8926cd4c2e2fb930a944b4c3c5125315a62a33fc1be8ce6a62b0e2c1bf8ff0a61f104c457530b819e092a897c67b05b9089e11e8b3d0e32089c8978224967b08f459e52fd808a144c33f52f980224fca8f5c90505b141ce2d4872f06722b4ca4583b29fd315342a98fac94bb00bc01c8c668c8f03cc13b4641869e010a290c6470a42190250bca5d1792285c7f48a5d1792285c8398253115647ac66652eb88162aa2972c24f17b147ae06c8d5ea0e729745e490731242251c4a28581142e3e82839ca5d179241cc57c8fe913e141ce52e8bc923d6285c7f489f313be41cc4f6835f18ad41ce0e38721257227aa50bca5d186924c644d9034924b285c49882e71249285e1798a1694bb47ac1bc8681208e44048398a5d1f42333474085690efa2024a518ee717aa412a961c87127f141ce9619072a5c335f497d52d984824b72969c4df22c14b0e9619047220229747f44ca1926a01a445f4c8999423222961cc9720961ab4823910123d62de438b92c320f5245e63f8cd505160a8465c891718cd4b3e3388716a59b20940c452c391220e5a8f5d1eb2586277c9668bd51ca94b364f2892109463334a1192cb84a62842961c499257b2fd47f452b18b82415a8f5c965179233347f491eaa4ff19c47a34bf597ea082c1068cfea3d7508c4f989e504a645d47d04bc99792523c4a382f112692976397833b14ba395672a82ef05c624da72ac92105ca2782644ce551911297649a89df05d22972495c92b1cf54706079827492b7523c178895aa2334f149b648bb883622ea18ccd2702fe36b20b2c3190636088c0b24fb787aa3eea006c135001a1ac2433c2891ea51166817886708b2511a433d02f2912219a70dce1b1c56) (q (ReplayFast.packedGroup 6 0x12fc3a585d70abe23641e29353177e226e81484ae87931764a3882ff0e5609544778b2d0dce39241e4904d095e421a1e4c89b1eae0b2490f818e878b0f245c683c49eab434417f90c2978b2f144a7cf55129d434692f8de9033223bc2ec90c3039a18340c891c104aa057c25e91b7059e091421550c3a8e217627ebc53b0cee49ea5dace8917f23e42495ce91052e3f5a261c92b19d22ed42618db4976b0a4c1488dc4925724ac5da8e89053e36ca5cdc7071735039e01a80e6a1472764843c39700aa450a7a3c2dd1e8d41f61228c969007200c73d503da07a3df282dc6c7063933a614a828f052e385256dcadb19d118be31792f0a07738a41e18d249adf03cc1374841908251f48cf8dbc91af235c3e34387870e41f266ecd6f01b233721c3c3870712337a819c15f01413d5e16584be908338344208e8e906f20dc566408180a6020278ec8e71e3924de71a901f08a6402a124c24903ed11e6051853b26590afe7ab82bf1d4a152c750447788f211dc49b4fbd9c120a847de416782ce28da5c6c29d05065212064c02501922e32311c5710c4540c600a803d245d39d673a8198a0530d7c47b483d907a09c2812c05901a1404e0dd921720cd403e03490ca914b2294454899f8b0228e24ccc99f13313fb60e684f49f870d9c27a4f55894a29ba78ecfed082240c2719c1131c653a369c78b6693030e344c04e75823603b40cb4e6f805e00e462f4afba3ee1bb45cd44e589ca2bea578c18f25f12636578898c9c97083c5fc48f791ee23c26f4c1b3035a06421dac09907690dee1bd93149a170b241658ca9862643ec0154c6198c20a7463ccd0b04023c72630c29d143f083c1018ca891af235c6f482871af2392c1048e74917331cc3adc20318c10f26746903b1ea60f247e1828b1ea91d4e20b841511710d1681587c71896287c70b8c0d012231e4250817f0ea61d5c3ad87c520fe0d1474d4c799b9a39bc63c8c730406317a7fdc8350c6e23e242bd2432351032606488569feb49ac2904fed91ce40cc5774fb381e60eca79bc70729212b2e22c8aca99274744649939b1e6d36160bf8dc0914710244514a8f951e2e9246bc7c71bd2385a440cb9b091120de20d88d6877b22041de8fb3053a20da1dec3d5077a36127e1cfc31ae901d624e80749cdf0afc0e84c7d9cea392c1048c7c86f70e241bd838719d5392612182cd031f063c0c6802a9b1f0bec25a4d41a09a39c483d4837850620dc6c78f64997b32f41818e49195d32f665e8edd040239ba64dcc9b040633aa629cd4107aa0ef46294981a262131c4c08d0498f332a464d917d18f1181639086050d293f9e05081329dff1a1c9c54ef1a09607ec5c34ed19dba3bc477f93b31da13f467f183c31afd36166c78d849f6342d437a4f539d163d4c1458fbc9f53483c3308b1f8c4e2c7a189c02b062647027b0c6c128d13d660bf8da09eaf0afc2ac854f1ffd3396879909695ef339457b4de985060a74661820f1ee133966f48ce49e13083c56d4e6799462b6c296820f1ccd3ace6748af7041e113a74fd355194534161c6912096e710ec82d8b528a5b4d445b94441888214b2672d3d91d492dce7f5844b1ffd2bde7628eb31d3d113e8128ff7089e403a56dcd0519ca112c6774ad195b6138c567444188822b442308b7295a311048e98ff489df13bc2708ad089cb139457b4eeda0f603f2296d46d0a5a3fec22190129db71b0c2604eb99d4a33bc1008f089ce339c49934eb18332445444d4e71a116430a5d4cba91eb138660fc8b891c32043a733cde927b2385a720c283106e0a742248f649c2f324476482091cb937a623084491d7135e6648828718f934ae6e0829f1d91340e138928d0981324e7588e671d4e03a47384c1d8f660cb250fd39b26c24db42ac8a1e97df30747548bef19253076754829b18392fbe1448f5317de3b6a649cdcb1b6a2fbc7044c1d8506371c6f58bef84062fe25d4cba91d8a0a0c7b64bbf977e2fbc143946a97df3dac1418ec0977f3f447ab828b1d1d2e6e386871316cd1d2e2d3874a96f7412c9854b7388963f9a39ec73d2525237e289854491b3237c46c4b5b9d2236d40c08d2a96232c44699443da64e434421e4b518b023faa593d4770fea1cd246fc41111bd084662482111a6d22b645685bc947349848af8e2f089e387a369c5b106221b4c1d94a378d9213724fdd12516e629ba362c6c513f528c65a88b5b1af2360a506c0d91141244e20b88b087570eac48985448c5f18bc14c82811bd118be70a827f1ebd13a628b802b012e0092175c0970c5d079628f90a303c9098623d92fc84bf0bac5df418b9ace0f547c8414393c227d44f189eb13de13a44f641318316050c396826104be2e6c339812d0d52246c30f89db25f6050c130872d173604c46058f6084c309840c58c971caa277a130c14304c21cb4a498b9a93b71e840e9464b93f628344948a37024649745184261828600741308def0286192c130c26102860eec39687e70a2244223d0c01d0bce17a45b042618316050c00e82611bde192e325898b17dd192e396801d0c92193c8b44261992e279c0a1872d0c961aa42c7866d0cde21c4130464b992e050c39687e713be021c2f281430e5a0ce40d487e7049e17ec64b82610e1e17ac60c89db14720c744f089e313ea1e844c74261a7f2050a0c5c64b0286) (ReplayFast.packedGroup 6 0x4bb491082f720960e5c00e8eb1054e0444089818d095e141c28b835f144e2e34a0b802509d20ed40448d53116535664f0925713e5354e1bc826718a6312c54180e719790d1647d8c53068909862d28261097d0e7633d839c9a97328c62587c711ae06144d0412793c627d44f0812713e535062268f8697bf51349da839c8887110c6dd4bc5a0f645e2074c0e91ad923ce201841311e52e160b3850a95034ed488d4a4b98d238441078db494333bd47ef8e9081cf369c1ea80e6942f1df4404851d089f14b422749bb9aee3f42495d06f15010a4e81e892b05260a3c762499f97b204c24c6ce111b6a37746348d170a9e0cfa074cd531a9636440748d869263153c98d858c8d3f10c450b81168ba74b242e9869f0d3212fa47cc04126911d0e49884c28ce71d0c3394455891611523b7c76f131922d6076941088b3122c22c48a58136286239fc3db0e7d092602b82488fdb02743f6489d83ba42c2443c1d9137510d629a84348f131ca45ef46738ce62e12169c1dd05a5088614182208d67125484c462989364332242c8a51355088e45a889d103e221a063c255078a031c1f380fb8802177a063c62911f21e2419a80c71ab203ec896839681f718a43c4833511f2095412085a922e603ec17b8337078a0ad45f686d3177e3ecc37a8223061e4834015867f090a0d7c35948f984aa23e498585de91f31e2407d84d185ee412a07dc789066a0cdc063825505fe13442d49173047a090407d80fd11f103ee07d8a4b0736413247cc8f9010e18a406383c507760de44cf44d191f2021c3c48335066e0f1406382550c520eec1bc82ff09a2350407e899f9082450453344d185fe0b1c12182cf059a091439a802b14de13444cf48f98c5223e43c482ff078a031c12a8629003a2f146a0930b01fa421c42088da978b0cd419b8243059e0b34122802b02ba2f146be89429ab346fc0cb815f09792f162e88f570dea43b485a4789818e0cec3148789056e451401e807d00a244b4a3887e7237e35f43838f468f13031c19d8fe7178a04a46ac4629878a0fac06390870c52031c3c482f7066a0cdc1e283e904aa10041f582b51ff6417c27f932720ee10a282fc255080248346be850b072e4c24160912b10d209dc5ae848110913fee2828d7d1d611e2619d8789056d18a61e283e904aa100406383eb11b63f9c19a82ff210e210439a84290c524f5a7f3c33b0252130a5aed2d9177d10a6214841b16b935664208d589e6f17dc5cbc363019123e60cc91bf155e12f2302c4c312a640d22efd009172d11fe1c783ec818f0e3c06342678f8e41bc02f9234818f00741e2847f04aa4c4447c80c71146178c1dd8379172e223c2c082f51fce1744395826722c24eac79b86f5163242d41f687992226004c00f85750195099e39585d10b9209e424583bb0b6a007437384af16ce099c2ef82f70c0a199c8ed4fe791f2178c44782f5172e160413c8379106a099c17b91db256e303a7f0c2f52955208e411890e915306c40db8fe6914722a420d88a29eab32a40c281831a29228e45188a8818f0e3c23f84af018e0bdc0e6801d1eaa4dac6174f55878a00742828d7d1d622e349e08254981f3d5455840c788fe0f1400e82b704aa4f041c7835f039a2e34607904307da031c3cc4f558836232a784cc970bc522961938ab48d630c9c4fa447f878a00742578f0908fe1744395938f0de911fe7848fe11eaa0f141c784af20be0fb404384af05fe1cd423f82c7074a095419a88f91ff6178c314939f114a1ac474f4f099eaa0bfc2578fe1010e0f141f58f0909fe11fc98888da88ff12bc39a82c7264e4c4435885e311f611fa784c3c507d60fa4784808705fe1cd41638255066a100431485e311f220d435888a5064e1f1a814c32113c53f867aa82ff078a07342578fe1033240fc6078aaf01ae48ac1af87989fc304d41e285051afa3f845578515031e0d7c02c80d111b6090c7fd85e31c2e31849cf4fe1839a18347f0827506be1cd446d4f559eaa12bc81480870986417e1af88daa053066481f91bf039a51c43f38aaf097a035c9068d7d04aa1c24125811b04ea004484a81fc9eaf4eac8b0872b07353d56257835f1eaa021c26188da9eab0f141af83eb04aa236c2618515171a178c1218c969e13095420088da9d6747540cb4e978026417a21fc19502ba058c21f4d5994da106c45f4ca99bee3df40c08d58913703bc44d4bc1a12a12ba44dcbc1163e09ba1e2c3c51136428a617c19706ce47525c6c515144e063a35acaf71d663c2429644878b5230bc8d8447f928227ac4d58ab111962acc0348581228d0f1623f8b8d078a23bc2ec82b5195221142af83970e560bdc1608ba1066a090411f8e97097a2efc97e830f090e00aa23fc3c5056a2e3496388ef0bb232a439582f704aa0cd4120823f177e3ecc33f847f0d6932a61e28b8d05ee32a447b4eb19fc234fa654cb7b04a92efe36980449747459c209841111a12e3615b83c4910b03f45df43c5910a0f140434ad194722434107937e933f277c533899f14d922162ec88ef11b21cd426188f705fe0b24165872b04aa0cd42fb80cf19511d2e2d491b121ee216c6174271838e221207bc27304e203dc88b46299ce244e4314823f174513be2778ad0879324d44ef8a67292a22fa1e2c5d90e5607346158f5511de0f2479b8eb1032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c1ce83970d3a12fc25482fb029a021c55781e904c209541338b5d1f51099e91185e304562dea130c01d0b9e172c2878993216907a6043885d25de0734825837904c245846518e67241e235c4b685cf09dd05360e982fb072e1a74254848b00120e7417081e9029a099c39a913909ee10ac30382550bee178a133c923140227dc1338a130cd619a442e87e914061eac27087e3058627e412b922284cf248c50086b3132107a60e983970d3a12a4004839d029a2b4489c87351ec22b8c28782550bee236a0a6c2fb20961a74393814d04aa25b421485f726161cd43698ae2829b00742e5850f0c0e42d4361836109821cd4283400983a61cbc004814389524fd2004c1d300121cbc17d839d025244ac34082e106f2050c0a681e91afa176412a843b079213da0f4c24f0c0e492c5c787f509ee28e44868dcf0e6a137c5758344829b27fc39a87f50c0e25a20a1c1d300121cbc17d839d025244ac03082e1028651dc593904b171e23ec5e18ac715b223740e2814c82871cbc17d812922560184170848b0d3a07a4127860702862e3c3fa84f70e6a25045638ac515b223740e281ef249a484c8d041e9825244ac6be920d087609cc893873511f625b20a1c4df049e143c303924b060e1fd447d8735158e2b1456f8ad911ba07bca4c8be88013074c1cb86a5073a1a7425f84a905c20de417d904b0012021c0e68267028607a46be920d04aa432406b811b0022065c9ea894283d32abc04386810bf6093c30392271a0a226c0f48ba913d614b457b851d1c8220347a987c307a2275a0f4c1e913fd050e04381cd155e03fc25f84df031a145c211917311360d140a1920d219209520a1c48b290627ac127850f01a20c1c1fe83bd0c9614040a14345940e248c99d8a0084cf021c0e68aaf04c2099c6be91210cc2399c46b896c84cf093c30392271a0a226c73388d714cd09863e38171057e06346258517084645cc35d889b011e235c18b80e7197a297a004c1d305f60e5c34e84a9073a0de41308345066a00246be920d04aa43245a9885b04cd0026127860707f20d844f584f7001244e4961848487f3256c27b800916e50d1617d904b068a176412a83c987d2225a1a2c2bf0bf6143c18389eb1472373c9bf902b141a28c2130c1d305f6412c1cb839d0d3a12a419a8345079235f49068255219209821e4c3c91946007428786070b9a10fc27b8aa506c24b0c364862711ae0fe221fc009227210fc6a5450795aa102c46e43c99946066412e4345a0960d146be920d0bb209541f490c90802216c46b88da868b412c1bc850f060e23ec552836307920fa40218fed06890f269768507099620f446b83c8873b0bf40e941e9857e2bdc56d802d142e07a2133c4f70e6a25b2130c85b16a61cd435a896c83a7074c12a82670aba226437186e9003a23cc17f839d04c2245c29f83430cee187c30e8ef10bee2f1248bc39d0aba44349fe8545023e0114200867d16bd23ce44c82670dde074c12a855d0dc61ba41bc801d04f20bdc32682a9221a0114130851325fa4ff408f8481077e30d464942618726099c44c86e90dc6074c1cb855d003a095413082ff12ee1974257853f1de24132130c6e30dd2144c2ae864d05ee151488682609133074c9798267818e074e303860903a628d40e986091875074e303889903a6099c1c9908700c2172c2e2801d22560bfc127890512ba10ac7ab489984ce007444c8607122d074e13385cb0b8a1ca400e81d30c0e3a320e9c8f3210e0e5c15a82f700aa099c39494270c46074c89583b291e7099c39486070b8a172c00e88eb9d1a12ba242c73514c6104c45f426784ce093c5d08335090a01543038609210e23ac03082c122560bfc03e895d05960b24287898103764abc84088f293034bb413a92af21160c4c3ec850d25ce0efc1af90311531257639a8ee314de24d453490cb13bd23ae13382b505ee1cc4160912b066a181c1279227076606ec8458d3f11d623ce4388361184d23ae3ec850d077e24f45518a771542495c54c44858726099e1338485039a1cc417f8607049e2f6447588990cfa0d7c5138367209a2abc02280d103760c4a475c2670e6212141278bd90c0e073417f88990cfa41340dd92ae913312bc1cb448584ce021c13382ff072e1214257836506be11d444c873110e24b9482686070375226627b825d11320b1c65189ea91331cd44798ace890b0e5c00e80430a2217341f488ea868b1f1c1a288fb090913a66d08c59041e34d2133c26709d20a9c3988397095e0d94438860717d913a62748397003a22649b581cd185e12ba44cc4e904ce0ad42e685c7072e00741f684af08620d941af8b9b1132143a274c39709d20a9c021895d095e07347e1495d84ce13a4153804307d217341cb801d11d712bc1b2836708ea2e12274c26707d20afc2e685c705ee412c3988279072e0de400e82b5066a181c1278981138a05c4257811102260634513836711d60094274808912ba27ac4908d5913e9257662587c701ce398c65e8b0312ba3b424e2c397003a27121dac8cb113e230446a83b511a52716257836519122d9a1dad2b71111099e17b8731072e488497683350c0e0ed413384af08f6250c0cb4267a0960e5c257835f08ea22cc1338d1b0d6a328c625818513890ed61cb873105ee4bb43038261066a14442ed854702e2) (ReplayFast.packedGroup 6 0x26cc4c7858105ea14a226dc9ab093a071c384846f08e626c420d8409113e26a42f985ef09b600844da8ead0ff60d7c3f289ad0cd219cc4d144db893a11cc4d8841b113e10244d4872516ca269c237870f10b22684043853527ce198c26f84e1135e0e945ca84db06be44e43c783931b71198e4c782ef093a071c28d87fb06be1d8c4d681250ff914d64c789a105de2ee44da84f326762dba239c2530bd637f2237c9a513ee105c5ae419f96ca269c23783a5135e11cc29a89b10e4a0d7c48889ad038e125428d819f084226aa239cb65134e0f941f3838f1356244424e8d99203a0e4467e901b01b218045af446f96ca269c0c4889f0392105c20d89a513620d841af8535135a0e3c4d591dd091a26d45c587fb0fca19a44d18911024a3434239846f1366198c20f872d25862f6c809453584a6227c20b8b651222094c6fe89a5134e263c2f58253113e21641af8361135a403c4d9872f25864fe429f8535068600245394b6f86be26b2364c4df0bd621645b783a507da48041b0834d0d912dbe4d784e113552d96208841316bf26c45aec253113d2b0e391871f15852d062d394628aef16c40e7857707c5291e12992388ee729a4538933b1269046e00e85b11482046c02a91d4823729044bc8a410ee600740e781b5179a0de404485b124a600ac126811b05ee492c15682fd02e2045c129880b09060d7c15f8c351e024e840738d7a82371dcc2d8811a948316c400e8773039e1d1a3b9c24d022e073c12980d7022203bc06280db1dc62f6417f8b5f0d4612a446b87728aef40fc0434117839e16c42bb8b41022d15de2bb92cb12fa27922bbc5b101fe0b8426f8b5d05fa15dc088890d024227cc497892093371c94757492f894a071c8c181488aef2d7417e82f70b62073c1708253022e035c0628577125e291c4cd8a41236628522bbc72504a627844908579024646142bb4b5f8b6249cc83d82ff289e046a5aec1cf0b62046c5a0c0d715bf03143d8c25318ad0f2e2d881cf07c50c561e583150f4e16b459d4703a59627922d8c017007a094c0e790d518ad005e01e824d17b20cdc00b801300221c0c2d9822925ba16c429c80450f6214fc29992cd22ee2d4a3d8c1cf08f6341a381c03d049a2f6419b8041004e004c12980d315be1c0c23d8b4106f20d7c1b28c4b0f8e1aec1ce83bb256a1d5c3aa87c50f062d7425f87b1008a272415f8da726fa0c1475c4b5d8fc20fbc8568044968300445ae83730a7214c447e8337168200f41268bd904a62b7c381847508f6010400981cf087e1f844e485d5274210ac7334b5d807a2b560e790d48e072b7c008870306e221fc1ba470395be00f41268bd90022073c86a8c4b0d764c4c04784af007a09345ec8c4b06f20cdc020801501a60bf417d86a315aa1fd415f817111ae1c0c07389b71ca12d4e61a8ba4969f0bf461a4adf808200f41cb803d049a2f6424c8ba495b325945d24ad585fa021a554c2531552102455f4acf84a63bf24dbca4d136e277a563c25307392b1660582769573360c36b8d68953b47c463d4a49838e051c3b187fb0a362e2c3928a488c0b09e43024a839a863c5253fc0850675297e07a940a947318d49188eac946300b4955405d88fa017250bc5050331284e548841b118901fe02a807e8df70dac88141c1859e07e20c3c1c1014a061a1a2c3450df62efa507c4b519fd28063918a00941b08a411285b116fd25ee0e581970222044c486496992d225ec5444a07940e48fc8fe4a079c1a35b40c08fca94031c9455f49f98e4e487476d89c692bb122c61a895d0e2d27de4d289c5882a26c24c9c4af06ce12d24c0cfbd1d1525ee2088a908fc7483457a87e292db072ca4d4969881e47a209bc56d26c5017602e81368d630b24358802a92bb19c4402495ba3820b7a4a1c475095d245e12992448cff05fc6c04621890215c4310867e921b448c0c748f395362a0c5508a9d163a2a6246ec50b075a144246dcebd0c023afa452c6ad2842197a1fcc55507f10f461e8897a913308341058cea876f02741db90fa8f4f026c87d85b10f4d217e010885e912f3fe45bd4867a1562d9453844f389e613c44da485f8c9a1b9437592fc909b1b8c37492fc8aaf155c869483d93be40a44c7480da1164ca428547e98ac250123f1c01d20b51eae2048a0e89a73e2c7cc8e00876f134c1db46d39d0a358c7d6879d1f29125e29884968d6709145b746b181360c3c67891c08d4b29942048a6c8a2b03cc28a469d967e31d4780466b9af20a0c14e8cc2824f049c4ef464b90ce3a2a2a8c48715e9152e53f86691571145642d928d0fe910fe129843e879314541e4452d83fe3c1228acb4f22ea217a283cea928724a9a242d05704964c2c981443fa1aa1dba213c70d0e0a2722183c30709910fe61fc8ec70aa23b221fcc54f0a96152476542218b3608821e8c40f26890f264f9917513c90ef62af8844873b21342089254868b00ac07988a4860f3b0c0ff8f1884cf14548c342618d62263a0fac53903ea493c11590ea83d3418c7db8d7283a7390c1f08d20829b37541f08d108287109c46a400983a60074004855d0d461a8434d81430dc60af425f88de8287074c00482fd0bc900260e980090e4e050c0e9814d05f60e74094912b00121c9c0f491e728ee2c9c15e8513171e44f483b896c83d30e4c0a6c1d30012)) (q (ReplayFast.packedGroup 6 0x4040df8061262e051c3b187fb0fa919ee12f8719150d098e959867a825b007c131812d0fe22c043838ce48cf7009406483a9133a201a2b9c9f305c2523c2b9825f18161c5c2578b3e8ae726cc170807b049a492c03c91a50ae62c0400f80dd1fda19ec39d44fd8d6e06fc0aa84fd0dc11d1646e94430a2109961328fd68e770ac415b934905a22434729467b85560b8406e8ded049a0ce488e870704be302493d466f8dde4a422fad1a5223a48322d2cb0b05d51636337867b05fd07063868707021e0702293c70705961fd2216c72722090be6880904724750b9e2ae807309d90ae6472841315d901ce2d28a8a802f399400b80731961005e00b880b1e6901ce0398ed30572005c79a842d071e3cf45ec904b17b6431c0618f1f00e63b4c54b82e700c20ae400b8f3504a628bc1a7938510de4bdc17c8ddf051227f2216c07310aa3b4a173c20f1e7d0ae600b8f350572202c65842b9802e3cd40398ed300c20cec1c78854802f3cfc00b8cb11a92156c15c8da70f8a1e141ea80d3041e10b45c9807704f2001c3cf81710202021c6ef40179a92156c15c8da70f8a1e141ea80731da6076402980dd01b60b9c7938f31049a0e0c0fb8bf91bbe0b3417b80170be90b9e6a4855b0572369c3e287851e7e036c06e820d0a4e1f246ef827906150ae61be8f3e80e701cc79f820310163cd46a4837d0de101ce6588f3f040200b402580d30ad6153c1c5873b00e609e43a2874d0f0e203c583858d05721a0417382ff1e4d227e0bf819e8f9f0bdc89347498aba45949288b15147510762d490f7043f073c06f417d9cf2087c7708f7102fa330c1c5804b1aae0f1606c821882fb0f147b8817d06fa4fc47b2417d9cf21d246ab8e791ee2087c77082030ad6153c0be858b101e1e143e78fe508391d462af83e70bad1bc61ea8bf882fb3dc43008f7302fa3d4473c8751043e3b84101856b0a9e227c7b28da70f7a20248878e250de1227e7b886011ee61f462af92a08ea305f47a8821f1dc23dc42b58e790406153c3e791bd0f061a343e18f6b1b4e3d942af926e8e9300cc6ab441d9ee605f481a43c59ee21d247b283c5007e0104661838b08391d2610f8ee11cf21d2466183591aad1d2673c8f71043e3b84101856b06fa153c6ab83d51b4e11ac96b87bd1ee620240be910f1ea21a34378c2f305ce3dac1c986f112ad0f167b883c50716202c66146f1a8ae0b621e2c3c51016107673c80d3043e3b847b8854f19861cd439d43c581a639e47b8854f043e3b8420e8cc3078a00b47b588a1071e18049ac8f72883b087c7708f710ad639e4101854f00aa4a841c885310abe45ac1b98f7307760fdc300858b0fa210721e2c0d3043e3b847b8856b1cf2080c2a78cc3005a012c039873b0e8a1d3413c8787101e48642c68e2505721a0417f8f5086b30f5406c8c00843f3dc410f8e790e92330c10782b1206a277a10fcd571cf21d24661820f005a153c5ec823d1e460914117875116361dec3c1877d20c21d5440486f1043e3dcc291838b13ca16342c586810bf626c482582cf08563d7c7b6818506b2029c1dd80d307891d263a48bd9047a3c8c11789b51aad1d260298e790a9e2f6411e8f23045e3dcc0be8f51041a1d240418379126209e46ab875116361dec3be90611012087c291889f0b1924c60298bd9047a3c8c7b9817d1cf23d44106874901060de42a7822f1aae1d4458d877b0f0641843e1821f0a4624c43468f6b1b4e0e547b247499ea239e401e8df505661d224dac98920c2204439f49b19cf200cc2ec83bb01b24ad216bc2f905ad1bc6117823d0de11d46048808f1ece1c2c79146f193123c8a0bec6f102fa0212378c17d0bbb0e44004417d81a6094c7b885dd06f2036c06e8e791aae09347af854f00661ae43f987830eaa1f0c6d38f650abe1544791808f256a05f41dd918d1be91ae613c830b0e6917764058f7101a63d942a6837d179a39e46ab824d244e00ec1ea8da70de23c8a15dc0db0d7102be04785dd0ea2429c94080af064a0aea4d7ca61082e22fa4d6c0351a4926ae85f801f097126a602284ed23b2066a4d3c55306fa1804a20462f8c5e2cac9808e06934b36cc73e84511cfd268e0e5807b00f213d24d0d1310911263e38393ee91db105c476498580960804518495b80d622c2488c35506ae14c46f145ad845614e42d680e28a07140c360872b0de9216e49a885b14da227c488858113bd24463918528913f1a045e4485b84a622fc205841314ca298c2f58665126a071c34091dd14e22f244b98a6689b71cb426d44c9966a3fba183c4c9130a0c1a345d42f0d1a1a2c7644859887611023a5c7c71896328c0c2819e8d931d2c35884868ce716c4070466da48e3ac2331c113008517be685885a8a6b0664503819e888714d422e84428a6b3a6c2238db688e718041be88ac88df06e44ad41a582ae45520cfc46f136210444d381a5033e227a0d2c46f083626c20cfc5ef134a11bc4d8853508e610244d4819f018a069491e45ef938a11be129847308de2d946fe89a70d92067a29ac5350bdd0b9609182e50ff917be44f847316ca106c4d391dd136114d623789ab04a626c42398b650812269c4d4819f018a13840d289ae89b71aa4305866d0cde21c2239c4db08e626c226dc415134a136c204835f1351136e9d889ad0bd626c4392891109b6) (q (ReplayFast.packedGroup 6 0xde41af82d1055a47443d88f0113464e6c588819e85a3202c00083ad05fa0d7c56383ef01ba036c03d82d104a60004126880b026e0d7c19b80dd01b64e8483b80f50c4212ea1d6c0db01ba00041268bd90ae6268c2be82ff066e0eb4a3b86a7084a512435c9190875b15cc4d1819f049a202c5ec80dd01b60de486283ad07de180c2c9859517de298a2cac3191c9d0eb600082ff0d36037406d90c504a615cc4d1824d10162f642be833700f201ec2d985ab026e2c541a183ad06ca1c5a1d6c01d289a151438b835f180600ac18b8483026643c43a283ad067a116454c459387de180c53b8a5303de279a2bec19f229e26dc42090c5220d15ce06e80db061510960dd85ee85ab102453242d182363402131c01d17ee16940b4886d2889062e57a855105521b220b2c9d3234a272408740019016098c0068379000236747a78e851f1a3dfc0a3c2832735038601992b4800315cc0008263028e003406e80db00f6094c1bc80e11a9e1a446948d5b072600ec6af84251ace059416892d682cb157461c866f0f5d03862b9800104c60034129837901c20eec60b83d50f5e44240198f4b0afa169ca158425031503860008263001a01e403d80d306f2038473e8393006a15341a38e810f8a1d5c0b281dba56a397a0b2c25303b60b542ae8af5108a121c37786e307da059488942d59cfa39ac744868b0c22116c81a90f881c315cc131800d01a60de40198203269a03845fc8f4a81c315cc101800104c6003406e80db00f201ec1bc82d50afa275c96b87bd05060a2c40494a30d0203841c98fa48afb0e4c7c442d58ae6080c0008263001a094c1bc848b05aa3c940ed85a9084a3e442ae8af5090e09dc37186e9262e09045b3442585163bfa16ac573040615ac0008263001a037406d807900f60de416a92d7084a09e414182890d0203841f18e0681c309e4129920b1ca603847a445738002098c0a3800d04a6034c1bc8d3d1dd6393476c839310163b9c772821507aa076c2d482d51dde157457a855104ee1b8c374824109fb2d9c07e42d58c220a2c343845b15cd08567268ecd011e3bac2a7821507aa3b92168c27905120f8c68a4277a08e4372046c5a70ea100064058147001a0de476a80011ac6359469e8d5b0c020b52044c59b0f1a42ca000c00d04c6051c06e80db00f201ec1bc8001011a022403d807904c6076c13b8169049a511213bc24d0449023676a825301a615cc7c78f8d0bc202340558757103605cc7c281d7849a16ca046c1db1daa00c46fc80d70afa2a7a000ced501a600042b98f8f1e963c947c6873f102241849418f748003094c069800101120244046808b011e3cac7668bcf002e3c94796854d0ad60d1c0eb860108e61ef45fe85930b2e165400e880903860fdc60180250b0e00ac9088723024204cc57290fc84c7051c00680dd01b601e403d80d306f20774405826304ee0b4427e8089233913f676a84fd0bc215cc6b186011ac917867c786011f1915ce7f491fa89fb3b5475182151ac634f46ad82d5982234a210ad1fb188e085213bc00d04c60e4c16a880b07de3b544aa827685ab202c13183ef06be2b1a13bced51abe3e847d18f931f1215342cc803508e5098e405839303ba051c00680dd01b601e403d825306f203cc13181690056447419c8ded241a17643f187090aba0474064860506ee120c7cb886f0d22311c01a91d71cfe1a2c9c18e8884c7077406d80dd01e6094c126911d1afa176416a826304ed0b569068d7d158a0dda168c1dd013e467210acf8d1cfa4d34792417984a627c20adc6012005051e06e8079028e08f4113817905d62cf419c91a505a20b54382853916762e420a3cded00f2037400680db00f6034c8258147042a0eec0ad8395186a3dec7948d5f1f423e8c740808f00664da42cd81af114e0c8c8e2415b87de13f484a80fd02b645ba27ec1d901e60b4443b8024863b29bc42d8a6882b707641d483a7072615d40ad811d0a89085600681471bda07b4030825310163b5456389e7153e2a849a9835f200208520a3c25301ba09342fa414582d2445a006c2e11bda0032096c12d219e2642096c1012551003617080dd223a0074006824d05c2037406d807900f6094c5e4825f128a1c6409689170822098c92c400d85c2037403c807b028e0bd4176800d223a2f2412682e101ba036c129801d06721c143848145144228240968411143610241318a1c828b007412981690e320c7450a85b303121eaa006c147094a0b849d6800d028e0bd40cf80dd01b601e403d806104a625f427a84df01fe063c0908a48801b051c17a82e102aa4eb40a291590019051619289f4801b094c0a382f505c213f49d6899b0602093406e80db00f201ec0a2825f025a19f409a8b01109e00320a2c2f5148a0cbc17a86b713e227744f685e1028913f60aa8301028e0bd40b8883d05e645644ff414784a615cc0a384fd14de523c4cd8a430cf7127485e853c89fb27cc17093ad028e0c0412680dd01b601e403d8253003a0ba455f84fd15d204b42088b1704c6102459144fd84a601ec03c80db01ba0b841268573028e4eb400e8abf06020c9438e825f025a19ec92c868f09fa2aca33dc24d04be051c18082e100f201ec131916c828f15cc17080dd01b601e403d867b14de2494a478861144605a40158121026a051c88e8932828f) (ReplayFast.packedGroup 6 0x1ca451a45f388b2386a2f7c55d253917866948bf91ab516963778e0e8b47071c24e8b8a8b3f0bac1144597992e0cd486a87ca883b093420e459586fa2fe220ec41d0b5200045e8457d9eaa32a46b0817f1c01121e0e58e52823f2bd437186e9090e144c08f448791ea187c12084868aa31b8c5ef452f8abe023496644a780020e0612983810f9510162d185f88703094c1b7c415080908e66f6800106de00041298af30a9614bc3b783bb12c6034c126924b0f96129c43282ed15ae08e402a83730e72020c29c803d17a22af45f980e10d3a0e04623875708ea3e6c3e287108a9700048a88531169114be000919a89e7067c27984f9156914b62af88168a2b31cc1be8c6a878b38241d4c37d1c210e662968ea087030df403c42d18be606241b0808485171d4c51541d78aba17520a3c14f126d017e722814700be391c6e2828b1c46349423583e12736083c106820318ee381c6eb81d724960b1c39a41d78516388c0a381d700be391c2a98d2507c20d1c3dd906105a1051e0a38e3b0516388c1c08e44828f017c72381471c5216641458e2307a6075c2a984731c89075e14589ad1c45051e722805f1c8e0a2c71183d30aa60f140eb8c7710421efc853848b0c02051c6eb870b216637920ebc28b1c460ea41c981d6828f012c01785530c7e0e14104856b0f7650c45c986330a5e1e1c2ff81c520ba2c1a02fc28b1c460ea402f814703ad017e6e28c771c8a017c6924389a55a41c4070428b8516202c63b428b8a2a391c1d4828b011a38a2145ce451b8a15a43c18755051634941cc838880bf017c14545159a4a39146e28483841e10be2b4877d10120e2c1d64403a38642ca1d4c403075231dc1298de71a49100e72283a918ee083c6e243a984a6051c04241d7878a371420183bb13ae1f143ab842f01a634940708de50752075c71444798c022a42217c3c51425100e1e28d25079f0f5454443c586fa391202fc5751c8a017c1e2837907160df463b8c151c450f1602f83c5041a083c0fe8e0718ee1f3c1638147275e29821e2c54f16361e0c3aa87c31b4e388c1c483e707890e26714903b0712210c06c8c76878b157c0ec80730b4e02343048ef0875b153c30083db20d610ba1d4c3990712375c6e28e450406051c4f2438990aa051e0a383911c45051e1c98dc51c8a0d0400081471c8e00247038389101e1e1426187c88713371472283410002051c72380091c0e08343568e3b0d1a0de445d851c828f37147228389041a051c703438986f237142358d24828f00041bc8dc51c8a44ac70a83890022349423583e1028e080c9cd817d1bae09e423c438980020de46e28e4507a601f45fc80530406375a1a2c00901090c5e1f08a8885a308f411789891bc90a2e1c58dd700960f14692426d81b20e243a042698bd606f2131c01d0df508e673e837d1d09085e06c8ece8343471c9ab80e283171c1c3868713135105a601e816900aa01f20b4c03d00023ba20b2c97923de000484341458db23e0c7be86d51f01048601a81a081eb110ca2840a1918e104c20188c8813b0f3c85d8091250d01ee0b0889b062d01e66228c46804b33541458cb8801b157c1cb40018002007406e80db00f201ec006802505ee340408d854a804b0374783400d85a2000419b800d00c2094c4d1819f013a00946be895d01420eb41c98840814300845f64025813a0484000801d01ba036c03c807b004a051405080f385ee191c15a40a180020cdc06d80dd00f2027403d812101421ae44d1819f001a01841d64025813a048412980011346067c1688337001a037406d807900f601842ec802501421ae41d640a1803a03cc13a842502d246d2012c09d0242094c00082d11016007406e80db00f201ec17b82b501e6191c0128169005602848ca895107d2120c27b93a0813b000416883370aba027417e8add18760b44000809d066e157456e8bed05fa094c00e86ef031630d41ce85350b9223aa04ec25300f20004126833705a20594405801d01ba036c03d87490dc61bbc04e802501ea21cc10b818b0f320e720c5c2d10aba0074129818b24f22d0210bc6190c92362417f418b85a2202c00e825307da23bc966409d84a6000416887490dde1574405818b013a0fb42eb826d0739062e129800105a21d2437180db0242093419b801d01422d041d489d50a264ff2090c2d10002093406e80db04a604842ae85510c3e062a090c0dd00020b44126922705d646c412989a3033e202c19b80db00f201ec09082c904c60d7c28a82fd04d2085c9dc8344842f0b4412691b10b66202c06e922705d6120c42485a9003a0fb428585d115f5048606e824d244e0bac09085a9236216cc10b80db04a60ad4243941716761ae449a8a4d0bb229ac38781bf07da0ebc0ab8a65162608e225dc67f1c410eb61298be314d90b461c9880b00020cdc12680dd01b601e403d806104a62f6416882f705f6167c2b980fd0dbe0eb41f78137084a441c18e43ad93ce2a6c55090cb12790b4600083ad05fa30d41d6801d01ba036c03c807b05a212ec2a5ce331a0112ee1d682d109760004126880b17b2007419b80dd01b601e403d82531346067c8a78593026e0ad407983b302d2254225dc00105fa003431682ad0a6a268c26f885f033e070c561851b0ff61f944188a7b0a950b4640586df00020eb413c824d17b2)))) (q (q (ReplayFast.packedGroup 6 0x384412983c5023e11e4709421794261054468411f823e31a412d803f042e0eec951425b9c121ccc10bcdb5042e0de412d83bd17f238221dec11f18d20e4410b425b823e31a410b80011b6a384410682031bee372c39d805300fb00fc03e4217823e31a46da8d17006638442a782170406372c0298083002600fc3ff8e09078a37741a387c50eae4c940704217842e345c6da8e1101a610749a68ddc842f047c0428c68823f345c6da87450abe3844107854f00c20e2c06c811f131a0f64705825b1c1e169c046852d1b9618243738604823f047c02f8e1107161d1401484290776382c1de85b30bf608f410b4429883a19bc08f805f01b238443a2855f041e1694363884515ea0fac9d58e0f20ce238c214838f08ae3832363ce11071600a42fd93ff042d169620e83e71161047e06c8e1107161d142af820f0a9e00a403085a5023e26322d2c3d91c161694296411f9c221b1c6e588a10bf6047a363c5a9003a1ffc2ba88330136151436391108e8b384410780611c120d641ea8dcb27fe263239dc73b1b6a38241bc8009083a377406989d70f8a1d5c0708d168e773824399c3d51a2d177600085dc84f70a3c13d82911b611b4e02083f48d17000461246038d16512c74043c187823ff22f6c9410ba7243c0838922862f1bbc2e940e587ca039210ac55b006a40dc23583e10efe429c10a8bf284731534399421587c21064859410f8dca1bac08741db83b245342f68fd721dd056e0698c470d2200d41ea831706fa1cec3e2875702b6107410a820303b5056e1be803501a652cc0ad8bfd07ee08e218bcc470d220f540008119179a2fec06d80dd01a61b4c20e831707ea0fbc3a2803d0c051d167428c470dfa2b247d7874514be3e6c40c46d39d0a1ce462383d5006a3cac04792b523f61d5c63a87c512f21c4437e84671f363ebc23a92da862f311c348800101a652cc18b8e85188e1a441ea8c7512f21bf43a288190da627347cd8439060d1d1637e8e85053639da39dc9d7068e153474246fd8dfa372238ec053161e00048a146fb85f607da370c61f281d1b7e5cd8b688d731ae47098d23030a38fa036c96100da01bc446443988ea10e236cc4931b191b2690e936e887310e400f94008d731ae40c1817f1b451ae66b981811fa9165e2cb8183030235c22cbcf591fa516360bf8da30dae3692226cfb51f91053e0e68190828f051c0a78465089a40322bdcb43168a1154231901e8a2b000403e44d786f2021225bc33521aa030210bcd171c22085c6e544a7866a43541c044479cd20e2c28a43d786fe20821e5c89704a906d619987751619045e1668b8881830304223825306de2792060c4a7088e073c12980df0182483402b84b6818306d42e481cf01be03046dc8117088e007412683d7096e2e249c682c70bde1cd4567422184a61f2a0dac253088e1dba08bc447003a073c08b85b10442135c06d8119179a06d404183cb03622bc42cb44d784a64b1c0e792df01bd0886223833707ae08841e583e909ad111e19b81cf04a6000406f80c1088e0e741eb8221010e2904282920d06ed111e000896d039e037c0608db9083a007419b824d04a60e741dd83d70af60bec35c858d241a445c364844708560fac5c046c9907a2484096898c8d73000406f80c104a6101435c84a91a0d1ae6006890922ee12fa2bdc3d7000225b41dd841d049a094c2bd920b07d60afc5ec800106f2094c069819f18ae446462589c10d7515ee000896d04a6067c62b8bd90c4d0f5e1eb85970f610f5e1f583d7094e0fa40e780df09af030412992df0af623f4215920c87af0f5c13c83bb083a0934069800112da2f643d8837918961aec3e3819f011e4f140bf939b23f615346e043d785ee0bf41dd841d05c2093412980d3022e0ab42cb8b2d07d20afc26b837900022f6462586bb0f8e245c554808f07ae47ec2c08ea11d721f347f144d7822e165c2d882f7003a073c26b8119179a180e45a81b489af09340e784d68b2f0bdc12681cf088e129c26bcdb9171212de129836f0b2d111e000897d1b722e243a543d793e22a9c52d8abf14fa048c3338794854b007407785b124a60f2a110c5771b5504f63018a4682732074429410d858e135a033c3db1a6e0f041dd83d71b42019c6c980e5a2ae0d740098015130d019e35c8d210aaa0f041dd80e5027236a42b0941320a60de400a803f18b6506c6cd8447027e1b246b189851a8a019c13c82890eee3552033cc5b006e019c2aa81ea80cf03943bd87830fa61d74086813f027a366c6b186a312ee35c46aa822125fe019c6a641398d72348401b83d71b4215541dd82a1054a114c25b83530f061e043ae881d20fe04e49bc46b987ae36841e083bb231245ac8c68da90db2455c6c985551ae21b5c1c783911b36316c35c926b21c508862aa8220873b0e7412980a08db30a746b846c9852a082c93a46b9888a4de2275c4eb0a22142425a87270b2113ae28886eb0dca1f6c02242a5a6320a921e0c3db078110d629f8434834b13ac0d24485819e121234ec001072d1a3e00092408b4713c42d145278e26149a02bc05723f11a361a08a9c8cff00049c2467780024362337c5a922e5191e00e872921fd18ce13c8b268c4f3a7c3e346218cee404a302c1d91de117fe2a988ac8a8715845e544358a8610d22fcc01d1d650c4e31383128beb) (ReplayFast.packedGroup 6 0x214e6d98e030a9e214c0c2407d80fa37e20c2ce01011e202c6fc8b47030a37da429cdb320b237e41be884389864e6a3e8c84300bd16563e88df91b66213c2ca8e02909f0f5468a48438c5a130c15b862d0916380c356927c9063021c02f48238c76017a3d2c279010e1cd224dc49b14711e6601a802f007631221b7c36f19d241ca1b7cc7f125a317a110c36f04411d061f3855f011a01cc28744b181b2155458d87410f06001c2584771895e0cea3a5c12518451c4600e92048e1f0b84a3846fb8c0e367a33cc6e50dd6011232ac38f0675133e26789aa8c4f4ed4215461992fe3eba2f6c2071cb9167e22a872f120515ee59f882288df3f140bf8d9280a34624020861f0e960aac282940e809f013c0288af0802f034c00b80aa888f04b42f6443f81fa2e92162cdbd08ce3b02064c01d01910a9646982c511810776016935e832b0f8499840f785521ac486240bb8552187c19a824d01ee0bec8e481dd066a093407b82c705920bec15482530c3e1b3c21f84470a66167c4f582a515622acc2c080bb018a47040dc913f1c8637346f08dc107a61c44854917081770aa422382a50d9e0cd412680f7087e27ac16485330b3e077416382cb0e56094c9748381084a011400081b30dca1f1c64786bb032a189c62580bb2791111e19a824d01ee0bec4bb41dd866a093407b82cb0e56187c0ee855d0dc603044128044887f0b1c17d843f0aba25da07bc2a90c3e2d8c07b82ff242a167a21fc2a9054a093419a861f05f60b2c16491d90b3e0bec19a843f1bd211ba21fc253033e44fc21f800112ca0f243bb8e371c3e37847218d210e7a085221fd13f033e111c21f8c8f0d7637342cd83d31662527c01d8c5e887f094c4f289f11242277c3d889f30e4206fc95c8770844b08fc112415d887e19542bd815c8baf122c776415d8c3e09d40ae8613029d16b61af89648af751c43069069239a10fc2998335059245cc0dc443f81f225dca384193887e1b8c3748193008a1bbc0cc855d03962b742bb8338887f1b8c0c9850f04aa1b8c3748193008a143c2fb85de8327064c2bd86ef087e40fc3898b4120ce23da2bdc01d0c321b8c407443f8c320074371880f0dde072c0cc9115083a19e42d681930aba03e45a085d70af61bec1b38055087d1bee8c48b410dde12bc55688f28cf3186400e86ef1f4e28f49fe8679239e06622d6c0f9003a16b42ae85c9173603f22d6c1930c3200742ae86ef01f221142b893fd0a8a15ec07e836d06ce420a2bdd03f2066066400e8f1323b1064e38985f481f3193c07c86e3003a064c2e293b50a1d064e07c86e303262c54a3843f393b206620c9c0f9003a1bbc324864f0ca209449f382550396480c50b92631cea064c0b180410f310c2e00e914c84a308bc128910c8327004c0c940f981f2488c32891cd0d860c2c8348aaf25b22de2185c60d01f303e4a3841f5883627c207cc57b003a07d438781cd0ca21a8c34d8727210a011437286bf033240fc07c8e7525762abc18580410df62e948c783f283eb1a6c00e86490c9e1944393910d008a038c3728199207e184c55785ad03ea412c125457b8e2e00742bd870f8e1e4f9c83a839c8af71c9c34d801d008a4e5c24c42db913a0b6a10bc217082e284a18fc31f0b9e238a22ac0c70969096e22a8b430af6096c71a42b98572103c47642c58e46222425281c702460bb416287fb1b1a1e9446a8831033e46144654831839a30ac46784e111951e963338842858b199c17681230e4612943b187a510622bf416290a11155210e4b988ca8443088411a4833858e3c4240bc4250e69203e2ae86e90b92237a3fad25109da4bca3f8c6ef0bb10f7e14d87f2830b06141ef81208fa700d42a9930c8f9b09346dc8b888f9725ec0a74017811e024400b47c999a60f6c62645179cfa0f847434109806e04240f543718a2e0dc215ec2bd18c5190600086408f5f011436083b08f57093452b4795864239ca3c6c2fd1bd915f6062800101bd112e2be819e828f112c0a38e2d00bd112e0a3893700be112c7154691872a30da1ccc78d0d2101e6623807907311e363c681ff041a35123c6cd37040e349a3bacf6304063b7239ec7750e7a00049e647779a6e3614749473d8eea09340008381179a03148f08bd904a625e44058acf1b1e2edc39a873d11f62a323bac39301091d961229392822b04548c3800102311d4e44a86048ea32ad424e89488e970aac8284745a5ae0d1c7618c8b040a395a39dd2f50455096e231825a8e670a5470f46c78642047a068d2bb01a20f8a143c285050e017a34ad041281116fe33386590b7e1a5232cc1bf197d1696080811e8a3f193432a854488f31d9484f41a388ea068a22dc45b08ba017a22bc46718e50f1614190c0823f38441e28a4b18d236d408f8e13085e345a1e2c3a91c1201bc9f843a9823e384c7088d1704721efc853873f1bba1ef440487c50f0a18041be83d3078a31a41d480530aa636d4235918b0b7a147c1068279047a148c3678df7212e492c2c385310a760b1c34086590e690ea66e5811f1c2636d41d48e1108530f4c21443c5878a36d2214c60118210f16708838500c2292c08f8e1308d6345a1dec0610675096e230805e80df01bc000811f1c263844525860102f101be08f8e1304b631a403786011c2101be1298945152201bc4f8425b9016)) (q (ReplayFast.packedGroup 6 0x14d21ded3cd06f50eb617e84b506f6021402a848686d32b8c25741e381c200240f180410abe14b400e838f075a0da45998365077a519c3388af51afa22a44d043bd866e00241d680410abe00741de85c7018d0ef62ea8b9b0a8a181c1c684350912410c21843ad855a17921b4c3ad0c0e038400481e30c12171c1c785dd0082157c2968d05003a093c9728335077a0d841b485f90d3d0ef62a284d506862ecc07e8ba513d603ac4f7926d13d90eb60708009071e157c2968af51afa48342ea912117b6496c12a41e381c2276400441af835e078c79940a5814a067a1c5c6070f110df62e793ad0dde0df42cf8a7e86fb173c2e885c9275a007437686ef06b729cc063435786ae007437686ef06b617242e88a730716031c1c586ef0dda0d6c2e4801d0ba229cc28283eb06ae1b9c34e84af06ca0d7c57d8b67080a021c117837d0f550e2e37786ed06b6172400e85d114e612d44b2811c86fb250c5d6435b86ae4eb45d1435786ae17142e5801d0dce143c5cd8def095d0d5e08e85c50b960074373850f173637bc07e435586f225921a8c23d16f50be689f8273810e011a10dc65b2156017a08ecfa106aa3e2408e8fa304363b9c0408e8084373e8408e8fa30c020d547c490890a9a423c74089d706a21efa08ecd5f06aa3e24844908f077a333474089d70f8a1d5c3dd9061023a09cc12a822f05f2216c794803b04364a149cd83211ef50be61aa8f892112423c74093a317f104761aa8f892112423c1de8ccd023a3a047d085fb18223b9c9cd82790c12014c17c8607003a412c2ba82d30f1215047a64355877a333401f811d06b60ef41c88ccc86a3429c85993ff1e5109ce7d080d31d02357c139854f083a3ca404783511f12423c1ea91fa86a309cc20e8f29077a33346af811d1d020004069928f234e0eec7c9838907ee152a139c3bd199a00041298fa11f461804548908f10163e22137c4d31f323502012c02518fd08a601d8e6e83e300e401b8bc680db2584036895b125107964de81bd810e047a0bbc0ef054e48aa031c3792346424c03188e6826f09bc58f8272815309e440b84c2804f0e3c054887924ee009c031c5eb21ea06f2013c1e5283605dc054838f24ee018c80c901516ae33e48b58e311d6e4fb43c187551b2a21e41ab802703e23d0c0478f1d01a6029c0b884eb1b7227442fb813683e30e3ca0d817703ca02a45ab83570026018c93b83550a6645ac7189019202a33e475b93ed0ef61e1c114822f047a07c4787430997b2328a0c0c29b053a017a054c38f23460e3c8b581e502ee506c18483512032405405491e319f102a675b820f1d6e15646ca80331c6211940c082a110c61d3c3c1800b0eaa03641ec80a886a30e3c031430983ca05dc1c78063202107961c7847512210746947853125350616207930e82ef0e3ca0d835506ae018c8b58b57205614c42a3801106ea11d40bb81e503a206120f2cd31190e3ad41ed80d90c022bbc12988e0830b06140f28c5504733f948dd83ac83cb18042178d971a3a4fb43bf877d214e20242c585230b7635aa0c2cd93096233da0bbc38f06ae00441aa853106ea11d48b58b572056018ca0d8177030a07460e8820f0c02080c62a8c6d226e327c1ed93ff175e32ca0e8c0671b2638bc67b901701b20a8410080d51e1a023c9ff8f40830b0e3c0318b5706ae00441aa853106ea11d40bb854722d6506c0c280671b2638bc67b80d908de2faa0c2c38b0c02315467d8c6d226e0f6c0f286d719b105de643838b1d6905ce5d8853481d725c44e140e1800212da04fc70512dd01f618490b280ef42cc8528988808f345403b8c67008e202c6fc40779c0601dc0708e0480ef01f40238df907160364014855f00ee36cc6fd8c1f0b4e00746e4904b0aea24143a0407d808e37e42fd86011c0a01dc0468dfa80ef011c6fc8db3041e153c1c580d900c20f0c19f8ddb083a195445740479b6634540238e0500fa319c701820f06fe1bc2023c0470c02380a023cd15008e380a024c08f0ab60742023c34104721efc853804700fa381439f80eb1bb6014c0b98dfb013e0d42023cb8318ce011c1078db2808f0df42a680d904721ef440487c50e9a0f5428e922500ee001c0238049094a24bc0e3879f02ee30b2075cdf91b9202046d940e1890636ca040c37d085101f62ca807d01020eec42940819c0602041bc8c3706fa37e2040cdb300fa02043488df9109e210a040c07d0fa237fa03ec76503da0f3430492d110b6376c0ec8db31a2a02041bc807d01d60eec2e3846d0d32304c070879a810336cc42d8ddb1a2a1d941e682531c0602046fc837d109e08e454484070f8a1e140c240eb83da4b442ae807d23ba3212070c279273637e203ec55d03b201f42d393fd01d6176c1b087ae80fb094c0298dfb0786038403e43cd80a61bf468a84270aba380c0f681d90dd24b445bb8b870b4e37ec3c891970fe20f347004791801e4bca374c6e925e51bf621380530e5e48ea070c0e10f2250b440a41858ab6023c0e88c67003a169c01d81eb04f20fa40c2855d01d61bf4122879b084e175442fc6e900891e6e2e785e48dfb014c9c9924b212e17bc62044079a2a00ec2ad83411bf60fb437780e10f0607ac13c85e481c3156c3aa87c30f3603846d384072559165637e859490a7216c6ed88531a29216e20e82c10ffd) (q (ReplayFast.packedGroup 6 0xd5e37983570de912267f089f0867b122453142818776176419e427f8c5e09fc14b82808947007c00981cf00021d1a209cc791c2d08166c18c5d1b52359c6a3820507ad07d626f81f502f2279c27f84131156094c4f88c57082a0e943db89e506be1a3c2b681cf1a0d104e4fa89eb02f2279c0cf81c3082e106c4f489e513e20e9425183610bd60d7c4f6848d17161fec3f2866913c21cc4310887121d105e6209841102f222aa0fac19f13de07d4455892113d6094c4f88725093a45243fd87f70fca1fac0d289ed082a315c1af89e488df073c23741f58a1207d20d2c1a50e0210d2284c5090a16173c39490e913d11466442831c8a2b090c5ec44fd98de083c6de4493892648dc8a586d889eb1b5c19644eb9b9a0a6c9b64497937e4dba247c6fb26dd051e2208bd3028d101e393840681c303840104435891e1d2a1dbc5552165045e0d8811686e716ac1db42df8cea10d2112c68d06e507461c881d0812f025c11241dd807607720aec5610d2d015e15680870126064c35184af2892046c0ae82ff026a0b7c3959085092e015c5db835f17b2093c72492bb155e0cd444386d3071e47641dc83bf11e1136e37985631129075684886328113075404444d5a5f21a7a239c54d08e5134e1e989a688ef11dc5aa44bd8bfa3cda103c20703fe119c03c429985320fec25e4299872602146f6904485030a0414c8db0899b163c26d44a3874a2a5a103c619094608342f641ff808e07fc10682071b5907fe6e081ff1ba509fe02f817d04fe18ba25ec3cd0002002225bcd7d0bb248344e74449896e38f470f84491c5d12de997846328dd129e68c819e85cf00742ae92210bb60b9c97a4185944a061448944a398863b22244c0a5117d121e39581cf1b5611be010857d0f61069e0d3827688cb0284004442f804e202c19d40a1885e094c0508431804e4fc419d40a1885e0074304855f014215d45ec904b00e61aca050d1a3004e10bc12993f113ce02845d2835f0e2d10be00e88ef085e14bc1ce442f84aa023420088f0885349a4207c11d08ba011a1d4c295051e0ea20f1cb2d03c5101e3278bde880b1e645818c83005234b21bac3ed07de0df428540cd819a0ff41688374806f347c01b8d2e87f70e541e6c02101090ef6815868d10160dca1d6c39125350e062b0861f06150dce8f88d2d006236da18ac01300322abc27a42f3a4ca21da175c4cd217e1f04585802a859f0dcc254837684b309642518231033e0b3c1758417038e22ac17982fb11a6161424d88ca85e70de4a46821685d7128c1bc82530042047420a8221049a1fbc4f88bd902b6302c938861509650b3e12c82cf04a6105c20a8a7d024649740c442cf84b2105c460812324ba232a12cc2e105e60bbc20b89f31bda22aa0c4c8cb04a62ac209ed13f1061046610b835f0bbd035625a811c811f0404091866704b2436c32c408390ce2eea010c4a700420bf408c8381018a0cdc0e78acf011e1264041408f894e094c39e8a1081070bf417d8573220e4314319402181060e04062824d094e2f348f0811904a60f244b2802105ee0b3c09e8acf09663f3475e829b1c6d00864b282530792018406982ff04f2101439e8f451b363af4047896907760354810880b004104f6126838117b2031419b81cf05ee41341fd84248107129c1c0833704a6062402a87131016020c01e813d07920bac4dd82f704a625945238acf07de0fb490587030e7a210209ec2fd09320c541f7813c862b094c381873d0a6a1a9c377874885d7129c405824d17b2094c06982ff079209e401085931a8a3c6c785879d1cb10b3e17b801d039e16c43398577209e2432166cb3d047a1c7483782cd059e0b1c19b833505d60c54a224017901639dc1a885dd13724db47798617006a0f541de8055010600f408f83ad0f720fa43e28757010a107400b43bd86a2202c4dc8a88875b146450c435b8e3a39da1aac8a30206223a1a8c73d1ced013e02782768583047c7a4829504fe39b2087c10f181109de28a808283b344740d6872b003a05bc12a85f703b2031c2ae86e311ea09dc2f78b67109909de2d485a7152e17c20ecc25502de1cac0ec85a915a62dea0ecc2550e5600740ec855d0aa107660b782550e56007453986150d5a17441a88393192e215a0b7c0c102de174447b416f84ee05bc88e81ab018200740d68255263a172448a81d90e560d543718bdf058209443268925023a0e4c83e85e285831cac88e81ad04aa4c742e483550dc600745ef81ab122a0df40d4947104962d9c3b882c1097a33d483484af023a281c2bd4355803a0d6a13bc0c111c50766060816f0e5644740d581ad0916095453f81d90aba1ab406341d98916007498e85c904ee031c37184fd0916094407e861d110105be060857502de172447b416f91ee0954122823d03b21cac2e883550a8a42d40dd8b710032006c1d683350dea454c0b7805a875b1cac12a824506aa0df437a43558686003a060c0c1275905be27f850502dd0d16371885e80430bdc17e806105c200841a2800112ca24ec53a8a93038e28041e485c280430de40428379003a037406d8bcd12d2008402a803d1e263402010c379083a0bdc060833706aa046406e83af00422b746be855d056a19b4434850a86ab0ef417b82fd00c20eb41aa83c9079a1cf4202c92113e618f44f043cd9ed2) (ReplayFast.packedGroup 6 0x30b203dc07b25ba2c1450641e58c761adc1918b24838f14fc135822c834b1a4c8a5902c801303040044187a25a0cea0b6c72f27c505aea1b87c50eae05fc250800b23010196106802d0ad22614032877b05da4c1a0a4c5551949049e62f846719210306060825302920384000818722ca157c09383e902d6140412690af03e905ae38287e706e9049e12980c1030e45942af800101c20cec0b685370292507c09381c707d9049e000814904a603040c391650abe038419d816d095e0d9c4a1870d283e4bcc29b920d0d9605ac1f687ed03ca049c0d2824d09ee42bc2bc4127800234ec1268f1305b6049a0f2c0010c8221f40d24127a15e049a0d2c001067612bc043824d02aa2f9c85791aa830f0004070833b02da06940c380011b72250c26c4187834a00040a481870abe038419d80c104a605b429b83ed095e0d7c0e3c4a326b506960008149030e157c070833b0182094c0b692f3241a0eec1bc83e90d1636e4257894308f6137428581cb049a435c0d241878002038419d816d04a6030429b920d0baa169c0c380011b72250c51b4187800205240c38253018217542d380e1067605b4979920d07760de41f6868b1b7212bc285836708f6093484b81a58f960b7449290af13f62ed20c3c00101c219520b6c0e11bd9030600081cf21aa03020abc4a90d5905560e7824d21ad052612985d9025b03849d6412b80024d0a08cc12d0ba5040600e8fb0816f03f408e409f842208341058c5a811f03bc915404d8aba17bc2ea400f813e01345588171011e2adc4a28125001e27c405b8a6d05de1ff417c876105f61e8c1268a7d2532296a05bc00f0f1a027a007c00f1745027e0078a9f009a2ac427d8945020606fc0478ab7024a2afc50086d9230a4ae43fc82e105da29b43b48a7d0e322a140aa9163030e2b049d688d0809b25140478ab7033e013455f93a914da027c560870f01f2140ca388abb05f629f45588495024a1ff484d812a813f067c0268abf275229b44a28233023225140cf804d157e4ea45368ab1020a023c99d8ab6809b067c0478ab70cca251409281c70e460134560809f14fa1cac9238a6d23da2ac204fc04d15821c3c3918945038e003c54f808f156e049442e8abb09c624bc249850901fe18b412b828d056a29b2026c945001e2a7c5de808f213a2ada007c945011e2adc0e38495009a1994391800f15822ac42d1863524ae4ae44b987fb14fa29b417087e50e3223a421a8a85083e2aec307819f0fce140404f400f956202dc02687230d0225140e3808f156e049400e92b9095e29b4395810110ba1b040cf81e50dea1bdc8c2881f14fa19340078b9f05c20aac16c4101928a01340478ab70d0212bc05b849515762c7421084e1150a402c9339160816f023c55b804d0cca251424a81c709be13fc6c68ab115761fec3f28434809b023c55b8945092a049455f872f05ca067c0268ac1016e2a1408084df09fe2ac455d815708e245243fd87f70fca1fac0d241018d86067c4a2808f156e1bd4328864915622ee4043816d086e20ac55d40b7809a2b0455f82e5033e1cbc0478ab7128a12540928155016e0404536865104622ac42388abb09fe501a080cabf05ca067c0478ab7128a12540e38125020208dc3b18233029108de55f82e5033e1dac29e8ab0816f2afc172819f128a02dc536867b156102de55f82e5033e0554197804d15821cbc0478ab7128a12540e381250ca6357432888d1035208c428d90790ff61fdc05b87e50fd62a9c55582c3157508c626f84e70dea1b0455d404d957e0b940cf808f156e251424a83bb0e3e1f5427c87f70ff21eb43b48827046205543ca83250d6e2b84307823b061a08dc85c86110c8601348594231811e2adc4a284950faa1fec3b1872f024a2a141188a6d05fa1c646d58a7d11a227c4174806915f908c60478ab7128a1254119823085cb4ea4536894506322b0411982e486330c649d48a6d0e5e023c55b870f0a0a03e4a38885d0d0a0bec55d8a851f3e29f218cd3a914da1cbc0478ab7128a12540e38c3f187a0b8453e83191582141407c868527562a1426092d528c21ea407f847886330b84172c08f156e2514092925d15610b0e0d28ab0811f023c4a2411989e22ac2047c11905862afc0e3808f05ca0084a388ac113e20f2417a849b15610b9604780010cfe09344f890af023637a2161c08f05860b9454893a9004229b4a38825915810b9610b82c38e5e2ac42548671011e1a9c07c8ac10b461fec3b193a917aa29b41728a7c811f2ac40cf808f158213e40df85a3093a040c3fd87f90ec61f7c3b49163150a0b0c536933d04b20b942348abf152229f420f84a920f50b0e0cf81030e3229f432c82e913e1023e0478a6d05860c64393865105fa194c35584a9042d0c6655f808f14da067c2528ab10206220c3fd8763063229f417b93ad0912234218cc2ed0cb10b0e33e8a7d0ce2067c0f2cabf05da048c50091851561023e0cf827903ca19f43388959011d07960f2823385de27c20f2c19f1562127413c808702020be411982fb14fa048c32c91850ec2079437f87a305860a1c14186a31b7908ce13c819f15621cac0438abf140218a4119867b23962a14361804513e2083c10481fb0631023e08081bf0cfa19c453e8abf14022be4091905d011e24bc31692d31509142690388010db1))))) (q (q (q (ReplayFast.packedGroup 6 0x4b945668001066e0114263912b0971063e811845b2879049e0f68127031e08149b082070406098470f40e18dae0382130c45f2045081e10182010e7a33aa0c7c45b024e080c10081ed031e08160f68206831f408c39e84570825057e22d8b4a824f057c0a2873d024e082475081450e7a049c10481ed0826051439e812704122db20afcf17008d051613082c51d39049e0938c82818b13f471b40bf8592431202ec9670966047202cc57f0b0627ca02bc057049a2f6402e81b3036e016405f80c50f9605141c780c102be046c98983690fc20e720afc38f12f251c464b8ea302be12bc32d89fb181620fc10289251f223a2466a83591ddd057e3979177059e31043544145818a06cc0e5802106e24b7ca388c4102da12d202bc057291a017402b897904aa090c0678f0880af015c02e814504aa033c2ef4145866e0024127814527522abc8749024828b002400e84af096a11d41c7859d0ac6182c97387370c5501760e680d712f2037c00e805d0e5e1cac398833705b600ac0dc818f02be05144c98f12828b48ac32d8281028a0b640638d7d0e8620da0a2c3f5129a0514551405d92f2073406f80d705ba4ea491582e500120bec02e81b9031e0fd417390e907390b9e12a889711ed0b9661f82dd8fce002416d818f096a12bc1c7835f07ea0e7216dc47d095d0b661bc84b506f247bc19d42c3a692021a15cc5cf03b3030400481d8851b2abc3ff403fa91a00fa137c391067509ae1e68001025109a61638335066e38620f2c73103c9098e06080c684c3116c6db845f1d490966213855d0fe9079e2a781e70a4a190a04fc09f0acd08de0828822844700f497c827683ef1d6422d878e83e3340c0628d6e83df07740f541e39942277a0e4c1c903c6017c14e8c5e83c70a6c14f8c908393047c77d82a1190100fe043803e830b14fc30d861f167505ce0cc844a81f70064009827681e312ec7dd40e18aaa3012066c26f008d02960f88db68147216422080f104b501ee20d800e80e73aac004911c80db002419d403f93f6111c02f401185fa01ea004c06d0012004403980a5007e01cc008806d01c222cc00480a303c614b46f49408814718242f580090abe00742e28193004e0d848ff8545071606ec8c6933905fd00fe0398011019a01b4004855f003a03ec0c2918d02e600fc19a86090c0e064451f88290382171411b8e8d014610fa0b9c0fb02e5061607d801100da0fcc0044173839201b207dc073002201b400480a587d6173c0f1819880e7033407082548023033407082550022173c279807300da002400885cf03c60fac1f3834f01c2067c07d8173154a102c052893e82e70d8c54b8277194503ee4658889014b0e3c40f407380da002400885cf03c60fac4cc8073016a0bf417b91aa80e703840368009101633741c782228023038403680cd04aa181c2ee80e100da00242af80cd04aa119400880a30c1201cc3e38c4b174a0f64052830901f6211c286908b167103ee00e85c521ba3a34449407380da0384004855f019a0954304801d11660d7c1b08073008a03ec2e290dd0f1244f417f8623231a4ce207dc06d01c222cc00481e30a5a50240d987790a1a05ca051c06d071e0022008c0e100da0024066855f003a07044ec835d0022005484b81f70a7214ec96392210bde409c215864701461b04277833d09d21b12075c40107390336070806d0012093c04680fa80db01b40c280cd01c208d47d580e1010a0e941f485cf25ca03ac6514185819a01b407086090c0e06141348a971f5607bc31082fb10e225941b5826083df038413480cd00da07bc4d782fd04c6105c15241ef830a09a42008a9701c23eac3e3806d019a171c32286bb28460fdc2e783bb03de105c46a8259111107be54a8a5114ea0c8c0f7883b1939098e07084b5152e173c13189f3124e28b45059257145109a6070823484c312cc5d2418581c20212066c0e1042d01b60708f1d0c1203848d18f1d030a4b940368085095a0dec547406d81c23c740c291a3019a4bb491092e5003a01b413093fd27ee098e0428ad884c30384042837b18a62a22036c0e11e3a420c0c291a3019a4bb415c92e50bd6021417384b50fb609a41308c5308ea363c17e806d26ee1f1c330866b14c509862678ef90d6903360708f1d210617ac00e85c50b96033424590dd12c903360708f1d210617ac39485cb0b8a061406691f30ea6098c2568ba4819b038478e90830bd61ca42e585c52346061400e8011019a1b042878b6716e24ed425580851749033600a801300220ae478e8729210617ac0c2801d0fb212e4a048b990bea098c06686e70d6906160c2825784a60f4210dc6cf043508ee19385a484671c9c12a82330b5212fc338848502dd08ce00e82550466167c35642338dc6101a118c0f90e4e0074a38833505f608c436485cf0c0e171418f8233032e40fc34a4237a6de08ce2e585c50c4d08c64718f1d0a0a1a141e540a38e6a182430381bb014508b610782031929079696c860a83934a8c0044083810604f20bcc335084905460a8807b088d054603d811f016b09844ef407b801e02d4a46824f187a0734396831500f645ec0a8407b80f6054649089df13d6278c0f289f502f214144f340b5a91a0b841278c3d039a094c0cb819902a203fc4ee88ab13c224844f58333016a072424e82118246) (ReplayFast.packedGroup 6 0x3ee41e980710f8e022c00b906481173a4c66f85fb007e3f642aa808b1f7232d41e9882100e21efc3e390a721664ffc799408b807e3f6466f8067012a022c2cc8fbf0e1635c43e380d90005022e01f8fd900ce025404585fb1d26337c016947f257a1f1c1668506812b00fc7ec85fb1d26337c799859b03e651fa045c03f1fb2019c2fd8cdf1d26022c7df8d7101b2000c3e3870b1e6643848e183b681173a4c01f8fd90bf6337c2cc947f20de431c3e340039d263f642aa8017000622c45f583e512d5012e08f8ac91d2500a601f8260802f00a400b825300ce24047ec812d02b100a66b880171016337c0698e9300523f642aa804b0962000c4258beb06f2047c7df859707ca291a025c04b1e66005c40593ff0f8d012e749801700523f642aa880b19be034c5f98e5b285a1f1a00bcfb901163f642a980170096337c0008d7107aa24f40108f7f01a63a4c04a835b0005025601a811f075207ac40c8783020602b2045cfb90096337c6b883d501a610747998e930ab6270403fc2991371012e00b8fb906fe012c06083cf1ae1012e7dc802f06fe034c7ec90e50f8a1d5c749899700963bda038cbf91d25005e7dc80d3077601c477b801719be32d45eb8e92802f01c41dd8fb901a635c403f841d002e3ccc9ae8e9280ff00046b8802101ba036c03f807107763ee47ec83f51d2639dc0ca8003023e2b242288fdb14be3f1203fce9300e23bdc1dd8fb901a601fc66f8cb517ad01fe7dc855b00e20eec0698001004235c41f78e7717e6107479940718776034c0388fbf00fe022c04a8cdf01f635c41f78e930ffe0e24799409580e23efc03f808b1f720dfca068fd9083a3ccc2d0809507423a4a045c3f727c101fe03880c1281a3f62038c07f000201c466f407f87763ee46b8807f1fb210741f48f331fa6022c66f80491d25022e0048f7f0e3a3a4c08f83a9139901fe1dd8fb90b6a01fc1fa8cdf0e3a036c06e8021023e3a4c7bf8ac907523f6c40c8a5f08a23f12038cfb9005e0dfc0608fd900e2439203fcfb90aa60f4c1eb80718f8a1d5c025d3ff1e6643846b840298012202c8378e9319be00a47bf803f01420f9c7df809104c2036420e8f33035e16844538295052e063c180811f0c263f6a001ce931fb215546b883db00063ccc19f821519be202c7dc40039fb235c41ed8e931fca1e0c3e1855527fe3bdc12e80031f720f5c2358cdf06f2008403f400385c20f6c7f287830eaa155401980ff180e202c66f80d90fba415402584b100e2000c0a9808b04da0de41c381bf176e05dc6168fdb1eb6048c594425d9ae23a4c7ec8fe50f061d5412e880b0082337c3ee84b102e20de43f482c284bb35c41ed8e931fca1e0c3e185551f720f5c2358cdf12f226e2102c03f083a09847dc8d7107aa081442d825d25ae09ee1bc807e84bb00f401f841d04c216a47bf801d04f209f414b8f5b1fb60e8c834855d096e44a43878e96840b00fc20e82611f720f5466f8cb506b24b5c77b8279051907ce66f87c71fb22f649ff822f1e66396c6b841d1807e1db20ddc03f091d064e7f49436827300fc60d4131807e4fe208bc03f0d9103863968c1281a342dc07087810a5604e2027c03d009d028e08b87a7005501b655780d0807f00fc03681f3073901b6004803f27c201b41298c970ecd015e02b8086807f00fc14c92e50c1200fc0048131004e0f9c0dd406d853200fe102803f032607cc004806d2442028c1bb80550675028e004833b032607cc01f81d100da4bb4004827f0aba144412e80a30526299c13d82b684ff064c0f9860900da00242ed85a7037750240d6833880db064c0f982530c0e00fc1bc801d0012172c3948def0bea09fc1b0913d216a0e340dd835700da0744158903514de0cf430186890e36475a13fc6070bea1ca401f819303e6002419d805503a20ddc29d857108561ebc051827e807f064c00e8365007e181c881403f8326002493f81f325da362c102851104ba0a0415b92e5060e00fa140c00904f60cea13fc3bf15310816004948c83e74b942e385cd003a0a0410286090c0e173c2a081f7001204c41c981f3037621c41b280fd1dae00fa0f9c1f7001204c41c985c70b9a094c00e8281040a182430385cf0a8247ac0f9836516ce15143129087124a09fc83b894f023907ce0fb800902620e4c2e385cd003a0a0410286090c0e173c2a0837907760a1c13f839f03e50a1e129800903ee04c41c99086850307dc304860704a60024140813107260a1c0dd8343210e0aca143c2530b8e07dc1408009026200741c9846d0b9e362c84382b683e707cc76b89f325ae180a140c6090c0e171c2e6801d001215d4302904b0a8a0b4c30d82b084f7094ca46912c83ef202c0fb426184c2096c78e831f07ce4572130c25b05720024218425b842e17641f5920d02b200242ef847f06be0eb419d41f7801219520c9c253001229fa0c7c009040e07dc13c818f25c2064c0434207858209ec023829b050a39aa0fbc01d04f200243038609031e0d0c0fb8def25f507de304860703ed08160048def0bca2a020fbc2790a85063e0049034829315640a4415f875e2d220a2c145050e0a8c3ac4145889a047a093c127028a057c107818e82bf057c6778c6b08be339a093c1270e7a096c83b818f1ba21d9402989d30aea431c82587cf03ee0bec53785850b02)) (q (ReplayFast.packedGroup 6 0x313c0038081189e005c01d804c81031f1c3858a970469013600180071f5500ee1298003000a005c01d8ce100971804007403b883a00a200bc005003a335c65a801719c2002401f804b0b5241bc66292d7052e09f41d48ce3197641a42ae83a30c3e013442282510f2d005e66b8003010232643008017189d00160018cad000a335c65a803b01123384300859b07a617fa044c00920de2fe4025c3d5189d00166568003000a3384004802903ee41bc0698c4f269a0eec12b4005995a000c30080ab000a000c0258c4e800b000c2a7859b0b7a204c404881b0f0a1f1c64c8b37033a1a0c2b5834b023e0014044858906f218c43f48ce281570f6c62740a787a611ca051c23d03820bdc19a8337049215bc051400786f2202c003823909061f1c025cbd927fe08bc4da8cac800f07dc1bc80330a9e202c670820f01b2036c61982190f061e040038755103a02ac053838f07760f641e1817100963f547e0813f01ca047c7e38087231209e47ee8687088a079a06dc54f0ad22c6c62740c78bf6031c008808702a1035601f90f48143045c063947104a6028419d80d50ca21e8434c89db010e19e40b9819f227e31c408f81e3107a0c84177893881ab045c00e803f092e031ca3880ac8143031c88e81ab049e51c400e803f18364dbc09d85e91b3e2d8440380a0816f2f2405b40c7822e007401f80c70d460af2063c729007e43a412980c71112102c49f40c78e5200fc87480c70e5200fc8748253225e00fc08b936f26ae1ca487481bb049e0b8431682530bf6035445f8189117a041424f88c909be0e7428282710e46146c0d2814b0fee08243c940d5807e4dbc9ab84df0e5243a40dd81c5073a30d4282913f23063f82063c253129502b65e482f88143249417c408d807e4dba032c009192e00fc048827904aa02842d4866f048202b4833808d080a0a2c921885706f20ae40eb80c702ae0fa46be82b7057e30fc8908999181e4b3c57b8adb089e1d140328f02815b0024048803f1e110286004803f04aa4c2c7844091800201fc02480910182325c3814091809201fc0008c251b721f2c0008c97012102563008cd08123000419d808b84a6003c0fa8411082a279c4f2838f07e9012603f8001184a36e43e5808b169e00240008049191e11ba024c19f04a6003c17080010c02012404a81bf039e11bc06f8c4b0166227c0ba8090812b000456a891681230cc4108408b85ee094c007800115aa015203fc0011b7215d40aa4077a47a142c651407191f20ada02ac40914f10006000802100aa09dc01e808b00ee01c415b84c314c501c606e911d00fe01c400093df0e5e1aba03fc08b00ee2a6402a8277007a202c06e80db0002094c0d184ad08fa0aec4148449019a01fc88f4077812201c400093df1016037406d83ef07ea4f2c03b809509da19e425684cb0c3616bc23e850b03721b3204ac07100024f7c39786a880ef024440583f507de01c406e80db04a61ab452f807700024ac402a8277007a202c4f2815b167e07fc0a0893a812301c400093df10162fec12982990d5a411ca109209096e48340af408b80e200049ef880b04a60eec04582992411022e1dd800104a63b544178b7500ff08341e84071849a2f6403f8c0b04be0004038407f800201744b384b300fe00041268bd9167e279203fc25300ef1054007407181aa00044b2406781f2021a031c01d12da293c9c2404b9ada3f3c2418cda805b2bfc2724017802e0f8401a8341196a17fc2cd93ff1959005e1f08003070a18fc89a87c50f0a15a49ff8e6080073a4c001880b1f7235c41ea802d1fb2018c235939b002e3dfc73b871d0751005e0168fd90006202c7dc8e931ae2018c23580170e7a012c84383cc809735c4024800310163ee4749806307aa4e6c13c80170096141c3068fdb2256246a031c00306f2018c1e68f7e80c7012400b800304f606640168fd910163ee46b88e9307521b74033402d80e235c4024802d033200fc001880b1f720f540258fdb0dde15749488fbf012205c4749855b01cd00b6004800310163ee46b883d51d26005c13d802c8093000c00b807700c609ec024406380ee00247bf803f0006202c7dc8d7107aa018c0cf8e93023e012c1d485971fb60c5c4dc939a80ef000c4058fb91ae20f540cf8e931fb201dc08f859700fe1b749cd806780ce3efa03fc00310163ee46b883d500ee018c0cf811f020e2a6203bc00310163ee46b883d51d26005c13d939b04f2461a033c00310163ee46b883d51d26005c1bc89b904f60f3408f804b1efe0a547ed881908a23f1423a91f480c7000c4058fb91ae20f54749806300ce00247bf83a9273601c6001880b00fd019e001801709ae3f64001880b1f7235c41ea806300963f6c749803b0ab6005c1a3939b0f761efc1d4850720c2429c7bf80771e661c548b9833501ed018e001880b1f7235c41ea8e93002e09ec02483f5273609e413340498012000c4058fb91ae20f54749802d86b62fe2001c0170116000c7ec8261196a3ee4004906f1efe337c7498d7100920f5479992d7040a0ea2001c0630f8e01c466f8e930aaa16d40168d7100ce03640018fe5081a3efa031c0710b6a022c00b80a106f20e1c03183bb012a21540078d710832000a050ccdf012a3a4c2588d70812b16d40f940719d26337c7dc80711e6601246b84071996a) (q (ReplayFast.packedGroup 6 0x1940cc803f1afa044408991310b82032a032c01f007e001c25481cf031101362ae80070012055c02d402d83b2007c02e802d03ce00fc9068015000e0024032866300d60db4916804c80d700fc1104065807e068a02ec03f15ea157c9e9402d801200b438487e6805b005412581b301b6519200fc01503b2007c3718158803f00240ec872b0ba20df4003810106d6066a00dc4a7023d0056003812906be07c2003c03f003e00540f881291afa006c0e581ad025200fc00483390e0e1cbc00382628037005400f855d03ed005600f803f1afa007c00a802d039e006a016c009005a007c00a81cf095e262c9d4858f25f20e4c397923b00c9005600a802d00121ab402dc03f04c5005600f803f005a483400a81d90012157432b80df2752142c13783ec805b005421b800903ce00b419d801f039d00b6256801f007e068c0b7896703ce007c004805d17ea09e400a81d9077600fc0a581cd0fce198c15882b70e1203bc0168147031a019402d80c901cd00b600487e70e1207640f38663039a09e400f8015077600fc4a0802d02660634032805b01920882016c02d02762cbc0358b3519cd052e285923d029505be00f8015007e4ea40ce850b028d052e2208132803f076415c801f095e07ca00fc1d90ba2172400481c10e2100560ec803f001202ac00a919302dd005601f80ab03b2007c01f80ab002a07648c9814b007e4834984829922de01920acc64d0315052e01f8d7d02b2157c8b28d388267132475d401fa32604a200ac13303b213fc01f8d7d003e005489091390012052c0e7833a8297002415981f68267045c00fc1d909fe00fc90683eb003e02ac8c99308803f076427f803f1afa10ec1f48009095e073c4c584dd03521cbc19c401b80120ada00ac1d907d2212427f803f241a002400a801f003604cc0a5855d0e1a07dc5808be083ef02dc0f88129007e17641c781f706be35f40559193080210dc1f484f7033907de02b80b683e300fc0bd4129807e08840cd803f1afa4bec0f8920d016e07dc09493a1248a08dc95d82ce83ef066c01f8d7d25f6098a0f8c03f0d49066e01f81d9057208820bac03f0012066a09ec55d016e00fc0ba8b6a816f07cc0eb80090d5a00fc007813d06be02da0ebc00903e2075c2f241f3801207c619d81e780120a640b341e3a52e02aa0eec72f174d076601f8969007e17640ebc03f03b1073e01f8258839700fc2ea925117b9070632486e3031506fe08f87c7088d06f616f8433003204ca0ddc03f0b3906e68108ebf1c722bac78a41b5836a06e474182911d2106e614d82951ef906d670e8dbf0752011a052c22903ba02920d7c2831bd5007607c91d8800f0074003400180020a92014c00100510696000912e828700040a141a38002096a0d0c00106a901b6000806c833b0004607419b800208ca0cac0010461063e00e851e830f00040c3418b803a203a0c4c00108a905ee000821682ef007436f4175803a062a0b9c01d0341059e0008a7e82bf00041da415b80022a920aac00109a9054e00e8b9682a300045d1414b803a45fa09fc001210d04f600090088277000447f4133803a059a096c00111b104ae00e83aa8253000441a41238002281208dc001118d045e000912a820b000411a40f78002222a073c0010bbd038e000942281bf00749fe40dd803a4e5a06dc01d2781034e00092e68187000409440c1800248a205ec01d01c502ee00e819a8167007409940ab8002095204bc0011155024600088ca8117000446a4089800222fa042c0011111020600088d280ff0004460406f8002230a031c0011191015600088c48093000446640219216000601080490102000402a8db90122018c095865b16b216c408d8953095e1462031c055009200043f781cb0cee02040048063017a0fbc262807e80c70154031808100de12a417d8081009202440009385018636e40e5800905c22e24237887d18422d6426f80ff02ee235c3b9406f80aa0d3c0408049012200046dc8c2510fa2d641f29273287e2f6c23787171749018e0008049270a030c3f7808104a603e435186a100fe0d340318a3280ab01240e5800121aa2b1a024c055009201bc04880810ac2000412981cf049a0cdc86a8a3280ab0124037807f0102024404940498102012402a407f800201fa02ac05500de020a02ac0011b72015404081cf049a0bec5c44055800202040378253010a02d40e7824d05f6435406f8c4b0166003c0cf891700aa10240ba817b024606d452a4085800202040048003010a18045f8846e80ff0e5c010406f80fe022404880010102094c0e7824d066e435403780bb03e20bec007916d274204f431c82d480df000404880890116073c86a848704a6003c20889171772021c03780012056020400480d30d76323c6258b090c020c0c6f8408b8002025c10f40898102002499480011b72020405d8cf4810b094c4c181bc8043008404040638002018c089896c8103094c007841501120204000808506760304045408981022792042c0010396037c56f808180020cec04081cb010a022406f8c0b036e389a044c08901862f62044c0890101021604081cb00021f3404240898396000406f40819bda0202042c001192d020604880ac809b07f433e8b00807700040424017820e1b1a003c55d243620941a24005990200ec00280170006) (ReplayFast.packedGroup 6 0x6ec0fc8011004a056c0a181a50c6a202c07f4011849e1cc402e85e903f200dc0508139003206ec01f85fb292e00441fd80ef191e03fc36b8142806f00d40828019069a1cc402e830b0bce17a412781cd01420d3c01f817103760de42fd83810c3a061496080df0cb6024c03683151cea1a0417d8177077a0f940fc8717220e03a40dc803726d2027206fc10503760064398805d049e00942f482f7275207e461a880b071e2e92026c8410639006601a803f020a0fd428083ef03760134396813101be006407d8b80809b00d40828115072e523401f83ef095e289c026833505e5013601a803f07ea1404398804c822b523401a803f07ea140407d8337009900de01a83bb007e17ec01b90051e7a2ebc75341018202323a082c1bb0209042633586a310a1040636b80ff9c2e287c20940c9a0de20cc3e3403d807a024204ac03f0bf6312c64786bb0192025445c8c5e81fb0bec59040f98cd6001207bc40f006103ce5f680f281cb0ecc17b839a81bb166c2ff8baf26f9033601f802528e6050a065d04b0f8d0316002820f000502f61a1941c812b0f6c20190e080fb30d4a33871680a30aac16b8bc0809705fc250800b021100ce1cc85e080630054014803b006200cc01ac1bb073900ce0038f8f00963e32018c00707763e3c01880791ab60fbc019870b1e4900ce73e80331f1a180439c83b700fa2ebc408906125020c847ba40319f1a3e3c73e83790472356a014c80b002b001400a8ccf012a00d4663802919a600c40238041189a33442a486010fae206c3c2805119aa21ac65c83c518fd014601a8cc70052334c00a8ccf012a18043eb881b0f0a0c1463f4031800a005407f8c4d0332227a00ac035198e00a46698c4d19a215243008015008e00c4002817f013a031200ac005006a331c00a8561008244cc6648051197231340148cd318fe0a0c36e4015817a00d46638041019609e44a98014819731fc6268035198e00a466986dd018b33241f2842e817b31340238cd5012a00d4663802919a631fc1b786dd19920f940728ccb08a62a6204ac035198e00a43e44035806a001c6694035868200d41a08c4d18fe325c60c846a806b02542da8a5d189a331c63f803527fe32aa01ac0350aa601f44ba8baf02e209e40838272816f047c08a8004811b083c782408985c2049a01ec085011a020424f810302e2025c04482f702be01fc050800f0b0200f2044c097010a0234040810305c205c404380890436022c050800f0b0218a2046c08502e20bf40438089047601ee033808a80eb01ec044406780ce032c17e8067802e019c003898f100a0e3c0508067033a005c00389c713160cd430a80dd1ec2263c40286bf0df21c9c2c88075011a0bac059808702461cf48259376811b005c003808d07de10b2046c075002e0284059812c80eb019c00380170c2a27e4050819d138e03747b0898f100a015c0a24067802e05d430a89f9032a019c3d28efc80cf005c0ba86c8802f023405b833b017a0404328808d016e075c7558bd52512019c07e80f90e4e1a6c9ab86f71632037400b8075018a0464501899109ce38d200bd1070266005c09a40c59ec201d40628cf301ee01a449a40bd8202194405b81d71d562f5494480670252193c0b980bd220e12441b58220817b04a43288efc816f193c34c813b017a21fc03380f90ca203f409486a30d4a49140d0804705de315a046c13b011a02dc34c813b068a13b493886a3020203f432880f9025603747b08087019a112488f820d07ea4f1a095c0b702761a641a29271020204ac1fa876e825702dc09d84ed0d82193c34c80bd068a49c4080872705a22f341fa90be816f194405b810126ae202c07c86510256021c58a872705f61b0c260803b0ca202dc08080fd06f203747b08acb08b203d42f988b70aca46bc9cd90388257193c32481010ca2229405b91c6820319243278101025603f432880f9010e047c48e8087023e106c07b412b825604ee324864f04a20c2c0554135891a12744af412b8dca03f432880f90e4e011458a84ed0ce2021c095811d008e01d4083813282571b9439380450ce21c5c09584ff0ca203e404386e5014213b40968291051e36f2099c48d093a2462095c65101f2021c39386e5008a19c4276812b05220a3c38b8dbc8257499c32880f901fa021c535913f0e2e4cd453440678ca2019a094c6490c9e0406185808c81fb02840ce40ef86a21f1a06fc03f120d036e00394248197001c4e5401d803a4e02064c5b507f102ce0038c2080d7001c8734065800e41d202ec03f0c15016e003872b2109007e00f84da809b00fc94a403d85da16fa016c1830b1900964f48096802b401c012400d8b5a03f2003c007003e00340f881cf007e12a4131400d83e6007c01f8007005a04d40db801500120134059800d15ea17540f1833a801b00242ae800d007a0ada026c01f007e00b400a8009009a1574a2c8262809b06dc0d8803f15ea2eac2ea402d805a00240c38007003e00fc00a8009009a50fc97982b6809b001c24081f3003e00fc004804d0d5a098a026c03f1afa15740ee8656805b007c01f8009005a05843f1855d009a098c0c48166809b4ea400a402d807e02ac00f803f1afa005401693a9257e013402d81e6809b00fc0048189067500b60038015005a076400f805d007e483402692510256)))) (q (q (ReplayFast.packedGroup 6 0x3cba025c0450192020c003800b04f2011400d804b0aae4a7c3c087b31ffe446427a8070809702249b0936d1e02373403886870dae3fd41a9401b808a002c13c800701f6006c9b6807922322f9403882fd0552462c3c087b3065a0ca436783010eea2f949b693410e7630c200dc083000e3a8c0228225001609e4030929f0f061e043ae87550f66006c0018e1f1ffa3fc46bf817f065a1b6c7fb805300fa029c0a080b900963fac92483c080a70aa40518f6326823ce200dc04500160184106807d05fa0cd43e7800f0b02014c0878e5320da006a022c00b04f200ec041800706f2045c03080b701861d9402991d7008a083403e833705fa274c3e7810f181214d48178b1910f5030e9cd91d7008a080c0a6845d150502de00582790076020c1bc808923ad01169cd91d703a611745ff400b8022002c022880b018606044c0404580760e44061800b00220184022807d041a1cca022c00b0022045c275810d003f007c14d864a803f06bc08f400b8022077c0f0811701f60184005828f05360a0c03e8337066a030c0c080b7003e149c01c891b005601dc84580450b560ee2022c341000e0f1c1f7811a80570c44187804500560ffc12080d3034d007e00f8ea8816f0cdc01d800706f2045c07d876500a6274c08680451a2637cc3e983db0f7e02bc6ec823d0f4e46e495291a519ea03f2005c0c300160d0400381e88017047c00880b702e20a84144814f0c1a058c1a080110076020c0038117000603346ba88410112002c74a40cd80060d04008800712364e546a891071eba521c00540b7a27e018405b40c990164db2038ce991ff9016601089e480a3003c20d8096809f4ea400840379b82374c1008c72803f080c6e34001807a035406480cf019a013c06b850b00ce12bc395911d06be06ac01b801f0002097c02c401f80ae302c0288071003d035e01291930069035606681f4819f015c17e84af01920d7c01a40cd80ae044c08880c9004a12f401a40c980ae033c01080c9009e12b461f816d0556425406681f4819f03240278057091612b425a806702da30fc31682ab0a164254a0b8995019b412c64b40c9896a0bf402b40c182021f1a02cc069002900861bc802100b200ec060837901c5031e0c08d2a8183259450740bf91323e7205ed0df1e710226044809c816b033c2fb80d702a502ce19b81788047004c01140ad848202f202cc68100b1008620a8417004102ae14a811e8153090c86240a7855e081c00840a1815203cc008409d89860adc008409b8e32004204cc0b30a0a4cfca38409580760012041c393007501f600a8031007501de9858024807306dc05f403180fa0de403b803902d2001c6b280610062456c3e28785008e3eb41ef8f8080fb01f4030803100720de403b915b0f8a1e140b480470706000a03ec601001d00e66948061006201dc0b480470726001c74383410a2e0474742807d001700e41bc855306921ef440487c50ebe0484005810b0c02029c29184a50b0d01f6023817f1cf501de030839302d203da035d08d0fa5016e11780248027001c0e6872b00b601ac059898f243a0ec41b990bf06c6004c04c8fed155e0d7c923842280d751c403b806b0d7a01f403380db142e0ab48e4407d800e471c9ab872b039a0dcc0cb405980b2003a03bc6eb0dca00f403a8513031e0e9c01a4075809a00f41f28075002e0e5c988803480eb00f428283e50dd6005c1c98025186a02b409f8335006a00442fb83fd084a441a036c41b001d0046008807480bb00440ce400f8022003a026c01102f500fe00883c8807b00440a840378022491201ac01101cd00ce00880c0804300440104025802202aa00cc28302f900460508033101600d40828011003200cc01f80fb033e1cc402e85e70376088c614806106f20eec5a680250286056c88c873d01ea4e6c13c8327020e02da019c033006a0414398805d0bce17a412780d5002200fc0f285b32582026c1f883ef06360d348f288490a1500ce01a8105003200fc019801106f20eec2fd803d009a101401b827905fa0bdc8d58c8f01ba1aea01bc03d003200cc0088087006d00f601a8105003200cc398805d0bd200440dd803d010e024c0df8397016a033403b834f069a2e941f2940f037a1c5a01ec019006a004401f819f007a00cc1dd85fb04f20bf417b82ad235640ac6258c8f0d76032c06c8baf113e317a026c019049e00d40828335037600441a7815500661cc406a804d05fa0bdc15a91ab0192312c44f8094809b00641278035020a0cd40dd8011069e05540198037810644fc04a80c680670064398824f01aa00441348f1110ea0bdc32d8082803300d4082873100ba179c2f4824f01aa00cc4cf834d227600dc0ed8f11070209942668018806f00cc0dd8c97004900ce082873100ba04e4614803301c20e540dd8025186a3b5a019c035020a00fc398805d0066179c0dd80fb169a0e4c398805d0bd206ec98481d120f6097a019c03700620d0401a81050e62017400a8c290bce00440dd8379077600fc07d8117169a48cc02381930f8a1e140238035020a00440dd83790776056c0cf80331f36269408387f2806f0184082824f0caa267a00cc0830023523401a810500320d3c0dd81cd049e00dc00882f7187a01b473a850100fa0e3c17b91990099004601b873100ba17a412780a10032) (q (ReplayFast.packedGroup 6 0x45c1c988410e6a075400b8e710bae04da005c003066e0cd40008279000a09ac1c983790022004c07d8117002e002c006805d242a03d49ca94170455003613c826b0726441c17f800d0bae247c1ce4017822e03ec19b833504f21cd40ea852705fe0b240158275073609040e34013800609e40cf87770026019c89f8dbd023e0c9c3a840138006089413c8013020e370c6878db71b5e086c00c4013a3be003a008c80b0009002e08b8039260a0b2c015891a800b000413c801100ae001400580170126008c1ce8363003d002e13c80570332002c39a8093004601d4075802480230e5c002800104f20cd418a83370022007402285610176011c7f9822b003614ec1a181fb002648ac020812f01da01dc5ce401384f2011c009805080371974033865e802309e419a83150022005c95d8041113a235c0284011866a09e40058735008214541f140058022000413c8057000a0de4815801b004e1a8c04991d9095e000c3678335000209e417f8051209a0b246478c4b26fa329c2cc859b181a1aec03a90e700e641241894027800209e40088057000a005a00dc38f0021005e00b805080330f84990401180221b440004011800a000413c801100ce014400980170dc20e5a008c005000209e402882ff174a005c0088396802f000c3e380c7039203fc104829f1b59004e00187c70a0e31f4142801a802301142eb4005800209e4002805700161cd4351800104f2001402b800b0a0e014400c800e801709a412182450165001600282fb209500160008279010e000413c82ff058e30d488340018022004c04182fd0016004c0418005002e000400882fd095e0d9c00fcfed00860d3c01340178026020c002817100220bf40108051002e323c3e39473065a1ed43e1800318961f4c1c7937c802f134400840058022004c04182fd00160044009808305ee0144065801700020bf400240178026020c0088017055a014417e801e8037317c1048dac802f000c009801101060bf4010805105ee006c8258c8f28e6328c07f937d08c2005c2698c8c803f000c0cf800516b5006e1c78012802f00bc1ee882d0daa14aca4f401380a2005c0b4801b002e00444058117079a0bf40108003029e058c0088ea305fa004c1dd8c35087a3a747478dbd1a6603d40b540138006053c0b18199002220a4009843d16fa03d454c401b80220bf4001800f033e1ddc00cc5810065005e00882fd09a22d4a005c003007e038c64640058006003c0cf87770b02251c040806918be05fc6244003800e00f4001800b004a08bc002833b014e015c13c8051192e08f400f4005804a08bc1dd8051002e001417e802104f2002c5818ea303d64e6c3bd806120c2028c00d400580a200440f08017004a0eec001800b00960a0c002887500520de400c904b045900a600880030016038c24c8108800b0044025828303c200941dd800b0042001402b8019072e00fa00cc00b1606000c7b18cc11aaa3dbc1a382010f7e3b7c057823d1e41005e0288335004a005c17e82f7004200641a78029016a00d2014c33700a2009400b82fd05ee012c00182b5209609e4012822f0016323c625803721be227c35d809901590066007803f00aa2a4c071893b14ea1c840e289650161005e0258337066a004400c8017069e0d3401480670cbe0d0c123824507c600b2014c0110096005c19b91c90cb6186c1a18065048a021c016401f8016027c029803b00290016001801f1d52392c00240198032000c107804b1d521fa400b40198006002c07c87e9000b000c005800505360a0c632401780060a7400c40038006187c0148016800700a4001808f005200440c0804b00a100b6025829b006d005e001940f002e4722014c2790006002c012802900120a9c1548335066e40ac0a48051009607ac3c087b300be028c122824301420c048bd832906562034016405f8292002c815805e8053001c0288025045e09e40058c97013e089c014405f83d6012c01b80c118961e040bf8c1c805b1ae401686d700bd00a6029803b0051014e005820d041632dc86f8d088077002c04f820f1f5a437c7954003804a002c001803b00220cd419b80510096014c0359069160a0914630406b80220a6c0c080a9006d014e01d801100a2012c14d829d00060cd40048025045e002c16382fb00e2323c030803701fe008435d86130b36312c180806b0439012e00580c4806f002c01b403b8006002475182e1004a08bc005827905520a9c0f7877b20c20cd419b82f705fa0144010803b0146090c122801b23ae2b4423b81268037002c029820f0035000e005833b0096015c001404b80a2012c13c807927360eec01e407986f20132038c23f0d6101860308201011901860058c9a806f00dc107875a808f25dc033932a8077002c2ab81ef0f021ecc40e80a50f8e323c06080ff06560c049498ad123ae0344290937916a1000e005801100760054023829b1eea000c1c2906f013a200c495842908a2118c1dd813d1ef206d421c8f7680a731446768989195d012e00580be808b057400b889080770a3c055400b8016014200dcffd017a35fa005c03b072205940058279000e045c112804500360adc15a8557066e0bdc19a804b0eca028c012929f17da039411787810efe3ac4180800f0f66067c078805306561b5c2db8ab9015e3cea029cd6921be) (ReplayFast.packedGroup 3 0xc2002c00500120002002c01300a2059c002806d002d00160b3872f0b720012009c00f0026019c0108083002a01b4204931100c5004e009802100da025c02a8017801e02042c08725010a0bd4204806306be14a4024401580a2038c549893b05ea0052009c06d0116122c027819f0faa1fe43b484f9012e070c042804d09520174024810322c64cec03782e9013601fa002c007001e1c5c002401184f2015a006c279227d000e0018e848017000c109400180020132002c00311b500060008279000a0e4c135800b066a045c405800d000609e430681911236058c883939508860172006c001000a09e4135800b066e))) (q (ReplayFast.packedGroup 2 0xc010808100aa0bc42c0863707261a4c41c878b001607b464b400380da025c02d80050e5e000c2dc8a59010a017409282ef24b9000e0048007000a008402c803f1526000417880028013001c0028001187e067c193801300120044006811e802700140038001187e067c19380e3012900265ea833b1caa) (q (ReplayFast.packedGroup 1 0xcec04b800502ce00c45ea82e300fd000e0368097001e0014001808b28e2067c004808105e216043148090801301b403d8003891601b404b800f000a) (ReplayFast.packedGroup 0 0x7000201b4002809700060cec00480210102015417880308013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34880 : (runProg 6 (evenMask 217) (s34880,get4 s34880 0) p34880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h96 h99 h104 h106 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34880 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7768,(R u1 Z4 1)⟩,⟨Z973,(R Z5229 u84 84),Z973,Z973⟩,⟨(R Z2027 u104 104),(R Z6512 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 Z2871 40),Z7114,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z190 u84 84),Z4619,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1292,(R (R Z5351 u22 22) u86 86),Z1292,Z1292⟩,⟨(R u99 Z2229 99),(R (R Z6753 u82 82) u94 94),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3071,(R Z7233 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z471,(R Z4886 u106 106),Z471,Z471⟩,⟨Z1447,Z5786,Z1447,Z1447⟩,⟨Z2383,Z6876,Z2383,Z2383⟩,⟨(R u63 Z3237 63),Z7357,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,(R (R Z5037 u76 76) u106 106),Z689,Z689⟩,⟨Z1832,Z6120,Z1832,Z1832⟩,⟨Z2665,(R Z6999 u70 70),Z2665,Z2665⟩,⟨Z3493,(R Z7641 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7846 u116 116),(R u65 Z29 65)⟩,⟨(R Z1048 u22 22),(R Z5255 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,Z6616,Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z7135,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4754,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1308,(R (R Z5388 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u48 Z2259 48),Z6774,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3110,(R (R Z7254 u82 82) u116 116),Z3110,Z3110⟩⟩,⟨⟨Z512,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z512,Z512⟩,⟨Z1506,Z5836,Z1506,Z1506⟩,⟨(R u49 Z2511 49),(R (R Z6898 u70 70) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z7420 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5074 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,(R Z6188 u82 82),Z1894,Z1894⟩,⟨(R u49 Z2719 49),(R (R Z7031 u70 70) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,(R Z7679 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1159 88),(R (R Z5295 u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2137,(R Z6704 u116 116),Z2137,Z2137⟩,⟨Z2988,Z7169,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4786 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1363,(R (R Z5416 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2313,(R Z6815 u116 116),Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R Z7286 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z581,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z581,Z581⟩,⟨Z1712,(R Z5942 u116 116),Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R Z6922 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7476 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R Z5120 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1927 40),Z6272,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2778 u22 22),(R (R Z7050 u82 82) u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3637,(R Z7710 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,(R Z4246 u84 84),Z141,Z141⟩,⟨Z1262,(R (R Z5330 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2153,Z6732,Z2153,Z2153⟩,⟨(R Z3017 u106 106),(R (R Z7191 u82 82) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z406,Z4859,Z406,Z406⟩,⟨Z1394,(R Z5625 u106 106),Z1394,Z1394⟩,⟨(R u48 Z2349 48),(R Z6837 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3201,Z7331,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z5012 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u99 Z1797 99),(R (R Z6036 u70 70) u82 82),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2575 113),(R Z6978 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,Z7592,Z3432,Z3432⟩⟩,⟨⟨Z879,(R (R (R Z5195 u22 22) u84 84) u86 86),Z879,Z879⟩,⟨Z1943,Z6412,Z1943,Z1943⟩,⟨(R u63 Z2815 63),(R Z7079 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,Z7744,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R Z7816 u116 116),(R u1 Z9 1)⟩,⟨Z980,(R Z5235 u84 84),Z980,Z980⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z6524 u94 94) u116 116),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u88 Z2900 88),(R Z7118 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z194,(R (R (R Z4735 u22 22) u76 76) u86 86),Z194,Z194⟩,⟨Z1296,(R (R Z5373 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2238,(R Z6759 u82 82),Z2238,Z2238⟩,⟨Z3086,(R Z7237 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z480,Z4897,Z480,Z480⟩,⟨Z1469,Z5793,Z1469,Z1469⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6881 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),Z7361,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,(R Z5045 u76 76),Z694,Z694⟩,⟨(R u40 Z1836 40),Z6132,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2669,(R Z7012 u70 70),Z2669,Z2669⟩,⟨Z3512,Z7647,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R (R Z5270 u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2102,Z6656,Z2102,Z2102⟩,⟨(R u113 Z2958 113),Z7151,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z269,Z4765,Z269,Z269⟩,⟨Z1318,(R (R Z5395 u22 22) u86 86),Z1318,Z1318⟩,⟨Z2276,Z6778,Z2276,Z2276⟩,⟨(R Z3119 u116 116),(R Z7268 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4928 u76 76) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5842 u106 106),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u49 Z2517 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3292 127),Z7429,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5080 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1901,(R Z6212 u82 82),Z1901,Z1901⟩,⟨(R u113 Z2733 113),(R (R Z7035 u70 70) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z7683,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R Z5311 u84 84),Z1167,Z1167⟩,⟨Z2141,(R (R Z6714 u70 70) u82 82),Z2141,Z2141⟩,⟨Z2992,(R Z7173 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4791 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z5518,Z1370,Z1370⟩,⟨Z2328,Z6821,Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z588,(R (R (R Z4951 u22 22) u76 76) u86 86),Z588,Z588⟩,⟨Z1736,Z5968,Z1736,Z1736⟩,⟨(R u49 Z2542 49),(R Z6938 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R Z7567 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5164,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1931,Z6288,Z1931,Z1931⟩,⟨Z2787,Z7056,Z2787,Z2787⟩,⟨Z3665,(R Z7722 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4266 u22 22) u86 86),Z158,Z158⟩,⟨Z1268,(R (R Z5334 u22 22) u86 86),Z1268,Z1268⟩,⟨Z2159,(R Z6737 u94 94),Z2159,Z2159⟩,⟨(R u63 Z3036 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4865,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1402,Z5652,Z1402,Z1402⟩,⟨Z2354,Z6844,Z2354,Z2354⟩,⟨Z3214,Z7339,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z658 79),(R Z5018 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u99 Z1801 99),(R (R Z6060 u70 70) u94 94),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u49 Z2596 49),(R (R Z6982 u70 70) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,Z7622,Z3452,Z3452⟩⟩,⟨⟨Z888,(R (R (R Z5200 u22 22) u84 84) u86 86),Z888,Z888⟩,⟨Z1958,(R Z6440 u116 116),Z1958,Z1958⟩,⟨(R u127 Z2837 127),(R Z7096 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3724,Z7755,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,Z7838,(R u65 Z19 65)⟩,⟨Z990,(R (R Z5240 u84 84) u106 106),Z990,Z990⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6548,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u49 Z2921 49),(R (R Z7125 u94 94) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4744 u76 76) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1300,(R (R Z5379 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u48 Z2247 48),(R Z6763 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3094,(R (R Z7244 u82 82) u94 94),Z3094,Z3094⟩⟩,⟨⟨Z491,(R (R (R Z4905 u22 22) u76 76) u86 86),Z491,Z491⟩,⟨Z1491,(R Z5801 u106 106),Z1491,Z1491⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6885 u70 70),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7387,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5059 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u99 Z1848 99),Z6156,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2673,(R Z7022 u70 70),Z2673,Z2673⟩,⟨Z3524,Z7651,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1141,(R (R Z5278 u84 84) u106 106),Z1141,Z1141⟩,⟨Z2109,Z6672,Z2109,Z2109⟩,⟨Z2969,Z7161,Z2969,Z2969⟩⟩,⟨⟨(R Z273 u22 22),(R Z4775 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5400 u22 22) u86 86) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6785,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3123 u116 116),(R Z7278 u82 82),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4935 u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6911 u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7436 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5085 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u97 97),(R Z6225 u82 82),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2744 113),(R Z7040 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,Z7687,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1218 88),(R (R Z5317 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,(R Z6721 u70 70),Z2145,Z2145⟩,⟨Z3004,(R Z7178 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z349,(R (R Z4796 u22 22) u86 86),Z349,Z349⟩,⟨Z1381,Z5554,Z1381,Z1381⟩,⟨Z2340,(R Z6826 u116 116),Z2340,Z2340⟩,⟨Z3183,Z7297,Z3183,Z3183⟩⟩,⟨⟨Z618,(R Z4973 u76 76),Z618,Z618⟩,⟨Z1754,Z6000,Z1754,Z1754⟩,⟨(R u49 Z2546 49),(R (R Z6960 u70 70) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1935 40),(R Z6308 u94 94),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2796,Z7063,Z2796,Z2796⟩,⟨Z3691,(R Z7726 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4286 u22 22) u86 86) u106 106),Z162,Z162⟩,⟨Z1283,(R (R Z5339 u22 22) u86 86),Z1283,Z1283⟩,⟨(R Z2212 u47 47),Z6744,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3050 127),(R Z7222 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,Z5765,Z1409,Z1409⟩,⟨(R u48 Z2360 48),Z6862,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3224,(R Z7343 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z671,(R Z5023 u76 76),Z671,Z671⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6084 u70 70),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u113 (R u99 Z2634 99) 113),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3460,(R Z7631 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z940,(R (R (R Z5205 u22 22) u84 84) u86 86),Z940,Z940⟩,⟨(R (R Z1974 u70 70) u104 104),Z6456,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2847 127),(R Z7104 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3739,(R Z7760 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,Z7842,(R u65 Z24 65)⟩,⟨Z1038,(R Z5248 u84 84),Z1038,Z1038⟩,⟨(R u40 Z2049 40),Z6564,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2940 113),Z7131,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4749 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1304,Z1304⟩,⟨(R u48 Z2253 48),(R Z6768 u94 94),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3100,(R Z7249 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4915 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5817 u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6891 u70 70),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7392 u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5066 u84 84) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z7027 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,Z7674,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),(R (R Z5285 u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6688,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2981,Z7165,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z315 15),(R Z4781 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,(R (R Z5406 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2300,Z6806,Z2300,Z2300⟩,⟨(R u63 Z3138 63),(R Z7282 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z567,(R (R (R Z4940 u22 22) u76 76) u86 86),Z567,Z567⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5890,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2530 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z7450 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z753 79),(R Z5095 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1923 u97 97),Z6248,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2774,(R Z7045 u82 82),Z2774,Z2774⟩,⟨Z3620,(R (R Z7694 u94 94) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4126 u22 22) u86 86),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1236,(R (R Z5321 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2149,(R Z6727 u70 70),Z2149,Z2149⟩,⟨Z3013,(R (R Z7185 u82 82) u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u40 Z366 40),Z4817,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1389 u95 95),(R Z5566 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2344,(R Z6833 u94 94),Z2344,Z2344⟩,⟨Z3196,Z7320,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z630 15),(R Z4988 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1761 u97 97),(R Z6020 u116 116),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2550 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3415,(R Z7584 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1939 40),Z6344,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2803 u86 86),Z7069,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3703,(R (R Z7730 u94 94) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4306 u22 22) u86 86),Z174,Z174⟩,⟨Z1288,(R (R Z5344 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2219,(R Z6748 u82 82),Z2219,Z2219⟩,⟨(R u127 Z3061 127),(R Z7226 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1424,(R Z5772 u106 106),Z1424,Z1424⟩,⟨(R u48 Z2364 48),Z6872,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3228 u94 94),(R Z7351 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z682,(R Z5031 u76 76),Z682,Z682⟩,⟨Z1818,(R Z6100 u70 70),Z1818,Z1818⟩,⟨Z2656,(R Z6995 u70 70),Z2656,Z2656⟩,⟨Z3467,(R Z7637 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R Z965 u84 84),(R Z5223 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1980 40),(R Z6484 u116 116),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2855,Z7108,Z2855,Z2855⟩,⟨Z3759,Z7764,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7808,(R u1 Z5 1)⟩,⟨Z974,(R Z5230 u84 84),Z974,Z974⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6516 u94 94),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u40 Z2873 40),(R Z7115 u116 116),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4649 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1293,(R (R Z5354 u22 22) u86 86),Z1293,Z1293⟩,⟨(R u99 Z2230 99),(R Z6754 u82 82),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3073,(R Z7234 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z472,(R Z4888 u106 106),Z472,Z472⟩,⟨Z1452,(R Z5789 u106 106),Z1452,Z1452⟩,⟨Z2384,Z6877,Z2384,Z2384⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7358,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z690,(R (R Z5039 u76 76) u106 106),Z690,Z690⟩,⟨Z1833,Z6121,Z1833,Z1833⟩,⟨Z2666,(R Z7000 u70 70),Z2666,Z2666⟩,⟨Z3495,(R Z7642 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R Z7847 u116 116),(R u65 Z31 65)⟩,⟨Z1063,(R Z5256 u84 84),Z1063,Z1063⟩,⟨Z2089,(R Z6620 u116 116),Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z7136,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z256,Z4760,Z256,Z256⟩,⟨Z1310,(R (R Z5389 u22 22) u86 86),Z1310,Z1310⟩,⟨(R u48 Z2260 48),Z6775,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3113,(R Z7255 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4923 u76 76) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,Z5837,Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R Z6899 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7422,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5075 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,(R (R Z6192 u82 82) u94 94),Z1896,Z1896⟩,⟨(R u113 Z2727 113),(R Z7032 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,Z7680,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3875,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1161 88),(R (R Z5296 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2138,(R Z6708 u116 116),Z2138,Z2138⟩,⟨Z2989,(R Z7170 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4787 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R (R Z5417 u22 22) u86 86),Z1364,Z1364⟩,⟨(R Z2318 u47 47),Z6817,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3154 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z585,(R (R (R Z4946 u22 22) u76 76) u86 86),Z585,Z585⟩,⟨Z1733,(R Z5956 u70 70),Z1733,Z1733⟩,⟨(R u113 Z2538 113),(R Z6927 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z7477,Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5150 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1928 40),Z6276,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2779 u22 22),(R Z7051 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3639,(R Z7711 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4254 u22 22) u86 86),Z146,Z146⟩,⟨Z1264,(R (R Z5331 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2154,Z6733,Z2154,Z2154⟩,⟨Z3018,(R Z7192 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4860,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1396,Z5629,Z1396,Z1396⟩,⟨(R u48 Z2350 48),(R Z6838 u94 94),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3208,(R Z7332 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),(R Z5013 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u99 Z1798 99),(R Z6040 u70 70),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6979 u70 70) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3434,(R Z7594 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1944,Z6420,Z1944,Z1944⟩,⟨(R u63 Z2824 63),Z7080,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3718,(R Z7745 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,Z7833,(R u1 Z12 1)⟩,⟨Z984,(R Z5237 u84 84),Z984,Z984⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6528 u94 94),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7120 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4737 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1297,(R (R Z5374 u22 22) u86 86),Z1297,Z1297⟩,⟨Z2242,(R Z6760 u82 82),Z2242,Z2242⟩,⟨Z3087,(R (R Z7238 u82 82) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z481,Z4901,Z481,Z481⟩,⟨Z1470,(R Z5796 u106 106),Z1470,Z1470⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6882 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7374 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,(R Z5050 u76 76),Z695,Z695⟩,⟨(R u40 Z1837 40),Z6140,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2670,(R (R Z7013 u70 70) u116 116),Z2670,Z2670⟩,⟨Z3515,Z7648,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R Z5274 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2104,Z6660,Z2104,Z2104⟩,⟨Z2961,Z7158,Z2961,Z2961⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1324,(R (R Z5396 u22 22) u86 86),Z1324,Z1324⟩,⟨(R (R Z2289 u106 106) u112 112),Z6781,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3120,(R (R Z7269 u82 82) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z5845 u106 106),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2518 49),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7431 u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1905,(R Z6216 u82 82),Z1905,Z1905⟩,⟨(R u113 Z2738 113),(R Z7036 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,Z7684,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1181 u95 95),(R Z5312 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2142,(R Z6715 u70 70),Z2142,Z2142⟩,⟨Z2995,(R Z7175 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z5543,Z1371,Z1371⟩,⟨Z2329,Z6823,Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R Z7292 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z589,(R Z4966 u76 76),Z589,Z589⟩,⟨Z1737,Z5984,Z1737,Z1737⟩,⟨(R u49 Z2543 49),(R Z6941 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,Z7568,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z786 79),(R Z5165 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,Z6292,Z1932,Z1932⟩,⟨Z2790,(R Z7057 u94 94),Z2790,Z2790⟩,⟨Z3666,(R Z7723 u94 94),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4274 u22 22) u86 86),Z159,Z159⟩,⟨Z1274,(R (R Z5335 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2189,Z6738,Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z7215 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5753,Z1403,Z1403⟩,⟨Z2355,(R Z6845 u116 116),Z2355,Z2355⟩,⟨Z3215,(R Z7340 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z659 79),(R Z5019 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u99 Z1808 99),(R Z6064 u70 70),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u49 Z2598 49),(R (R Z6986 u70 70) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,Z7626,Z3454,Z3454⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1967,Z6444,Z1967,Z1967⟩,⟨(R u127 Z2840 127),Z7097,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3733,(R Z7756 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,Z7839,(R u65 Z20 65)⟩,⟨(R Z992 u24 24),(R Z5241 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6552,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u49 Z2926 49),(R Z7126 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4745 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1301,(R (R Z5380 u22 22) u86 86),Z1301,Z1301⟩,⟨(R u48 Z2248 48),Z6764,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3095,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3095,Z3095⟩⟩,⟨⟨Z502,(R Z4912 u76 76),Z502,Z502⟩,⟨Z1492,Z5804,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6888 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7389 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z5060 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u99 Z1853 99),(R Z6160 u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2700,(R (R Z7024 u70 70) u116 116),Z2700,Z2700⟩,⟨Z3536,Z7662,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,(R Z5282 u84 84),Z1142,Z1142⟩,⟨Z2121,Z6676,Z2121,Z2121⟩,⟨Z2976,Z7162,Z2976,Z2976⟩⟩,⟨⟨Z300,(R Z4776 u84 84),Z300,Z300⟩,⟨(R Z1338 u82 82),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6787,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3124,(R Z7279 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4936 u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5855,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6912 u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z7441 u94 94) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5086 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u97 97),(R Z6228 u82 82),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2745 113),(R Z7041 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3602,(R Z7689 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5318 u22 22) u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2146,(R Z6723 u70 70),Z2146,Z2146⟩,⟨Z3006,(R Z7180 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z353,(R (R Z4797 u22 22) u86 86),Z353,Z353⟩,⟨Z1382,Z5556,Z1382,Z1382⟩,⟨Z2341,Z6827,Z2341,Z2341⟩,⟨Z3189,Z7299,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z620 15),(R Z4974 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1757,Z6008,Z1757,Z1757⟩,⟨(R u49 Z2547 49),(R Z6966 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3376,(R Z7578 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1936 40),Z6312,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2800,(R Z7065 u116 116),Z2800,Z2800⟩,⟨Z3697,(R (R Z7727 u94 94) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4290 u22 22) u86 86),Z164,Z164⟩,⟨Z1285,(R (R Z5340 u22 22) u86 86),Z1285,Z1285⟩,⟨(R (R Z2214 u35 35) u47 47),(R Z6745 u116 116),(R (R Z2214 u35 35) u47 47),(R (R Z2214 u35 35) u47 47)⟩,⟨(R u127 Z3051 127),(R Z7223 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4876 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5766,Z1410,Z1410⟩,⟨(R u48 Z2361 48),Z6869,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3225 u94 94),(R Z7348 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z676,(R Z5024 u76 76),Z676,Z676⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6088 u70 70),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u113 Z2635 113),(R (R Z6990 u70 70) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,Z7632,Z3463,Z3463⟩⟩,⟨⟨Z941,(R (R (R Z5206 u22 22) u84 84) u86 86),Z941,Z941⟩,⟨(R Z1975 u70 70),Z6464,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u127 Z2849 127),Z7105,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,Z7761,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7843 u116 116),(R u65 Z25 65)⟩,⟨(R Z1044 u22 22),(R Z5249 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6568,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2943 113),Z7132,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4750 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1305,(R (R Z5384 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u48 Z2254 48),Z6769,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,(R Z7251 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4916 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5818 u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6893 u70 70),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3265 63),(R Z7395 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5070 u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1873,(R Z6172 u82 82),Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R (R Z7028 u70 70) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,(R Z7675 u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1154 u24 24),(R Z5289 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6692 u116 116),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2984,Z7166,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z318 15),(R Z4782 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1343,(R (R Z5409 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2302,(R Z6807 u94 94),Z2302,Z2302⟩,⟨(R u63 Z3140 63),(R Z7283 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z569,(R (R (R Z4942 u22 22) u76 76) u86 86),Z569,Z569⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5914,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,Z7452,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z755 79),(R Z5108 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1924,(R Z6252 u94 94),Z1924,Z1924⟩,⟨(R Z2775 u22 22),(R Z7047 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,(R Z7695 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,(R (R Z5324 u22 22) u86 86),Z1242,Z1242⟩,⟨Z2150,(R (R Z6728 u70 70) u116 116),Z2150,Z2150⟩,⟨(R Z3014 u106 106),(R Z7186 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u88 Z385 88),Z4818,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1390 u95 95),(R Z5567 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2345,(R Z6834 u94 94),Z2345,Z2345⟩,⟨Z3197,(R Z7321 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R Z4989 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6024,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2551 49),(R Z6972 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R (R Z7585 u94 94) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5186,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1940 40),Z6348,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2804 u86 86),Z7070,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3704,(R (R Z7731 u94 94) u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4310 u22 22) u86 86),Z180,Z180⟩,⟨Z1289,(R (R Z5346 u22 22) u86 86),Z1289,Z1289⟩,⟨(R u99 Z2223 99),(R Z6749 u82 82),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u127 Z3062 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1427 96),(R Z5773 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2366,Z6873,Z2366,Z2366⟩,⟨(R Z3229 u94 94),(R Z7352 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z685,(R Z5033 u76 76),Z685,Z685⟩,⟨(R u40 Z1829 40),(R Z6104 u82 82),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2657,(R Z6996 u70 70),Z2657,Z2657⟩,⟨Z3488,(R Z7638 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R Z966 u84 84),(R Z5226 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u99 Z2015 99),Z6488,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2859,Z7110,Z2859,Z2859⟩,⟨Z3760,Z7765,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,Z7810,(R u1 Z7 1)⟩,⟨Z978,(R Z5232 u84 84),Z978,Z978⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6520 u94 94),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z2881 u24 24),Z7116,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4733 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1294,(R (R Z5360 u22 22) u86 86),Z1294,Z1294⟩,⟨Z2231,(R Z6756 u82 82),Z2231,Z2231⟩,⟨Z3082,(R (R Z7235 u82 82) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z475,Z4892,Z475,Z475⟩,⟨Z1456,Z5790,Z1456,Z1456⟩,⟨Z2394,(R Z6878 u116 116),Z2394,Z2394⟩,⟨(R u127 Z3248 127),(R Z7359 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,(R (R Z5040 u76 76) u106 106),Z691,Z691⟩,⟨Z1834,Z6124,Z1834,Z1834⟩,⟨Z2667,(R Z7010 u70 70),Z2667,Z2667⟩,⟨Z3496,Z7644,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3843,(R Z7850 u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1070 u86 86),(R Z5268 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2095,Z6624,Z2095,Z2095⟩,⟨(R u113 Z2955 113),(R Z7149 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,(R Z4761 u106 106),Z262,Z262⟩,⟨Z1311,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1311,Z1311⟩,⟨(R u48 Z2261 48),(R Z6776 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3116,(R Z7256 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4924 u76 76) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R Z5838 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R Z6900 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7424,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5078 u22 22) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1899,(R Z6196 u82 82),Z1899,Z1899⟩,⟨(R u113 Z2731 113),(R Z7033 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,Z7681,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨(R u88 Z1162 88),(R (R Z5297 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2139,Z6712,Z2139,Z2139⟩,⟨Z2990,(R Z7171 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4789 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z5424 u106 106),Z1366,Z1366⟩,⟨Z2326,(R Z6818 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R Z7289 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,(R (R (R Z4949 u22 22) u76 76) u86 86),Z586,Z586⟩,⟨Z1734,Z5960,Z1734,Z1734⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z6929 u70 70) u116 116),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3351,(R Z7480 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z763 15),(R Z5158 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1929,Z6280,Z1929,Z1929⟩,⟨Z2781,(R Z7052 u82 82),Z2781,Z2781⟩,⟨Z3641,(R (R Z7720 u94 94) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4258 u22 22) u86 86),Z148,Z148⟩,⟨Z1265,(R (R Z5332 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2155,Z6735,Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z7194 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4861 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1397,Z5640,Z1397,Z1397⟩,⟨(R u48 Z2351 48),Z6842,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3209,Z7333,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5014 u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u99 Z1799 99),(R Z6052 u70 70),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2594,(R Z6980 u70 70),Z2594,Z2594⟩,⟨Z3437,Z7596,Z3437,Z3437⟩⟩,⟨⟨(R Z886 u22 22),(R (R (R Z5198 u22 22) u84 84) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1955,Z6432,Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z7081,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,Z7746,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,Z7836,(R u1 Z15 1)⟩,⟨Z985,(R Z5238 u84 84),Z985,Z985⟩,⟨(R u40 Z2040 40),(R Z6532 u94 94),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2912,(R Z7123 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z199 1),(R Z4742 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1298,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1298,Z1298⟩,⟨(R u48 Z2243 48),(R (R Z6761 u82 82) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3091,(R (R Z7240 u82 82) u94 94),Z3091,Z3091⟩⟩,⟨⟨Z483,Z4902,Z483,Z483⟩,⟨Z1471,(R Z5797 u106 106),Z1471,Z1471⟩,⟨(R Z2398 u112 112),Z6883,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3253 127),(R Z7385 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,(R Z5054 u76 76),Z704,Z704⟩,⟨Z1838,Z6148,Z1838,Z1838⟩,⟨Z2671,(R Z7014 u70 70),Z2671,Z2671⟩,⟨Z3517,(R Z7649 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z5276 u84 84),Z1075,Z1075⟩,⟨Z2107,(R Z6664 u116 116),Z2107,Z2107⟩,⟨Z2965,Z7159,Z2965,Z2965⟩⟩,⟨⟨(R Z271 u22 22),(R Z4770 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1330,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1330,Z1330⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6782 u94 94),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3121 u116 116),(R Z7270 u82 82),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4931 u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5846 u106 106),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u49 Z2520 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3295 127),Z7432,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5082 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1906,(R Z6220 u82 82),Z1906,Z1906⟩,⟨(R u113 Z2739 113),(R Z7037 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R Z7685 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5313 u22 22) u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2143,(R Z6719 u70 70),Z2143,Z2143⟩,⟨Z2998,(R Z7176 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4793 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z5548,Z1375,Z1375⟩,⟨Z2330,Z6824,Z2330,Z2330⟩,⟨Z3175,Z7295,Z3175,Z3175⟩⟩,⟨⟨Z590,(R Z4970 u76 76),Z590,Z590⟩,⟨Z1750,(R Z5988 u94 94),Z1750,Z1750⟩,⟨(R u49 Z2544 49),(R (R Z6943 u70 70) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,Z7573,Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5166,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1933,Z6300,Z1933,Z1933⟩,⟨Z2791,Z7058,Z2791,Z2791⟩,⟨Z3668,(R (R Z7724 u94 94) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4278 u22 22) u86 86),Z160,Z160⟩,⟨Z1277,(R (R Z5337 u22 22) u86 86),Z1277,Z1277⟩,⟨(R (R Z2210 u35 35) u47 47),Z6742,(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,⟨(R u127 Z3045 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4869 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R Z5754 u106 106),Z1404,Z1404⟩,⟨Z2358,Z6846,Z2358,Z2358⟩,⟨Z3217,Z7341,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z660 79),(R Z5020 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u99 Z1809 99),(R Z6072 u70 70),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R (R Z6987 u70 70) u94 94),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3456,Z7629,Z3456,Z3456⟩⟩,⟨⟨Z917,(R (R (R Z5202 u22 22) u84 84) u86 86),Z917,Z917⟩,⟨(R (R Z1972 u70 70) u104 104),Z6448,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2841 127),Z7101,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3735,Z7758,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7840 u116 116),(R u65 Z21 65)⟩,⟨(R Z995 u24 24),(R Z5244 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6556,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u49 Z2930 49),(R Z7127 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4746 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1302,(R (R Z5381 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u48 Z2249 48),Z6766,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3096,(R (R Z7246 u82 82) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z506 u76 76),(R Z4913 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1493,Z5808,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6889 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z7390,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z5063 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1859,Z6161,Z1859,Z1859⟩,⟨(R u49 Z2701 49),(R Z7025 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3540,(R Z7664 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,(R Z5283 u84 84),Z1145,Z1145⟩,⟨Z2125,(R Z6680 u116 116),Z2125,Z2125⟩,⟨Z2977,Z7163,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4777 u84 84) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5402 u22 22) u86 86) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6788,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3127 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5882,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2527 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7445,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5087 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u97 97),(R Z6232 u82 82),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2753,(R (R Z7042 u82 82) u94 94),Z2753,Z2753⟩,⟨Z3603,(R Z7691 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z3986 u22 22) u86 86),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5319 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2147,(R Z6725 u70 70),Z2147,Z2147⟩,⟨Z3009,(R Z7183 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z354,(R (R Z4798 u22 22) u86 86),Z354,Z354⟩,⟨Z1387,(R Z5559 u106 106),Z1387,Z1387⟩,⟨Z2342,Z6828,Z2342,Z2342⟩,⟨Z3194,Z7302,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R Z4976 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6012,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2548 49),(R (R Z6968 u70 70) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R Z7580 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1937 40),Z6336,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2801 u86 86),Z7066,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3699,(R Z7728 u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4294 u22 22) u86 86),Z165,Z165⟩,⟨Z1286,(R (R Z5342 u22 22) u86 86),Z1286,Z1286⟩,⟨(R u99 Z2217 99),Z6746,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u127 Z3056 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z5768 u106 106),Z1414,Z1414⟩,⟨(R u48 Z2362 48),Z6870,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3226 u94 94),(R Z7349 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z679,(R Z5027 u76 76),Z679,Z679⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6092 u70 70) u116 116),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 (R u99 Z2636 99) 113),(R (R Z6991 u70 70) u94 94),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3464,(R Z7633 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z961,(R (R (R Z5207 u22 22) u84 84) u86 86),Z961,Z961⟩,⟨(R (R Z1976 u70 70) u104 104),Z6472,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u127 Z2850 127),Z7106,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3756,Z7762,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7844,(R u65 Z26 65)⟩,⟨(R Z1045 u22 22),(R Z5250 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z2053 40),Z6608,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2946 113),Z7133,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4751 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1306,(R (R Z5385 u22 22) u86 86),Z1306,Z1306⟩,⟨(R u48 Z2255 48),Z6771,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3107,(R Z7252 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R Z510 u106 106),(R Z4918 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5820 u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2509 49),(R Z6895 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7396 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5071 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,(R Z6176 u82 82),Z1885,Z1885⟩,⟨(R u49 Z2712 49),(R Z7029 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3560,Z7677,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1156 88),(R (R Z5292 u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6696,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2986,(R Z7167 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4784 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R (R Z5411 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2303,Z6808,Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R (R Z7284 u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,(R (R (R Z4943 u22 22) u76 76) u86 86),Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5922,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6920 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z7463,Z3323,Z3323⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5112,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u40 Z1925 40),Z6256,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2776 u22 22),(R Z7048 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3633,(R Z7696 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1259,(R (R Z5327 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2151,(R Z6730 u70 70),Z2151,Z2151⟩,⟨(R Z3015 u106 106),(R Z7187 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4819 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1392 u95 95),(R Z5569 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2347,(R Z6835 u94 94),Z2347,Z2347⟩,⟨Z3199,Z7322,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4995 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6028,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2572 113),(R Z6974 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z7586 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,Z6404,Z1941,Z1941⟩,⟨(R Z2805 u86 86),(R Z7071 u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3706,(R Z7732 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4593 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1290,(R (R Z5349 u22 22) u86 86),Z1290,Z1290⟩,⟨(R u99 Z2224 99),(R Z6751 u82 82),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u127 Z3063 127),(R Z7228 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R Z4883 u106 106),Z455,Z455⟩,⟨(R u96 Z1433 96),Z5777,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2367,Z6874,Z2367,Z2367⟩,⟨(R u63 Z3232 63),Z7354,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,(R Z5035 u76 76),Z686,Z686⟩,⟨(R u40 Z1830 40),Z6108,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2658,(R Z6997 u70 70),Z2658,Z2658⟩,⟨Z3489,(R Z7639 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z967 u84 84),(R Z5227 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u99 Z2016 99),(R Z6496 u94 94),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2860,Z7112,Z2860,Z2860⟩,⟨Z3762,(R Z7766 u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,Z7813,(R u1 Z8 1)⟩,⟨Z979,(R Z5234 u84 84),Z979,Z979⟩,⟨(R u40 Z2037 40),(R (R Z6521 u94 94) u116 116),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u88 Z2889 88),Z7117,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4734 u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1295,(R (R Z5361 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u99 Z2235 99),(R Z6758 u82 82),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3085,(R Z7236 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z478,Z4895,Z478,Z478⟩,⟨Z1465,Z5791,Z1465,Z1465⟩,⟨(R (R Z2395 u106 106) u112 112),Z6880,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),Z7360,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,(R (R Z5041 u76 76) u106 106),Z693,Z693⟩,⟨(R u40 Z1835 40),(R Z6128 u94 94),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2668,(R Z7011 u70 70),Z2668,Z2668⟩,⟨Z3498,Z7646,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7852 u116 116),Z35⟩,⟨(R Z1071 u86 86),(R Z5269 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2096,Z6628,Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z7150,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4763,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1317,(R (R Z5394 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2262,Z6777,Z2262,Z2262⟩,⟨(R Z3118 u116 116),(R Z7267 u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4927 u76 76) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1519,(R Z5841 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2516 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3291 127),Z7426,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5079 u22 22) u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1900,(R Z6204 u82 82),Z1900,Z1900⟩,⟨(R u113 Z2732 113),(R (R Z7034 u70 70) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,(R Z7682 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1165 88),(R Z5310 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2140,(R Z6713 u70 70),Z2140,Z2140⟩,⟨Z2991,Z7172,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4790 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z5514 u106 106),Z1369,Z1369⟩,⟨Z2327,Z6819,Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z587,(R (R (R Z4950 u22 22) u76 76) u86 86),Z587,Z587⟩,⟨Z1735,(R Z5964 u82 82),Z1735,Z1735⟩,⟨Z2541,(R Z6931 u70 70),Z2541,Z2541⟩,⟨Z3352,(R Z7487 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5160,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1930,(R Z6284 u116 116),Z1930,Z1930⟩,⟨Z2782,Z7055,Z2782,Z2782⟩,⟨Z3661,(R Z7721 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4262 u22 22) u86 86),Z150,Z150⟩,⟨Z1267,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1267,Z1267⟩,⟨Z2156,Z6736,Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R Z7197 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4863,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1398,Z5650,Z1398,Z1398⟩,⟨(R u48 Z2352 48),Z6843,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,Z7338,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z657 79),(R Z5015 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u99 Z1800 99),(R Z6056 u70 70),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2595 49),(R Z6981 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3439,Z7611,Z3439,Z3439⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5199 u22 22) u84 84) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1956,Z6436,Z1956,Z1956⟩,⟨(R u127 Z2834 127),Z7095,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3722,Z7754,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R Z7837 u116 116),(R u1 Z18 1)⟩,⟨Z986,(R Z5239 u84 84),Z986,Z986⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6540,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u49 Z2920 49),(R Z7124 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4743 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1299,(R (R Z5376 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2246,(R Z6762 u82 82),Z2246,Z2246⟩,⟨Z3093,(R (R Z7243 u82 82) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z484,(R (R Z4904 u76 76) u84 84),Z484,Z484⟩,⟨Z1490,(R Z5799 u106 106),Z1490,Z1490⟩,⟨(R Z2399 u106 106),(R (R Z6884 u70 70) u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3254 127),Z7386,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,(R (R (R Z5057 u22 22) u84 84) u86 86),Z710,Z710⟩,⟨(R u99 Z1846 99),Z6152,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2672,(R Z7015 u70 70),Z2672,Z2672⟩,⟨Z3521,Z7650,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z5277 u84 84),Z1129,Z1129⟩,⟨Z2108,Z6668,Z2108,Z2108⟩,⟨Z2966,(R Z7160 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R Z272 u22 22),(R Z4774 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5398 u22 22) u86 86) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6783,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3122 u116 116),(R Z7271 u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4934 u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5850 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6909 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7434 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5083 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,(R (R Z6224 u82 82) u116 116),Z1913,Z1913⟩,⟨(R u113 Z2743 113),(R Z7038 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,(R Z7686 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5315 u22 22) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2144,(R (R Z6720 u70 70) u94 94),Z2144,Z2144⟩,⟨Z3002,(R (R Z7177 u82 82) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4794 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z5552 u106 106),Z1376,Z1376⟩,⟨Z2338,Z6825,Z2338,Z2338⟩,⟨Z3177,(R Z7296 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z591,(R (R Z4972 u76 76) u106 106),Z591,Z591⟩,⟨Z1751,Z5992,Z1751,Z1751⟩,⟨(R u49 Z2545 49),(R Z6959 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R Z7575 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5169,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1934,Z6301,Z1934,Z1934⟩,⟨Z2793,Z7062,Z2793,Z2793⟩,⟨Z3690,(R Z7725 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4282 u22 22) u86 86),Z161,Z161⟩,⟨Z1282,(R (R Z5338 u22 22) u86 86),Z1282,Z1282⟩,⟨(R (R Z2211 u35 35) u47 47),Z6743,(R (R Z2211 u35 35) u47 47),(R (R Z2211 u35 35) u47 47)⟩,⟨(R u127 Z3049 127),(R Z7217 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4870,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5758,Z1408,Z1408⟩,⟨(R u48 Z2359 48),Z6847,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3220,Z7342,Z3220,Z3220⟩⟩,⟨⟨Z669,(R (R Z5022 u76 76) u106 106),Z669,Z669⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6080 u70 70),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u113 Z2633 113),(R (R Z6988 u70 70) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,(R Z7630 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z922,(R (R (R Z5203 u22 22) u84 84) u86 86),Z922,Z922⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6452 u94 94),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u127 Z2846 127),Z7102,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3737,Z7759,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R Z7841 u116 116),(R u65 Z22 65)⟩,⟨Z1023,(R Z5245 u84 84),Z1023,Z1023⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6560 u116 116),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u49 Z2932 49),Z7129,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4748 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1303,(R (R Z5382 u22 22) u86 86),Z1303,Z1303⟩,⟨Z2252,Z6767,Z2252,Z2252⟩,⟨Z3097,(R (R Z7247 u82 82) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4914 u76 76) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5816,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6890 u70 70) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7391,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5065 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6164,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2705 49),(R Z7026 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3542,Z7673,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1151 u24 24),(R Z5284 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6684,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2978,(R Z7164 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z309 15),(R Z4778 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5405 u22 22) u86 86),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2295,(R Z6790 u116 116),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z7281 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5886 u82 82),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2529 113),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7448,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),Z5092,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u97 97),Z6244,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2767,(R Z7043 u82 82),Z2767,Z2767⟩,⟨Z3613,(R Z7692 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨Z2148,(R Z6726 u70 70),Z2148,Z2148⟩,⟨(R Z3012 u106 106),(R Z7184 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z364,Z4816,Z364,Z364⟩,⟨(R Z1388 u95 95),Z5563,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2343,(R Z6829 u94 94),Z2343,Z2343⟩,⟨Z3195,(R Z7304 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R Z4981 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6016,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2549 49),(R Z6970 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z7583 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1938 40),(R Z6340 u116 116),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2802 u86 86),Z7067,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3701,(R Z7729 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z167,(R (R Z4302 u22 22) u86 86),Z167,Z167⟩,⟨Z1287,(R (R Z5343 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2218,Z6747,Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R Z7225 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1421 96),(R Z5769 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u48 Z2363 48),(R Z6871 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3227 u94 94),(R (R Z7350 u94 94) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z680,(R (R Z5029 u76 76) u106 106),Z680,Z680⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6096 u70 70),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2655,(R Z6993 u70 70),Z2655,Z2655⟩,⟨Z3465,(R Z7635 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z964 u84 84),(R Z5222 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6476,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R Z7107 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3758,(R Z7763 u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,Z7845,(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),(R (R Z5251 u84 84) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z6612,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z7134 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4752 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R (R Z5387 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2258,Z6773,Z2258,Z2258⟩,⟨Z3109,(R Z7253 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4920 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1499 u95 95),Z5835,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2510 49),(R Z6896 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7415,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5072 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1893,(R Z6184 u82 82),Z1893,Z1893⟩,⟨(R u49 Z2717 49),(R Z7030 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3563,Z7678,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1158 88),(R (R Z5293 u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2135 u97 97),Z6700,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2987,Z7168,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4785 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R (R Z5415 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2304,Z6813,Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R Z7285 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z580,(R (R (R Z4944 u22 22) u76 76) u86 86),Z580,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5930,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z7465 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),Z5117,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1926 40),Z6264,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2777 u22 22),(R Z7049 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3635,(R (R Z7709 u94 94) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1260,(R (R Z5328 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2152,(R Z6731 u82 82),Z2152,Z2152⟩,⟨(R Z3016 u106 106),(R Z7190 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4823,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1393 u95 95),(R Z5571 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2348,(R (R Z6836 u94 94) u116 116),Z2348,Z2348⟩,⟨Z3200,(R Z7329 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R Z4996 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u99 Z1796 99),(R Z6032 u70 70),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2573 113),(R Z6977 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R Z7587 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z878,(R (R (R Z5194 u22 22) u84 84) u86 86),Z878,Z878⟩,⟨Z1942,(R Z6408 u94 94),Z1942,Z1942⟩,⟨Z2806,Z7074,Z2806,Z2806⟩,⟨Z3710,Z7743,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4611,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1291,(R (R Z5350 u22 22) u86 86),Z1291,Z1291⟩,⟨Z2225,(R Z6752 u82 82),Z2225,Z2225⟩,⟨Z3068,(R Z7232 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z459,(R Z4884 u106 106),Z459,Z459⟩,⟨(R (R Z1444 u76 76) u84 84),Z5782,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2382,(R Z6875 u116 116),Z2382,Z2382⟩,⟨(R u63 Z3233 63),Z7356,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R (R Z5036 u76 76) u106 106),Z688,Z688⟩,⟨(R u40 Z1831 40),Z6112,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2664,(R (R Z6998 u70 70) u116 116),Z2664,Z2664⟩,⟨Z3491,(R (R Z7640 u94 94) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z972,(R (R Z5228 u84 84) u106 106),Z972,Z972⟩,⟨(R u99 Z2022 99),(R Z6504 u94 94),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2870,Z7113,Z2870,Z2870⟩,⟨Z3763,(R Z7767 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34880 ok34880)
