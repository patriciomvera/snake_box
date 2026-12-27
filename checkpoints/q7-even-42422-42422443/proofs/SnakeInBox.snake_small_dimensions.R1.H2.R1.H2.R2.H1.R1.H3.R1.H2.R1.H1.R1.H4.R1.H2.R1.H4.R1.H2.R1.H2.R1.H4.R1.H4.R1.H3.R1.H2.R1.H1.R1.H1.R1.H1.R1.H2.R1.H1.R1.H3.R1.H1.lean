import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065222246416) (lf 57349) (lf 57349)) (node (lf 10846928735012546469894) (lf 12819152934) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1008921229322158224) (lf 107763280150566) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577880247)) (node (node (lf 7379454313395251101828) (lf 138549740404776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189349415) (lf 14966980688) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 1098993765584617520) (lf 121510733439179) (lf 121510733439179)) (lf 2056439)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001260109995) (lf 846751503716155400) (lf 138001260109995) (lf 138001260109995)) (node (lf 1594336947366314084) (lf 13288407110) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3309861)) (node (node (lf 14698373275) (lf 105012487651336) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453701) (lf 7674692292762348781588) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 3342675))) (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981128999046) (lf 778288) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605361344659) (lf 7453376411968333201450) (lf 133605361344659) (lf 133605361344659)) (lf 140754200461496)) (node (node (lf 13624270987) (lf 123156577386536) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 15838576735) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057749) (lf 846777891995222072) (lf 68725987057749) (lf 68725987057749)) (lf 1056865)) (node (node (lf 14161207443) (lf 119860189937736) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021021) (lf 134149546344456) (lf 139100906021021) (lf 139100906021021)) (lf 7852564549) (lf 3326259)) (node (node (lf 88521223348365) (lf 122604942032908) (lf 88521223348365) (lf 88521223348365)) (node (lf 110514207752328) (lf 9932963860) (lf 110514207752328) (lf 110514207752328)) (lf 15973843152) (lf 3539297))) (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 882810542942093372) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327135043605) (lf 1062950674377408560) (lf 64327135043605) (lf 64327135043605)) (lf 68727329366109)) (node (node (lf 10537246853) (lf 113261375242286) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 6272559592575707807752) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 7674737350748855124028) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3383707)) (node (node (lf 116558702747780) (lf 123159530176596) (lf 116558702747780) (lf 116558702747780)) (node (lf 11953940565910847266820) (lf 101164465455116) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1108016365720617126) (lf 3547567)) (node (node (lf 221207) (lf 909808494965243924) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 6979715108) (lf 1695823) (lf 1695823)) (lf 16846315699) (lf 3277173))) (node (node (node (lf 13356032135) (lf 9150539909450900865052) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 1098986074036666436) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653250196) (lf 1062957271447273520) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664395965)) (node (node (lf 7600842263877932630150) (lf 116561655005256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136901614297257) (lf 747672311913824264) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695248) (lf 936856481612562500) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3326229)) (node (node (lf 153933104447496) (lf 9150566961834990714964) (lf 153933104447496) (lf 153933104447496)) (node (lf 118211393167559) (lf 7453250299084138692628) (lf 118211393167559) (lf 118211393167559)) (lf 16040943787) (lf 3260747)) (node (node (lf 1826959) (lf 122609103093796) (lf 1826959) (lf 1826959)) (node (lf 1712209) (lf 990907372917112868) (lf 1712209) (lf 1712209)) (lf 1135043461982863588) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 116557896908816) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 945860936517435434) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668972429395) (lf 7674755353052736733222) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 9150697582724241866934)) (node (node (lf 1138699) (lf 7379535391378320605224) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 990907373118521426) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 16375513136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023663)) (node (node (lf 936836693155217544) (lf 102266795671606) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227824150620029098) (lf 882780300735184904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 129755928952906) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 33537050976269) (lf 891817738707189768) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120453641) (lf 882786897804951572) (lf 44535120453641) (lf 44535120453641)) (lf 1958119) (lf 3440987))) (node (node (node (lf 2483134469) (lf 92369446043676) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 134153237332016) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089990970819895442) (lf 120957688315946) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 8255135803)) (node (node (lf 7453250302387237781643) (lf 9150539916047970631720) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 16376389748) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492374438441861204) (lf 108863999754296) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105593)) (node (node (lf 7748434236364146507923) (lf 8265096218100487585864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 7674512144379207122956) (lf 1564855) (lf 1564855)) (lf 15906676933) (lf 3522871)) (node (node (lf 121506840682637) (lf 882810539720867852) (lf 121506840682637) (lf 121506840682637)) (node (lf 1486246157188972619) (lf 11140382756) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1990771) (lf 3342691))) (node (node (node (lf 4764852231) (lf 8265042150715703230492) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128457) (lf 891820491177246788) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704470319301) (lf 909830483788398640) (lf 134704470319301) (lf 134704470319301)) (lf 114852675792889672658419804)) (node (node (lf 5301739535) (lf 8265105211006091182126) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 7453151213295266594824) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 936852083566051388) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326217)) (node (node (lf 5838659603) (lf 123159664394326) (lf 5838659603) (lf 5838659603)) (node (lf 125358554284229) (lf 114358605185036) (lf 125358554284229) (lf 125358554284229)) (lf 108807751456828358694338600) (lf 3260741)) (node (node (lf 1319067) (lf 9932890132) (lf 1319067) (lf 1319067)) (node (lf 100949364644899552838074382) (lf 101162049536036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727597867093) (lf 3424633))) (node (node (node (lf 4899086345) (lf 9298140883638609985564) (lf 4899086345) (lf 4899086345)) (node (lf 1053944579064422538) (lf 14966898758) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248573974) (lf 990900775847247920) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445872513900345000124)) (node (node (lf 44533509398541) (lf 138551887888456) (lf 44533509398541) (lf 44533509398541)) (node (lf 136351858475176) (lf 846751500763267080) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585337444088922192) (lf 120959433146436) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3522841)) (node (node (lf 1269787) (lf 9150593984532266614870) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 882786895388868628) (lf 118210990497927) (lf 118210990497927)) (lf 9224444023324234301610) (lf 3457359)) (node (node (lf 15100813457) (lf 1564708) (lf 15100813457) (lf 15100813457)) (node (lf 53331750363153) (lf 129749620686884) (lf 53331750363153) (lf 53331750363153)) (lf 1135043461982748884) (lf 85771570872336)))) (node (node (node (node (lf 1138821) (lf 100065222246416) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 990896932791222314) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953392339) (lf 11140923430) (lf 120410953392339) (lf 120410953392339)) (lf 13872528070710259515448)) (node (node (lf 5033287691) (lf 7896107275837910876200) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260750) (lf 1099000918718709842) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 1099008059235991600) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958079)) (node (node (lf 5570207763) (lf 123157516910646) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 8707754990291166740488) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 134154378182736) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 10478164998020038606868) (lf 14966390792) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729259970569) (lf 8707754996888236507156) (lf 57729259970569) (lf 57729259970569)) (lf 16040943791) (lf 3244381))) (node (node (node (lf 4630814725) (lf 6862972507520915324956) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 12819251250) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327672045651) (lf 882806686598234160) (lf 64327672045651) (lf 64327672045651)) (lf 16980598971)) (node (node (lf 1206980094371930122) (lf 9298167911833444024360) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102266796662930) (lf 5460866824533992112136) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103053766869) (lf 115461069619256) (lf 139103053766869) (lf 139103053766869)) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 116562057658446) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441222253529727024) (lf 9395535884) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 7047274567) (lf 3244349)) (node (node (lf 121508719730837) (lf 12818939916) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519692063694858) (lf 101158828245028) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 7718199347) (lf 3309929))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (node (lf 11342758024) (lf 936856487451033668) (lf 11342758024) (lf 11342758024)) (node (lf 121510330671253) (lf 103361072824368) (lf 121510330671253) (lf 121510330671253)) (lf 139105067245805)) (node (node (lf 9731956871) (lf 136351656640566) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 765686706262540296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 990895279094595644) (lf 778327) (lf 778327)) (lf 3293453)) (node (node (lf 14429642899) (lf 138553095848026) (lf 14429642899) (lf 14429642899)) (node (lf 125358554259588) (lf 134149814779916) (lf 125358554259588) (lf 125358554259588)) (lf 7315742795) (lf 3211591)) (node (node (lf 1826977) (lf 105014769303588) (lf 1826977) (lf 1826977)) (node (lf 131405666967751) (lf 13153894436) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028083) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 95668786282536) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906349197) (lf 13556768842) (lf 15906349197) (lf 15906349197)) (node (lf 999917328870719638) (lf 111057654333488) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056863)) (node (node (lf 79724190736521) (lf 1835104) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104750433446281242) (lf 6936804508817045258248) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1153045214564941984) (lf 1062957271447568452) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359007)) (node (node (lf 10537361555) (lf 9298276029010826690656) (lf 10537361555) (lf 10537361555)) (node (lf 127007486173319) (lf 990873288056373268) (lf 127007486173319) (lf 127007486173319)) (lf 200119438647402) (lf 3211601)) (node (node (lf 1315106069458231300) (lf 120952655151140) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 123709085573321) (lf 891803990382477350) (lf 123709085573321) (lf 123709085573321)) (lf 7986798679) (lf 92368640737296)))) (node (node (node (node (lf 1204363) (lf 117657408552976) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 108864469516336) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410819158163) (lf 93465468076074) (lf 120410819158163) (lf 120410819158163)) (lf 140754200477940)) (node (node (lf 10403029131) (lf 113260972589096) (lf 10403029131) (lf 10403029131)) (node (lf 3288719377) (lf 1564776) (lf 3288719377) (lf 3288719377)) (node (lf 53332555816989) (lf 7305757431078695960632) (lf 53332555816989) (lf 53332555816989)) (lf 8658067553)) (node (node (lf 10403094675) (lf 9298167919530025418806) (lf 10403094675) (lf 10403094675)) (node (lf 8389107741) (lf 8117504215927661133832) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 14764802140) (lf 7047258149) (lf 7047258149)) (lf 3244337)) (node (node (lf 121506572230805) (lf 1099000913752653832) (lf 121506572230805) (lf 121506572230805)) (node (lf 114912455614601) (lf 115458653700116) (lf 114912455614601) (lf 114912455614601)) (lf 16040960209) (lf 3440993))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061861) (lf 12819300408) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327135158293) (lf 945857082320945200) (lf 64327135158293) (lf 64327135158293)) (lf 16846250171)) (node (node (lf 10537246859) (lf 123156980039726) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322962) (lf 6936606350433440595976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709890928797) (lf 129754720993336) (lf 123709890928797) (lf 123709890928797)) (lf 3293443)) (node (node (lf 954848892909928580) (lf 136353267253326) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 882782497342357516) (lf 1613893) (lf 1613893)) (lf 16040911015) (lf 3408193)) (node (node (lf 8117414157133615939732) (lf 1098983321835044876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119860593516682) (lf 111055640854564) (lf 119860593516682) (lf 119860593516682)) (lf 16443662515) (lf 3309933))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577880973322) (lf 13154115652) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 990909030104334484) (lf 909834881834975280) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304224719085)) (node (node (lf 13892706443) (lf 116560715481146) (lf 13892706443) (lf 13892706443)) (node (lf 8120639543) (lf 9127100424) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 891820485338775620) (lf 1827031) (lf 1827031)) (lf 3195157)) (node (node (lf 963870385950048390) (lf 7896161339924160348238) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 56630687883271) (lf 9932406804) (lf 56630687883271) (lf 56630687883271)) (lf 16846266603) (lf 3342663)) (node (node (lf 1826971) (lf 105015977410596) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125297862) (lf 13288128548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104933028053) (lf 3416479))) (node (node (node (lf 110512261111941) (lf 109962437656616) (lf 110512261111941) (lf 110512261111941)) (node (lf 129754989936780) (lf 1062972121162809418) (lf 129754989936780) (lf 129754989936780)) (node (lf 1794139) (lf 114356189265968) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 114908697043081) (lf 117661971955796) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001394393267) (lf 7305757404690416893960) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 114362497499206) (lf 942181) (lf 942181)) (lf 3178789)) (node (node (lf 12550627475) (lf 860264503768612872) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177416278150) (lf 7231952420594004721684) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1941739) (lf 3195219)) (node (node (lf 30239724216359) (lf 134153237332004) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448465) (lf 6936804525309719674918) (lf 14027448465) (lf 14027448465)) (lf 16712130791) (lf 8264898028930557345808))))) (node (node (node (node (node (lf 90117) (lf 102264245534736) (lf 90117) (lf 90117)) (node (lf 10847144912193109426215) (lf 14966636582) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1728595) (lf 7453376409769309945894) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 900812293645844612) (lf 100066832859176) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328842871013457934) (lf 14094426194) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 138003542139091) (lf 14764703792) (lf 138003542139091) (lf 138003542139091)) (lf 2056431)) (node (node (lf 936828446616682632) (lf 123159932829786) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001260109979) (lf 7305793433487435923464) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 9003002008747719229510) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 8043618171440365453450) (lf 122604673695752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 7748515297854340235284) (lf 57729259987013) (lf 57729259987013)) (lf 7449927727) (lf 3359063))) (node (node (node (lf 2483101701) (lf 9298113855443775946768) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 1826864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1089990970954121427) (lf 111062083518506) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2056315)) (node (node (lf 11476885643) (lf 136350717116456) (lf 11476885643) (lf 11476885643)) (node (lf 1378164162030911539) (lf 15839518828) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 53332555767837) (lf 7748515317645549535288) (lf 53332555767837) (lf 53332555767837)) (lf 17249050873)) (node (node (lf 12013756563) (lf 123158724870216) (lf 12013756563) (lf 12013756563)) (node (lf 16980091037) (lf 666609713080860684) (lf 16980091037) (lf 16980091037)) (lf 7852564517) (lf 3359031)) (node (node (lf 103914654638229) (lf 860280996711710732) (lf 103914654638229) (lf 103914654638229)) (node (lf 114362699792520) (lf 134150351650836) (lf 114362699792520) (lf 114362699792520)) (lf 140753462198480) (lf 3162467))) (node (node (node (lf 2617319431) (lf 7600896313666168111132) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 891817742196850748) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330785989) (lf 1098979471933243440) (lf 121510330785989) (lf 121510330785989)) (lf 68727329366077)) (node (node (lf 702640716170477700) (lf 123156980039726) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957911) (lf 666607514862911496) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811344028) (lf 891816087292264508) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3457287)) (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (node (lf 1459221260487139332) (lf 7674692288364302270476) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 13282196222757368004680) (lf 3178821)) (node (node (lf 778267) (lf 945860935041040404) (lf 778267) (lf 778267)) (node (lf 44535523139655) (lf 134148203610148) (lf 44535523139655) (lf 44535523139655)) (lf 16309182643) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 9298113862040845713436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 1099000917779185732) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 1098986069003108400) (lf 1761367) (lf 1761367)) (lf 139104127525053)) (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (node (lf 12416630952) (lf 93467615510536) (lf 12416630952) (lf 12416630952)) (node (lf 1585320401457348688) (lf 115461874925636) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375385)) (node (node (lf 153935386165268) (lf 9150593983432754987092) (lf 153935386165268) (lf 153935386165268)) (node (lf 127007486189767) (lf 8707628896098669903892) (lf 127007486189767) (lf 127007486189767)) (lf 16846250187) (lf 3293515)) (node (node (lf 8191210140627507527822) (lf 115461539381284) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412361) (lf 14764703780) (lf 53331750412361) (lf 53331750412361)) (lf 1135043461982863572) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 117657408552976) (lf 155659) (lf 155659)) (node (lf 96218610196615) (lf 12819185706) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470404365078758055954) (lf 8707773021182350671910) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 2039929)) (node (node (lf 2885787659) (lf 102265856147496) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 1004423677276291154) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 120953259130928) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023647)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 7674737322161552801800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 115462680232016) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 51129237020685) (lf 1004418174752014344) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 9002893894868871446548) (lf 57729259986953) (lf 57729259986953)) (lf 1958095) (lf 3490139))) (node (node (node (lf 4630618117) (lf 7895963154052764991516) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 882810542271004722) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970954113170) (lf 846774590507466800) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16980599027)) (node (node (lf 1155085) (lf 8265105207707556298792) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 1099000919389798492) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709890978005) (lf 111063023042616) (lf 123709890978005) (lf 123709890978005)) (lf 17249018081)) (node (node (lf 1220629) (lf 8265123239698251857992) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 81373255860236) (lf 1564847) (lf 1564847)) (lf 16443547845) (lf 3359035)) (node (node (lf 121508719763613) (lf 891817738975625228) (lf 121508719763613) (lf 121508719763613)) (node (lf 1486237360290619402) (lf 91266444738596) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 7852679251) (lf 3178857))) (node (node (node (lf 4764917767) (lf 9150485866255372320796) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 1004411581708681284) (lf 57728185999369) (lf 57728185999369)) (node (lf 117112149942421) (lf 936852081955274800) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672658419772)) (node (node (lf 3154239495) (lf 9298167915131978907694) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418983) (lf 81372987424776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 120958896275516) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 5838659591) (lf 138552827412566) (lf 5838659591) (lf 5838659591)) (node (lf 116561655931012) (lf 8117504218126684389388) (lf 116561655931012) (lf 116561655931012)) (lf 13282196222757367775272) (lf 3293509)) (node (node (lf 1319063) (lf 14966489108) (lf 1319063) (lf 1319063)) (node (lf 114912858300615) (lf 12616957988) (lf 114912858300615) (lf 114912858300615)) (lf 112434676557187077582389332) (lf 3449251))) (node (node (node (lf 4899282953) (lf 9298167905236374257692) (lf 4899282953) (lf 4899282953)) (node (lf 12684976269) (lf 108864469794886) (lf 12684976269) (lf 12684976269)) (node (lf 135804116164807) (lf 108858631045168) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513899808129212)) (node (node (lf 44533509398537) (lf 1736788) (lf 44533509398537) (lf 44533509398537)) (node (lf 16644513960) (lf 9127198728) (lf 16644513960) (lf 16644513960)) (node (lf 123709890896033) (lf 13154189380) (lf 123709890896033) (lf 123709890896033)) (lf 3391773)) (node (node (lf 3959660571) (lf 9298167937122211463254) (lf 3959660571) (lf 3959660571)) (node (lf 127007083520135) (lf 891794094777827348) (lf 127007083520135) (lf 127007083520135)) (lf 1941613) (lf 3490127)) (node (node (lf 123156108116112) (lf 778276) (lf 123156108116112) (lf 123156108116112)) (node (lf 1513262256791076936) (lf 134148204068900) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8121147495) (lf 6862891436130552741904)))) (node (node (node (node (lf 1204357) (lf 109960827043856) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 1098983323848310826) (lf 127004935774343) (lf 127004935774343)) (node (lf 133605092925651) (lf 846770192460939306) (lf 133605092925651) (lf 133605092925651)) (lf 13872528070710259417144)) (node (node (lf 5033385995) (lf 8265042157312772997160) (lf 5033385995) (lf 5033385995)) (node (lf 1071961176664227982) (lf 14765514844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 101167015591986) (lf 1810525) (lf 1810525)) (lf 9445859000902036996286)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (node (lf 4094124061) (lf 111059801817096) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 120960372670546) (lf 7315726437) (lf 7315726437)) (lf 3326251)) (node (node (lf 10478164998020038606860) (lf 105012488110088) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874249) (lf 8707773011286746021908) (lf 57729796874249) (lf 57729796874249)) (lf 16040911055) (lf 3318163))) (node (node (node (lf 9463472261) (lf 102265050841116) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 14966734898) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132995624981) (lf 891813885987192880) (lf 51132995624981) (lf 51132995624981)) (lf 16846315739)) (node (node (lf 1206980094170578948) (lf 102266258800686) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133053390700723) (lf 630578717038575624) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510733455517) (lf 9002956965054864048184) (lf 121510733455517) (lf 121510733455517)) (lf 3219847)) (node (node (lf 117108525670547) (lf 117661569302606) (lf 117108525670547) (lf 117108525670547)) (node (lf 175930450870328) (lf 91268860657676) (lf 175930450870328) (lf 175930450870328)) (lf 7047274535) (lf 3277117)) (node (node (lf 121508719730829) (lf 9396019212) (lf 121508719730829) (lf 121508719730829)) (node (lf 129207314800843) (lf 103358119936036) (lf 129207314800843) (lf 129207314800843)) (lf 16577896691) (lf 3342697))) (node (node (node (lf 10134560903) (lf 119857237147676) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513416) (lf 945863686705791044) (lf 101166412513416) (lf 101166412513416)) (node (lf 134705007206549) (lf 1062952873400696880) (lf 134705007206549) (lf 134705007206549)) (lf 139105067245789)) (node (node (lf 11745239183) (lf 138550679928886) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 74770012209160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 7674737355146901635140) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 12282159239) (lf 136354475212896) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 81367081975828) (lf 1630279) (lf 1630279)) (lf 7315742763) (lf 3227975)) (node (node (lf 1269911) (lf 12818186276) (lf 1269911) (lf 1269911)) (node (lf 114912858267791) (lf 990899676335603748) (lf 114912858267791) (lf 114912858267791)) (lf 136905641320661) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 7822203205952626606120) (lf 110512261111943) (lf 110512261111943)) (node (lf 12617859212) (lf 14966931530) (lf 12617859212) (lf 12617859212)) (node (lf 1108007568553951382) (lf 1062960569982206000) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1007711)) (node (node (lf 114908697059469) (lf 2031736) (lf 114908697059469) (lf 114908697059469)) (node (lf 11585104750433446215706) (lf 7674674271766769500168) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1153045214564843680) (lf 1098986069003403332) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440927)) (node (node (lf 10537361547) (lf 105012756471820) (lf 10537361547) (lf 10537361547)) (node (lf 127008023044231) (lf 81370840170516) (lf 127008023044231) (lf 127008023044231)) (lf 1639378441399517284) (lf 3244369)) (node (node (lf 1315106069458231300) (lf 122610311200804) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 14027448521) (lf 11140464678) (lf 14027448521) (lf 14027448521)) (lf 7986798647) (lf 7379454313390888255504)))) (node (node (node (node (lf 80273610948740) (lf 119856431841296) (lf 80273610948740) (lf 80273610948740)) (node (lf 819750800968704134) (lf 122609103093808) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133604958691475) (lf 6936804527508742930474) (lf 133604958691475) (lf 133604958691475)) (lf 1153058410315284664)) (node (node (lf 11476770955) (lf 116559507521576) (lf 11476770955) (lf 11476770955)) (node (lf 3288670225) (lf 852063) (lf 3288670225) (lf 3288670225)) (node (lf 68725718605909) (lf 7674692312553558081592) (lf 68725718605909) (lf 68725718605909)) (lf 1056893)) (node (node (lf 12013707411) (lf 113263120072776) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656064114716) (lf 936823496263729160) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852630117) (lf 134155183489116) (lf 7852630117) (lf 7852630117)) (lf 3309873)) (node (node (lf 103914386186381) (lf 860268902083624972) (lf 103914386186381) (lf 103914386186381)) (node (lf 114912455598217) (lf 8117513229723985657876) (lf 114912455598217) (lf 114912455598217)) (lf 17248919761) (lf 3473761))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 12348809272) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045637) (lf 12348489776) (lf 64327672045637) (lf 64327672045637)) (lf 16846119099)) (node (node (lf 86321394720901) (lf 138550143057966) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 76974940848136) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 134152767569976) (lf 139103322218653) (lf 139103322218653)) (lf 3318163)) (node (node (lf 116558702747794) (lf 138552290541646) (lf 116558702747794) (lf 116558702747794)) (node (lf 1459221260487163973) (lf 9395634188) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 16577781959) (lf 3440961)) (node (node (lf 8117414157133615939724) (lf 105013292859412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128656686538890) (lf 114354578391076) (lf 128656686538890) (lf 128656686538890)) (lf 16577880275) (lf 3342701))) (node (node (node (lf 13355835527) (lf 8265069172313467502620) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966160039946) (lf 14966882372) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1098999269653364884) (lf 13153894448) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224719069)) (node (node (lf 11745222791) (lf 123157785346106) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 74773770305544) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 111063828348996) (lf 1827023) (lf 1827023)) (lf 3227925)) (node (node (lf 1543675913) (lf 9298122896727891165262) (lf 1543675913) (lf 1543675913)) (node (lf 12027736550504854519879) (lf 990873288056274964) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 15906726091) (lf 3162443)) (node (node (lf 1237135) (lf 122608163455012) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297806) (lf 13556596772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905641205973) (lf 3441021))) (node (node (node (lf 110512261177481) (lf 1376296) (lf 110512261177481) (lf 110512261177481)) (node (lf 129754989936780) (lf 1098989372571549770) (lf 129754989936780) (lf 129754989936780)) (node (lf 51133398278219) (lf 1062963868517138480) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 114909770817677) (lf 123159530176596) (lf 114909770817677) (lf 114909770817677)) (node (lf 103916399583387) (lf 7674692286165279014920) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 936857581124190278) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 14698111123) (lf 666607518017028104) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575462789254) (lf 7748461254658811691028) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16980484325) (lf 3227987)) (node (node (lf 30239724199943) (lf 134155384815652) (lf 30239724199943) (lf 30239724199943)) (node (lf 15101206729) (lf 101166210285606) (lf 15101206729) (lf 15101206729)) (lf 16712130775) (lf 7379481334988652527632))))) (node (node (node (node (node (lf 155653) (lf 109960827043856) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 882810541734133802) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 50033618231379) (lf 108862791794726) (lf 50033618231379) (lf 50033618231379)) (lf 16577781943)) (node (node (lf 900812294115631238) (lf 8264961092519480180776) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11142328842871013425166) (lf 14093639762) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 121510733439131) (lf 852016) (lf 121510733439131) (lf 121510733439131)) (lf 2056415)) (node (node (lf 936836693155233932) (lf 138553095848026) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001260044443) (lf 7674728314962298044424) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 114362765934666) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 1286173) (lf 860285394489851912) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 107762072190996) (lf 40136939708425) (lf 40136939708425)) (lf 7449731119) (lf 3424599))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 12818645040) (lf 1384489) (lf 1384489)) (node (lf 981902380739747986) (lf 8707773023381373927466) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389615707)) (node (node (lf 13624369291) (lf 138549740404776) (lf 13624369291) (lf 13624369291)) (node (lf 1378164161762451474) (lf 16376127604) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 68725987057693) (lf 107764488110136) (lf 68725987057693) (lf 68725987057693)) (lf 2105597)) (node (node (lf 14161240211) (lf 136352864600136) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198940) (lf 666609713886167052) (lf 138551150198940) (lf 138551150198940)) (lf 6778560549) (lf 3424567)) (node (node (lf 121506840682645) (lf 105012756086796) (lf 121506840682645) (lf 121506840682645)) (node (lf 114362699776136) (lf 9003001981259928535060) (lf 114362699776136) (lf 114362699776136)) (lf 17181819088) (lf 3228003))) (node (node (node (lf 4764803079) (lf 7896044218846057807900) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 12819333180) (lf 31339370061833) (lf 31339370061833)) (node (lf 134705007206611) (lf 882808885621522480) (lf 134705007206611) (lf 134705007206611)) (lf 68727329235005)) (node (node (lf 1171471) (lf 8265069182209072152622) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 6567707497755597504520) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 114361826410556) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3211529)) (node (node (lf 450583) (lf 138552693194836) (lf 450583) (lf 450583)) (node (lf 125908377215173) (lf 103363488743436) (lf 125908377215173) (lf 125908377215173)) (lf 13282196222757368004648) (lf 3195205)) (node (node (lf 188431) (lf 945837291984273428) (lf 188431) (lf 188431)) (node (lf 43435743043599) (lf 846777889042399268) (lf 43435743043599) (lf 43435743043599)) (lf 9224480056519836713138) (lf 3342709))) (node (node (node (lf 1122313) (lf 8265105201110486532124) (lf 1122313) (lf 1122313)) (node (lf 12550758539) (lf 13289119814) (lf 12550758539) (lf 12550758539)) (node (lf 12617996332616565440534) (lf 909835981346619440) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9445872513900345131228)) (node (node (lf 26939175837705) (lf 119860189937736) (lf 26939175837705) (lf 26939175837705)) (node (lf 16644513974) (lf 8707628889501600137224) (lf 16644513974) (lf 16644513974)) (node (lf 1585337444088922204) (lf 8117513256112264724548) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3424537)) (node (node (lf 153935386165256) (lf 9298276022413756923988) (lf 153935386165256) (lf 153935386165256)) (node (lf 113812943986823) (lf 828743699055116308) (lf 113812943986823) (lf 113812943986823)) (lf 16846250155) (lf 3342667)) (node (node (lf 10805813393) (lf 115455096930340) (lf 10805813393) (lf 10805813393)) (node (lf 44535523123217) (lf 852004) (lf 44535523123217) (lf 44535523123217)) (lf 1117027414004498644) (lf 3408255)))) (node (node (node (node (lf 1161938600137375748) (lf 123154966773776) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005338443943) (lf 11409285162) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512451469814947858) (lf 114360350015526) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 70926621122665)) (node (node (lf 5033271307) (lf 109962437656616) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 115461539561554) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 1062970465587003440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023615)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 108860778528776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 120960238452816) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 51131384569877) (lf 12818907144) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729796874309) (lf 7453376399873705295892) (lf 57729796874309) (lf 57729796874309)) (lf 1958063) (lf 3539291))) (node (node (node (lf 2483200005) (lf 8264898035527627112476) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 1004410480989077554) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 11945787440) (lf 1744981) (lf 1744981)) (lf 16980599019)) (node (node (lf 9887580933094851559428) (lf 9298122875837170237480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 134153237332072) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103322218715) (lf 8707773031077955321912) (lf 139103322218715) (lf 139103322218715)) (lf 2105569)) (node (node (lf 5704425491) (lf 9298167929425630068808) (lf 5704425491) (lf 5704425491)) (node (lf 4094107697) (lf 76969035464716) (lf 4094107697) (lf 4094107697)) (lf 134156258156740) (lf 3391803)) (node (node (lf 103914386137229) (lf 909832137485139980) (lf 103914386137229) (lf 103914386137229)) (node (lf 1486246156383641610) (lf 93461709930532) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 7852679219) (lf 3211625))) (node (node (node (lf 4765048839) (lf 113260167282716) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 909834889686761540) (lf 101716168335497) (lf 101716168335497)) (node (lf 134704470319253) (lf 12616958000) (lf 134704470319253) (lf 134704470319253)) (lf 114852675792889672658288700)) (node (node (lf 5301985295) (lf 1490998) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 8707529810309797806088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 12617318460) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 5838921751) (lf 123159932829786) (lf 5838921751) (lf 5838921751)) (node (lf 125357748953220) (lf 120955675049996) (lf 125357748953220) (lf 125357748953220)) (lf 13282196222757233557544) (lf 3342661)) (node (node (lf 1319055) (lf 1062954525352886292) (lf 1319055) (lf 1319055)) (node (lf 131405666967755) (lf 990895278289027108) (lf 131405666967755) (lf 131405666967755)) (lf 13724918087124272316500) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 95668786282536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906349227) (lf 1004418179181199434) (lf 15906349227) (lf 15906349227)) (node (lf 118211661586583) (lf 1062958370958917680) (lf 118211661586583) (lf 118211661586583)) (lf 9335178535360133824700)) (node (node (lf 10035389090457605750796) (lf 1753174) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1531963) (lf 990866690986606600) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942032) (lf 134153572876356) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490077)) (node (node (lf 6107144219) (lf 9150593986731289870426) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 909808493555744788) (lf 127008023109831) (lf 127008023109831)) (lf 1639378441399517284) (lf 3539279)) (node (node (lf 160531382312964) (lf 1826852) (lf 160531382312964) (lf 160531382312964)) (node (lf 1513254010252492816) (lf 828753594659766310) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8121147479) (lf 85771570872336)))) (node (node (node (node (lf 1138823) (lf 113259361976336) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 105015708942384) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211795902611) (lf 11408900138) (lf 118211795902611) (lf 118211795902611)) (lf 136905775554745)) (node (node (lf 5033517067) (lf 9150485872852442087464) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 14764728412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817045) (lf 115460666966066) (lf 53332555817045) (lf 53332555817045)) (lf 2105473)) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (node (lf 8389107771) (lf 909801898499457032) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 134154512400466) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 86322065875085) (lf 1062954524547579912) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912455614661) (lf 114359142055956) (lf 114912455614661) (lf 114912455614661)) (lf 16040911023) (lf 3375457))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 882810542673657912) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135158341) (lf 909828284765110320) (lf 64327135158341) (lf 64327135158341)) (lf 16846315707)) (node (node (lf 1206980094371930116) (lf 1425454) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133053122240658) (lf 630578717843881992) (lf 133053122240658) (lf 133053122240658)) (node (lf 139103053766813) (lf 120958627840056) (lf 139103053766813) (lf 139103053766813)) (lf 3252619)) (node (node (lf 117108525670533) (lf 119860592590926) (lf 117108525670533) (lf 117108525670533)) (node (lf 175930450870320) (lf 828739301008605196) (lf 175930450870320) (lf 175930450870320)) (lf 6912794663) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 14966423564) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410416439435) (lf 107756703318052) (lf 120410416439435) (lf 120410416439435)) (lf 16846332147) (lf 3178861))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (node (lf 12349415560) (lf 1004418178778546244) (lf 12349415560) (lf 12349415560)) (node (lf 134704470204565) (lf 1098981670956531760) (lf 134704470204565) (lf 134704470204565)) (lf 139105067245757)) (node (node (lf 13892722831) (lf 109963645616186) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 828737101985251336) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 108864805060676) (lf 1843423) (lf 1843423)) (lf 3490065)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (node (lf 47834058006599) (lf 882786895388770324) (lf 47834058006599) (lf 47834058006599)) (lf 7181262891) (lf 3260743)) (node (node (lf 1269903) (lf 14965669924) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 107759119400996) (lf 131405532717255) (lf 131405532717255)) (lf 139104664576213) (lf 3375485))) (node (node (node (lf 92918464454789) (lf 100066832859176) (lf 92918464454789) (lf 92918464454789)) (node (lf 15839232170) (lf 1004423676739420234) (lf 15839232170) (lf 15839232170)) (node (lf 1108007568553853078) (lf 13959299120) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093889000144529899614)) (node (node (lf 114908697059465) (lf 2064508) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916399648939) (lf 101164197019656) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 111063962566726) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 12550643867) (lf 1564767) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865450695) (lf 1062930883168043028) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 200119438647396) (lf 3342673)) (node (node (lf 160535408844804) (lf 12818645028) (lf 160535408844804) (lf 160535408844804)) (node (lf 15101206735) (lf 91266444820518) (lf 15101206735) (lf 15101206735)) (lf 7986667575) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (node (lf 1035927981531660455) (lf 122609640030256) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 133605361377491) (lf 101166478721066) (lf 133605361377491) (lf 133605361377491)) (lf 136905708437688)) (node (node (lf 13624254603) (lf 117659019165736) (lf 13624254603) (lf 13624254603)) (node (lf 1369121227842846736) (lf 1826920) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51133398294557) (lf 103366441533496) (lf 51133398294557) (lf 51133398294557)) (lf 8658034785)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 120955406614536) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 16375513192) (lf 7315693637) (lf 7315693637)) (lf 3162419)) (node (node (lf 121506572230797) (lf 105012755988492) (lf 121506572230797) (lf 121506572230797)) (node (lf 114362699792580) (lf 9002956945263654748180) (lf 114362699792580) (lf 114362699792580)) (lf 140753462198480) (lf 3490145))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 14966784056) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995510293) (lf 990893079265738800) (lf 51132995510293) (lf 51132995510293)) (lf 9298289549712696230074)) (node (node (lf 9731940485) (lf 9297996778346138517550) (lf 9731940485) (lf 9731940485)) (node (lf 11437512781245968695318) (lf 8117197971152999383048) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103053717661) (lf 107764756545596) (lf 139103053717661) (lf 139103053717661)) (lf 3326211)) (node (node (lf 116558232961156) (lf 117661971955796) (lf 116558232961156) (lf 116558232961156)) (node (lf 1459212463588810756) (lf 990868890009862156) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16577781927) (lf 3506497)) (node (node (lf 8117414155484147122316) (lf 860280997248581652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128657491845258) (lf 393252) (lf 128657491845258) (lf 128657491845258)) (lf 16577880243) (lf 3285391))) (node (node (node (lf 11208417415) (lf 8043735265026314502172) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966965346314) (lf 107764958167108) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1098995421161226388) (lf 990899676335603760) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664527069)) (node (node (lf 13892706439) (lf 138550948364346) (lf 13892706439) (lf 13892706439)) (node (lf 466985) (lf 1062924286098178056) (lf 466985) (lf 466985)) (node (lf 1843297) (lf 114362363281476) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 3825377289) (lf 9150593980134220103758) (lf 3825377289) (lf 3825377289)) (node (lf 12027736546106405347334) (lf 7453232284685629177876) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15906726059) (lf 3195211)) (node (node (lf 1564823) (lf 107764957872164) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125265038) (lf 13959299108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104664461525) (lf 3506557))) (node (node (node (lf 756683911430455428) (lf 117659019165736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15839232140) (lf 1099000918181838922) (lf 15839232140) (lf 15839232140)) (node (lf 104576584825608357357961242) (lf 14093533232) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105567)) (node (node (lf 114909770817673) (lf 138552693194836) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001394393243) (lf 103363220307976) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 115462009143366) (lf 942183) (lf 942183)) (lf 3227941)) (node (node (lf 12550627467) (lf 105012487553032) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575865442438) (lf 101165002326036) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1941733) (lf 3277139)) (node (node (lf 56628540203047) (lf 122606686961702) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399313) (lf 828753597881057318) (lf 14027399313) (lf 14027399313)) (lf 16712130743) (lf 95667175669776))))) (node (node (node (node (node (lf 90119) (lf 1179664) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 936853737262678058) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 50033618214931) (lf 8707755006783841157158) (lf 50033618214931) (lf 50033618214931)) (lf 16577650871)) (node (node (lf 900812294115631236) (lf 9150404808059149271080) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11142328842320922066958) (lf 14966997074) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 138003542139083) (lf 15838576688) (lf 138003542139083) (lf 138003542139083)) (lf 2056383)) (node (node (lf 936836693155233928) (lf 138553498501216) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7010609527555859234970) (lf 107761266884616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 120959835799626) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 15944730714125) (lf 882810539452432392) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874311) (lf 8117450179329202356244) (lf 57729796874311) (lf 57729796874311)) (lf 1958123) (lf 3539287))) (node (node (node (lf 1409392645) (lf 7379454319987958022172) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 129757338239024) (lf 26940786663461) (lf 26940786663461)) (node (lf 1089988771796639890) (lf 114360618450986) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 8389615675)) (node (node (lf 13624500363) (lf 8265069178910537269288) (lf 13624500363) (lf 13624500363)) (node (lf 1378164162030886930) (lf 16375513183) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 68725718556701) (lf 9002893914660080746552) (lf 68725718556701) (lf 68725718556701)) (lf 17249050849)) (node (node (lf 14161436819) (lf 138551887888456) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 7231790286609372577804) (lf 1564859) (lf 1564859)) (lf 16443613413) (lf 3506487)) (node (node (lf 103914654638221) (lf 860285394758287372) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663051) (lf 91262686642212) (lf 1663051) (lf 1663051)) (lf 17181802704) (lf 3309923))) (node (node (node (lf 2617368583) (lf 109961632350236) (lf 2617368583) (lf 2617368583)) (node (lf 57728186064937) (lf 105015977771068) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510330785941) (lf 891816085010481200) (lf 121510330785941) (lf 121510330785941)) (lf 68726792364093)) (node (node (lf 3154255887) (lf 9150512897748741242926) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 7305577260705321746440) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 8117504244514963456060) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293449)) (node (node (lf 712727) (lf 119861129461846) (lf 712727) (lf 712727)) (node (lf 117111478853765) (lf 107761535320076) (lf 117111478853765) (lf 117111478853765)) (lf 13282128667113555558440) (lf 3227973)) (node (node (lf 1288081172219478030) (lf 12819005460) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 100949364644900102929432590) (lf 12348489764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157) (lf 3252619))) (node (node (node (lf 2751602697) (lf 8265123215508996046876) (lf 2751602697) (lf 2751602697)) (node (lf 15772115115) (lf 13288333382) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672278) (lf 13288128560) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345131196)) (node (node (lf 44531361882121) (lf 123158724870216) (lf 44531361882121) (lf 44531361882121)) (node (lf 136351858475176) (lf 828737101985349640) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695248) (lf 9002956971651933814852) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490073)) (node (node (lf 153935386148872) (lf 8265123247394833252438) (lf 153935386148872) (lf 153935386148872)) (node (lf 127008023060679) (lf 846758097833033748) (lf 127008023060679) (lf 127008023060679)) (lf 15772246187) (lf 3440975)) (node (node (lf 15100813469) (lf 122609640030244) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412305) (lf 16375513124) (lf 53331750412305) (lf 53331750412305)) (lf 1135041812513980628) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 14966669354) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512453668838203410) (lf 120957419880486) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 66528306077753)) (node (node (lf 2885804043) (lf 7600959370658021179432) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260774) (lf 1098993770618060882) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 1098999263142838320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1958111)) (node (node (lf 3422724115) (lf 119858981978166) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 891787499989942280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 133056612319460) (lf 13959495760) (lf 133056612319460) (lf 133056612319460)) (lf 3244331)) (node (node (lf 51131384569869) (lf 9127583752) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535120437257) (lf 108861583835156) (lf 44535120437257) (lf 44535120437257)) (lf 16040943823) (lf 3195229))) (node (node (node (lf 4630683653) (lf 95667980976156) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 1004418177570586674) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132995625029) (lf 846777889042399280) (lf 51132995625029) (lf 51132995625029)) (lf 16980599003)) (node (node (lf 1206973497100812292) (lf 9150593959243499175976) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 1099008064269221996) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709890977949) (lf 114361557975096) (lf 123709890977949) (lf 123709890977949)) (lf 3162371)) (node (node (lf 5704491029) (lf 9298276015816687157320) (lf 5704491029) (lf 5704491029)) (node (lf 175925887434800) (lf 882782497342259212) (lf 175925887434800) (lf 175925887434800)) (lf 1892455) (lf 3522875)) (node (node (lf 121506572181645) (lf 945860934504169484) (lf 121506572181645) (lf 121506572181645)) (node (lf 1486246157188947978) (lf 11408850980) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 8255332403) (lf 3228009))) (node (node (node (lf 79187223900077411688054791) (lf 116558702215196) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12349415590) (lf 1004413780731969604) (lf 12349415590) (lf 12349415590)) (node (lf 134705007206597) (lf 990895278289027120) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792889672121417788)) (node (node (lf 9731956875) (lf 116560447045686) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 747672307484622856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 134153036005436) (lf 778331) (lf 778331)) (lf 3260685)) (node (node (lf 12282159251) (lf 136354072559706) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276696404100) (lf 9396092940) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1925227) (lf 3162439)) (node (node (lf 1564833) (lf 1098983322371915796) (lf 1564833) (lf 1564833)) (node (lf 114912858300559) (lf 945863679390810148) (lf 114912858300559) (lf 114912858300559)) (lf 13724936101522781798484) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 7379481348182792060968) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906201741) (lf 13557555274) (lf 15906201741) (lf 15906201741)) (node (lf 1108007568553951430) (lf 13556596784) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445872510601273245884)) (node (node (lf 10035389090457605750792) (lf 1785946) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 33539064487979) (lf 74773770403848) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714698912) (lf 9003002007648207601732) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522845)) (node (node (lf 6107389979) (lf 9298167939321234718810) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 9932505108) (lf 118211393151111) (lf 118211393151111)) (lf 200118431989860) (lf 3178833)) (node (node (lf 160535408869413) (lf 120959097602084) (lf 160535408869413) (lf 160535408869413)) (node (lf 1513262256791076880) (lf 846767993437683750) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 8121147447) (lf 9297861653864642740240)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 107764957872176) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361361107) (lf 990885382684278826) (lf 133605361361107) (lf 133605361361107)) (lf 141303956283577)) (node (node (lf 9597722763) (lf 9298059825442386935848) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 14967079004) (lf 3288719401) (lf 3288719401)) (node (lf 68725987057755) (lf 7231970454783723536440) (lf 68725987057755) (lf 68725987057755)) (lf 8658067577)) (node (node (lf 10134659219) (lf 9298122883533751631926) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 114358336749576) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 9003002015344788996178) (lf 7047258181) (lf 7047258181)) (lf 3211569)) (node (node (lf 103914386186389) (lf 1098983321566609416) (lf 103914386186389) (lf 103914386186389)) (node (lf 110514274869385) (lf 8117504222524730900500) (lf 110514274869385) (lf 110514274869385)) (lf 16040714415) (lf 3408225))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 891817741928415288) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734814781461) (lf 936849882931986480) (lf 46734814781461) (lf 46734814781461)) (lf 16846250203)) (node (node (lf 9731940491) (lf 116559910174766) (lf 9731940491) (lf 9731940491)) (node (lf 133053390676114) (lf 6789032397843495747592) (lf 133053390676114) (lf 133053390676114)) (node (lf 139103322218709) (lf 12348883000) (lf 139103322218709) (lf 139103322218709)) (lf 3285391)) (node (node (lf 85771907383428) (lf 123159127523406) (lf 85771907383428) (lf 85771907383428)) (node (lf 175930450837552) (lf 846753699786522636) (lf 175930450837552) (lf 175930450837552)) (lf 16040911047) (lf 3375425)) (node (node (lf 8117288054694580748428) (lf 105012756545548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128657491869899) (lf 108856349163556) (lf 128657491869899) (lf 128657491869899)) (lf 16443662547) (lf 3244397))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 13154902084) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364932) (lf 891820483057057840) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139105067180253)) (node (node (lf 11745222795) (lf 1523770) (lf 11745222795) (lf 11745222795)) (node (lf 466999) (lf 891787497707962376) (lf 466999) (lf 466999)) (node (lf 1827035) (lf 8117459212916736180292) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 14429905047) (lf 138555109113976) (lf 14429905047) (lf 14429905047)) (node (lf 47834057990151) (lf 945837291111481364) (lf 47834057990151) (lf 47834057990151)) (lf 16040960235) (lf 3293511)) (node (node (lf 1564827) (lf 122607492284452) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 1062957271447273508) (lf 113813078204559) (lf 113813078204559)) (lf 139104933028069) (lf 3391869))) (node (node (node (lf 110510650499205) (lf 102265856147496) (lf 110510650499205) (lf 110510650499205)) (node (lf 15839084684) (lf 1062960575552520266) (lf 15839084684) (lf 15839084684)) (node (lf 9076798001593970114710) (lf 990906273405468720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105595)) (node (node (lf 88520417976457) (lf 123159127523406) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399648923) (lf 828737105206640648) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 8707773038774536716358) (lf 876645) (lf 876645)) (lf 3522847)) (node (node (lf 14698127515) (lf 12818645087) (lf 14698127515) (lf 14698127515)) (node (lf 963883583378350214) (lf 1098959680723877908) (lf 963883583378350214) (lf 963883583378350214)) (lf 16980484331) (lf 3162451)) (node (node (lf 1368103) (lf 129755190755364) (lf 1368103) (lf 1368103)) (node (lf 123709085573265) (lf 1062940778772693030) (lf 123709085573265) (lf 123709085573265)) (lf 16712130803) (lf 7822176171160722800656)))) (node (node (node (node (lf 872488965) (lf 136349106503696) (lf 872488965) (lf 872488965)) (node (lf 1035923583082487942) (lf 1564720) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133605092909203) (lf 107763548586026) (lf 133605092909203) (lf 133605092909203)) (lf 140754200477880)) (node (node (lf 11476787339) (lf 119858042454056) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 15839256684) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 8117414170323392626744) (lf 68725718605853) (lf 68725718605853)) (lf 1056889)) (node (node (lf 12013723795) (lf 117661166649416) (lf 12013723795) (lf 12013723795)) (node (lf 16980091067) (lf 9127657480) (lf 16980091067) (lf 16980091067)) (lf 7315693605) (lf 3195187)) (node (node (lf 121508719730843) (lf 76972189581324) (lf 121508719730843) (lf 121508719730843)) (node (lf 936859236700815496) (lf 120956211920916) (lf 936859236700815496) (lf 936859236700815496)) (lf 17181819116) (lf 3514795))) (node (node (node (lf 882786900221427845) (lf 7379535384781250838556) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31338833158153) (lf 105015709335608) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045589) (lf 101162049536048) (lf 64327672045589) (lf 64327672045589)) (lf 2072701)) (node (node (lf 10537279629) (lf 109962840309806) (lf 10537279629) (lf 10537279629)) (node (lf 11437512781245968597014) (lf 666607514057605128) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1135030266232520916) (lf 8117450201319434911804) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3449251)) (node (node (lf 954848892909928580) (lf 119860995244116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1459221259681832964) (lf 7674674273965792755724) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 15503777959) (lf 3522881)) (node (node (lf 8117414157133615890572) (lf 882810540257738772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173398212746) (lf 120952453464100) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16846315731) (lf 3482023))) (node (node (node (lf 13355901063) (lf 8265096193911231774748) (lf 13355901063) (lf 13355901063)) (node (lf 12550791339) (lf 1062957277017636932) (lf 12550791339) (lf 12550791339)) (node (lf 9003002017000365523092) (lf 107759119401008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664527037)) (node (node (lf 13892968591) (lf 1638472) (lf 13892968591) (lf 13892968591)) (node (lf 991289) (lf 6789149491433807593480) (lf 991289) (lf 991289)) (node (lf 70925010313297) (lf 8117504248913009967172) (lf 70925010313297) (lf 70925010313297)) (lf 3293461)) (node (node (lf 1261038683465875464) (lf 9298167932724164952142) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12027736550504451858438) (lf 8707610881700160389140) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040943819) (lf 3244363)) (node (node (lf 1564815) (lf 122608700391460) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 990906273405468708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298276040563618513108) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 123156577386536) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 13959422032) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 990907372917112880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535)) (node (node (lf 720655664502898824) (lf 123159664394326) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816351084699) (lf 8117414143935113560072) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 120959567364166) (lf 942187) (lf 942187)) (lf 3260709)) (node (node (lf 14698111115) (lf 860280996443275272) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 9002839851673342902292) (lf 1646665) (lf 1646665)) (lf 2072813) (lf 3293523)) (node (node (lf 56628003266567) (lf 1004410480183771174) (lf 56628003266567) (lf 56628003266567)) (node (lf 15101206673) (lf 103365233573926) (lf 15101206673) (lf 15101206673)) (lf 16577880279) (lf 7822203192758487072784))))))
set_option maxRecDepth 524288 in
private def p27168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30a382c5050eb632ec6a58bc71b5e329401b801b0236324c08585ad0a2214a465c8dc303de1be4358871d054e0bb46e38c1d04d209fc08e8cb11b761c142168533040a01346e24dcb84fe00dc61d829d1b93038c074807f073632ba6e3cbc70eb632ec6a58daf194a00dc00d811b192616b408585110a5232e46e181ef0df21ac408e8cb11b761e8c21685530a0214c46e2cca9072e0d2a6e1cd89178d36ee37c86ff0d621adc3bb87c1081e173c6db84790c7e190464e8cb508a206c42634daf978e00c43ad8cbb0a2236ec01a8b7d1b5e361a6ddcbc70062352c3ad8cbb0a22006c6d78d8706862df421a811d196136d62a9856e9aab0dec6544d4b9b6a36cc65c8d4b193a2f1c0148b411aaa09ac60e4d559b6a2f1c02a8bfb045a36cc65c8057195214c40208c3b05021c346aa4db38a522f1c0188ca49a97010402a8bfb00ae32a429880171b6a36cc60e8bc70aa6000c3ad8cbb0a22141c11681ef0df21ac4382870b0e3a081c12e8d4b05760bb415c8c929b6736d402a8bfb0a222f1c1168031194a14a465c8db303dd36d66da8dbb178d37063a38dbf8f8e1eda6ddc05517f614446dd4dbd8a222f1c6ddc22d03e136d65e3804100ae32a437c86b10e0a01545fd8531045a08146da8c1d050230ea6dac05719521c0435d874b0a2236cc65c8529194a0e0c19f4db38a0a015c654853100aa2fec37c86b10e0a0104116820504fe09a410382bb0f46014c028875b0a2228e451e8db306fe0e1c6578db50a02154465583bd0302078c07e8db9849e02126dbc6430b9d36d600b8cbb0a0e16b415a8c929b671bec35987ad00ae32a46d8c5310a8d1d6e2888bc71b6236cc6da86fb0eb61acc27d87ad1b12151a6dacbc70a56329401885111b5936ce6d88bc70a563294018852719721444281837f071a0e0c1c88caf19522bd402b8379079632ac2a8875b1b5936c65e3852b194a00c42888db1067e35261bf8d489b632f1c2958ca5006214446d7c74b0d761c046d6c1f11b1308f461d475b8e021aec3a58bc70a56329401885110eb62df46c4833e9b530f041e58ca90a62368e022835c9b1314ac6528cb70a0628e451e837f071a0e0c1c88caf19522bd402b8379006a0f4c00d8d6701fa01fa3adc7010d761d2c37c86b10eb62f1c2958ca5006232dc28885031b4632ac19f837f071a0e0c1c88caf19522bd402b837907820eb40468b41006636226d1c52b194a14146d48da3077936a65e3852b194a00c428883429b4710dc21e8da08efb1df421f84391b4332d42408cb08efb1df43e08d7b0b9e190465a4d9f805a09ac6c08c9d0dfe190c35b87c10b9d362e3038157059d35266a48da31955352665b8d8b1a921d0c358875b0a06022400a838319520de41e083ad0aaa307404d8b410e8e1ad436685110112367c0574d8b805600945a08af51b1636826a4c5110a06022400a8da91976149c65c8cb70aa20e0c6548379078235226d5c75b0d621ed42b74da98a220d0c2168d87087610d45be8cb5196236a42838019085205fc2138503002a004451c8a3d06f211b406c81e3034a04fa6d1cda31b5332a41c18cb69b4f32c46d2c4810851368e281801506f20f2c6d0ccaf071a32da6cfc74b0d761c045e380e3002a00440f882250102367657a80e51875366e1e583789b332f1c6cbc02903e935262b78d49075936565e38089002236545be834b0a5232e42a8852b19761444228844b196a32c4320847b1ade35241d74d958a5232e42958cbb0a22364e0168d811b231bf435a87b71b1f15442b74d8d802a004403f4d8b802a00446c4c0f900fd04e66c38b7d0032004419d833f087600ac65a8b41035e04e26c3c521005e11041a14d858b8218ec15b4d83887204440984d818a4607d26bfc60702ae11ca6bec1c709ca1bc43f187949af711e42408cb10b5604442074d7982621bfc36ec7bd0db935de37e8d758d6a1edc2b74d7380760d326b8c1470bda059430986e70f3e1f320a0c58b0b4504ee2c68292810f0504009813a810b021c00780848aeb135427945718aea13dc2b845a79ace04da2d0c5a10cf6169a6b7c5510ae535b62b380a7077535ae31c83089ad315b427d85469acf046408b81e29ab335643824d658b2e0f6a690c32b052119be0ca81a10172078c08b8d208cdb19b433b866e9a43030c00d8195034234826b1c4db07b51d5e3c987569ac31f443ad4d5f8d621d3a000c0011abb14cc1024d4b800a352a6adc74f1ab31f443d54d578fa21c2a3a8c7510eb935560018d538aa6096a6a8c6b70ef9353e298835c9a9b1acc3d64d4b85de16b415347518d661d4238fc01f16611c1e38387d30e3d35263ad87d10f691c3638682049a8f14ac22a8350851b0cac14647638d761d8a386c7070fa61c326a2c7d10e091c3e3e3870e9a87079405d81b69a8305440aa801a9a7f054c0a7801a9a7b135c06a80d100361064246848b0ac60eea69dc06104411f5639587e30fa934e608d82b48bd301bc03a801a8bc717a428385e29a6f046c69ac5b9056934ce0e581d3037534c60b98177077934be0e681d5037534b61c18391161934ae16082e49a53142c15582229a4f19fc33b82650619349633f867702ea0c2a691c0591a4301740f14d1f80760d42559c039027d2ac65598ab1003e008c5914ab195662afc0148ab095670084013802d1565) (q (ReplayFast.packedGroup 6 0x2e665cc8439086a2e125cccb990882338a700c32b01a604ea672c43919c92f4e0bf8bcf819e078a377c7410ddd2d5e5ab8bcf16aa10cc5e944e9899a13a21a7c037069d37fe6758ba1087a34626fec5890b0e143a3e4c7cb0f9137ee02a8d17806a01f2677cba519de10dc68b4df38b8637ca6fcc173017206d26fbc6a50afe199a6fac4d91a7637a430184749903318c5bb8437190137ce09384269be3133435084e51aea0cd2185c32706151c4e39a8712910f0b7416b88869bdf04742144ded97c237a26f5c01700f937a602a82208847135c26c842297c314f429c869296b718c41854b5797c22d5c2178b5a97c310f421b8be09a971a946a546c78f621e4c3634de785a2054c0414285818e0a12186c327061937960ba81ba9bc7079405f810485270cac1494259811609626f0c28f0b2316542c8850e9bbf022c12e44f387f61ab42794ddd874a0e841e8837c9bb7376c675838b19a9376e1c883851a0137661c8851706812ade55b8ae701ce2cd255bc0e901d62ada468c2d705be23426ebc3270b6a16e41874dd5864e16d42dc83089ba7025412e4dd18bc616dc22c474b8f261d2a36fc7930dbd373e293865f0bc137360c58d870f5a372e3a686e18e6a1b826e4c5090a1618f269dc53f1a750a5634386830d02085c16981db0529371e34d83328cdf02fc05c866f00b2006a6e2c51d067d1df628d877c9b87147c2a9808b1b2e096c6decd570df136ee26d84d906f91c7604a825a82131f4438e4103821207340814db381aa04026d7c12708551ade35b87449b5b009419f4dab80b6037c1be4da9803634fc15682ce9b4f02741dc4da582ee05cc1dc4da189b2350400d817103c5366e39b87158fc61c52375c7d90dd518ae316862b0a1d366604e83ba9b2b18bc25a866a9acb136c06f8d649b1302741de43db85260f6c030837c9af718cc20b848c89cf133419b84e71aeb1cf43cec79f0f39355619386391a97161c3494c9389aa12e42784c1d89ae0c9c31d8692947700f41a647b78b86049c15a41bf8b66143c2fc85e4837b06f40e481be8f5b110408781308eb714640f9474f84561c2e0f886c580da1bec35bc7d30d8904e609c8cb68d6b00e409b43458aa232aa0a4c0f9018504e61a28af5178e090c0a485110d6e14a465c81f10dfa1ad43db81391b1e32aa360c18508f218fc26346b7868a2bd45e382430292144435b81f28d7700e40d681368d6f0d1457a8ca50722052428886b38e021ac635d874b067d188631886928c3b188433c861c8293008c5e3413982720d1457a85110a0a05246528529178e32e412183bb03e21be4358874f0d661adc65746b3868a2bd41c985110df61bf435986b50f5a1edc2a384fb0add1ade6d483cb071632a20a4c1390a0a05241de44658f061f8c371414982921d6c65d870b02720d1457a83910d6e1d0c358874f0672141428183bb1b520e9448e845708c2100c208812b123e119402080451aa911961a2875b197604e457a83910d6e1d0c358874f0782353c0a38a3b08ca1e0c36086e302c505263ad8cbb0e1604e41a28af507221adc3a186b10eee1d3c19c85051476307423c84811af632c42d5840f081205241dd8da9074a124c48e84b10956249c491869909ca1afe3cc86bf0dca058a60ec1390a0a0ef2385c441087610d45be8cb5196204746a546b78a2214141a0843b086a36841de4139868a2bd43ad8cbb0a221adc652839102720d1457a809d1682007c288874b0d761c045e38705848607c235bc34515ea02745a0801f014e30740448019002a1d6c65d85110a0614a45e38cb90486154c0f886f90dfa1ac435a87a30d9a1edc35b8caf0e0a32d43858cb10b5614042988ca9072a366a385c50708863692382c6410ae51ade00f80e7015d0d166498ca50a5232e438286b7192632942948cb90eb632ec38585ab196213fc04480190a22141c6ca8345085211e46d583ae9ad335d43a34c9386721d6c649852c9a97141c21684351b4d1c2e3858c931971352611e81f0992714443ad8cbb0d6e14a46528d4902721d2c35d8701178e36cc6d64139867610b409c477d8c8615ca385c56b0d6e1d6c288852d0e0a15446ca8397195214c42b785010f6a1f443d147058d6e32ac04e8b41014e30742a985111aee366235bc75b197614442828d4b178e36bc6528529006e32e400d870516fa00b4649870b17f614cc6de86f90dfe1ac435b87a30efa1544280470b8eb632ec6a58bc71b5e329401b801b19263624385477d8efa32aa649c5ab0b5a32c40938c928e172f1c3828b7d005a1d6c65d8d4b0a2207cc37c86b10f461c2c37f86b71b5e329401b801b0a5232e42818a3d1ad230742a98dbb19560254280825b0a6209fc6548223072e0dec1a584151afd36ee28885050efb1df41de4d69978e1c145be802d0a2207cc37e86b50f6e1bec35987ad1b5e329401b8d691a962f1c6d78ca50a522d043828b7d005a14440f986fb0d661c5c37c86b10e3a00dc00d810b0a0a30ec13e8dbb053a09fc13482ed05ea0a9c6494dbb806e37226cfc39b00fd35a62948cb90eb632ec2888d9f04d610b464e834b0c860dfc6b447059a961d6c65d8bc71b5e329401b801b021614442828a39147a046c64985ad1b8607bc37c86fb0d621acc38e8717054e0bb46e38c1d04d21c145fd82891b96359c5a080f70342) (ReplayFast.packedGroup 6 0xb6c0a285ef057d3bee0ab84769df317b43084ef7828a3bba77ac1250242078a779c41909893bc61cd803701053ab61cd8eac9ddf1a747344eed83ce12e42774eeb864e05d40f1436581ba162c1b24ee982ea0c32773c6770b493a5e0348e969dcb165c06f83dc9dc70e5c1284ee18346359a76fc17516b51c9e2dc85e4857b05342fa81c70e4e0af276ec0db042a0a4a76dc41108e53b66137830c9daf149c2f042078086081a76ac1db05a53b4e0e082f29da31894327485792a6129442b479b806a01fa3b4c7690f353b3e0b88133036d3b3608d82b09d97055c23a48c78192031c4634de18d323782764c293041608541734ec79c120a4a735c07f0edb005c09b46ef8dde05923b3ce6b0ecd1ba6374876c9d8b1bc43b64ec382f6078a760c6770cf6123c0ea8d628ddf1b94361464d8dde193275fc2611a41379e06f8de69d7b1b4c3a64eb9837a34bc0dd8eb902013aee0f384ee9d7300d40388e989d6f00ec7074e89864e3a2275ac0351afa006a759cd7d00f93ac66ec8e229d5f07540834ead806e0d2a755c11b02793aa62bf85a09d4f141428685e49d3b099474e436586ca0f72752c58d1d471a942d24ea19cca0d0274fc6ad0b491e5635685748f071e0c3ca84e89d3b0aa400d44bb8d4e12ea74dc17102e617a273ac16b1ce93a660b88173003539d618b8e749d2f05140b24e9582e204cc0dc4e938da61eea748c0df02753a3e352857f0b3d3a362c5859e9d1717fc3494e898c6a0c2c743c5bd0d250a0e2c282829d0b353437d4e839a620f7a73cc1751cf13a0602b807e9cff18e4186433586321a6c19a45f3862e17ca73ec6a50afe384a73dc25f0cee19ec18681d50fbd39e612f87df0d060c3273bc16b1ceb189c1794e738d360cd4738c64f1cdf1ea439c4e6d84120b440ed813a9cd71e142344e6989d2386670c81649ccf00ec1a54e658e061d32731c075017a040a730c3330dce059272fcd3f05a1397603d81029cb703341e34e598c76124272bc5a104e2040a72ac57d0a1d1f8e05e80b700351bae2fa814d08d117ce313816b094a1a6426687950f2e1cac37587a905e60bc40c881930c9e19343f1808b0aa616b4087856f0f6a355c08486f704b60a942f985830f45394e01c80c29ca337f42d247df84be3482377c6ef0fbd18a61f085a082df05bc31482f29c9f09a413b4e4d81a6378a725c055043d37866f084e09c9314a41a44e47828e0592722c1e70ae9390e0bb848e9c8314fc1bd4e3f830218ec2474e3d825e064271ace351c771cf43ce84e89c731b5439e4e3781a6348225dc4bb1c5538d635083349c67034c7024e318d420cd4717cd7509c138b60f485748dcf1b9c39e4e2b83ce13c2714c0d304be38162c68d209bcf165c6904c81973232026f0c64f1bb31ea43cb4dcd8e7a1e747034da9828e058a6bec05100a6078a6a5c58b07b9352600a807c8f8714843e14d3d8b1616925e9c3fd0b41221e2c6828e8fcf049c2e182b68fcb1b940b247e38c9a146c327466f807219ba1edc32b07b51f860678d3c8fb30ca46d447d7899a35f23e9c3291bcd1f461958de08e9f008c3a744e58d3a13923e5c5231b6d1f1e26a8e048f83135c5e947bf804a37623dec62d1a951eb616f88868f3f00bc6e6471d8aaa1c723c9c02d1b011e2e01787ac8e8314646a4447f899e11fa378c7410de11cfe3a0873e8e5f1d0439747298e821ca2374c7410dd1071e3cf81c68ddb1e7c376476b8f3e1daa39ac79f0f151b563cf86d48dcf1e7c373400d8e6a0032381c7350e051b4e39a86d28d931cd436447218e6a1c8235cc7930d711b463c986d08eff1e4c3bf404f8f7e013a3b4c7bf0ed11e163e587848f531f643eb472d8fb21cb23d1c7e30f451af63f186bc8f071f8c3c1472b8fc61caa391c7e30e451e9e3de87c08e671ef439947918f8e1e423b9c7c70ee51d7e3e3875e8e631f1c39847198f8e1c62366c7c70d991dc63e987708e2f1f4c38b46f78fa21bda357c7d10d5d1dde3e887768ceb1f9c33a47a58fca19d23d1c7e10ce914063d285008def1e8c28046f58f521402379c7a70a01071e37a81c68de31bdc0e346c38de6071a35ec6f1038d013e361804e801b1af400646b98d720032357c6af0019389e28d81f49c4b00f4228835088fb133c23e446789a2119a234c4d108d10f2626983c8878f134c1e34e23899a1392270c4cd09c1138e26684e289e713542794b5b864e2d6a710c6a1066d374e2aa8dd29b5f170c6d74e1f8a3e365a649c1e7192535ee26b8d7a82770cac09d4d6b864e35aa147c32b051d0f7e26d83de8913135c24443d989b60f621eec4db07b90b3619482cc85a30ca416842d386520b4a187c327061d0c261938308860f0c9c183447789b211da23ac4d908e911ce26c8472859f0ca4167446f89b211ba238c4d908e113c626a84f08923135c248448d89ae1232245c4d70915123e26b848e89df135427744ed89aa13b26bfc4d91afd362e1948d8a9a8f00f46a34e1d8b1a169270dc03300f938663cc86e58f961b92148c21b044214e41484e17805e0d0270ac50b0bc11c963e587249c2716342cf47c38b9a0d043a587c29c231b7c3e14e0f8a520d422bbc5770af6143a706c05500c20e82705c0610a7e0df2704c0db01ae006a703c4cd0d421392702c4b709e1380e5b88c4f03122cf2693c17d1a4d))) (q (q (ReplayFast.packedGroup 6 0x1c0436f874b02620d040ae818506fe270c4c94a159efe2ab24e1c0331ed525d6009801901851f366b48342865b295c018897f1eb601043e6822912ea270c7bf89cf086a16ac0f986ff0f4e0cb24bac0410f9a08a452b803103e61bfc3d389b112ea2852529c437150528560208031045207cc37e8719008208a47bc80e3008214342dc87bf1452284c140829c92eb11047bc85a9065b1734305832c8f9b295c4bf82b90f9a25d24dccf7f137125d64e38f5b1efe00c455289751506024604881f28f9b0104113822506520b8c50a40918b5610e408880410df21c0437f87770dbe1e9c206840f1b0617342e785ed028e189424f816d0d2e184c6b887cd00861cd40e386af012211fa503c4390b5636da4bfc32706523b323dfc327065626aa15cc32706523b344e38a5300620104116875b0e021d2c6c3832706520ae47a989b8857300c4020822d0eb61c043a586df14be0ae419383290656026c134850d05650ae67ad8327065228245098111086e16e409887bf06820ae40c2897f071a004c00c80c301f2281a52fc031008208b43ad8f5b064e0ca452f8f53151d297e0208533064e0ca40888437056616a42dc86f90eee1bdc20785530aaa11e45578f6f14f5294e7ad8a5313520104299822d053e0c9c194832b05623b341598a61021600644df85a90a1a00b421c82690eb6281437c87770dee103c2a9855508f2297c7b78a4c94d70c9c195855d1355291e23d83ae948735dc0f74a378a6228da51fc06d0d8e151a51bc3870a8d25e64bc8025003e26a24bcc987005625e23a8c751075928d6193832b13e928662db850e9403022c0468a05130a293235bc02506821adc03649f584fa09cc2ae82688d631ac43d8432d86522342020c041065a26264c485190a2e27724c4ca5d0a4a27d2196c041065a28024c0c55b1b31244e293865d0bbd0cb619689e890eb0b5c43a432d865a19fc34689130c323d12196c995146a0cb44c08a99006229da4c0c0311eea29ac12183910d650cb62938f75147e26044c48f7b1f22286451b865f065a290a51fc52713263dec7c88a25147e197c1968a46930328d47cb824113013e5e1c18f9580621ace35981f2946b3dd45248a5d1f2a197c5208f97130e3dec50b832d14693e5e29883290486008c1c581f30df635342a4860b11a20b9451a4f9594ba3dd452485271f22261c7c9c02314ed3e4633f83290d1a0cac02a8f7b0446142c30f85e094ef14c4121838b14ed3e3e28685e09f1b003c00b813c9ef709347924981844a3c9411283291ef608f412189809f1714c453bc9b703e5299629889b694c30c9c1948a611ea628aa4d5c09b04d1268e0d98274932f022c05749958d2219fc2cf498d93561d124c2c327065625f62b380a704d101065008f75131a1444295852906560ca4281821d044a088c02a83270a0a00541348507002e0ae44be804115322994193832b04d2282c4f4838b00462a9429889850eb61be46af86f71a9e15542a983c1077629da4c2c5ad146125f64cb89951312264c4be897f130a154c29885ad0dee1be40f7498d934626345004f718aaa0eb24c6c67f06521a344c68f25049a187c4688a38934728044d18f71138e3e2c0ae8a389f1727a454c82430a323dc44e380211eea2994298837f1e8a182c7c4c5491f0f1ecc38181f09ee319fc194868d1a8e186417289138cfe1a3430c832914723dc416b89129f0b004c1a849a380ca3dd41938329065628ec6b9834d001e0044009801d0436088c11285090a1609a415c89a3153229944f489c7141628c402285190116043c3578f838df207ca7c0c50907753dfe19383291ea53df66a887549ef70b8c51f4f79864e0ca415949b78df626ae6a6854693470c9c1958269136e26ac4bc899d13460e2c02283bb0eb60f044d6c6f91abe353a4d3c77f0e01268e4db899b1356269c4d68979133a268c0878045012a1d6c7bbc6b90e013dd6194832b1ee714fc03082229ee328e4552860f15313dbe2ad8d889edb0e5c1a74f6b80fe3da600a80c29ecf023438086d101650d6e298835a9ecb12046c44f6380ae0dea7b0c08d01653d7e193832b0aba383c00882689ebb14ac2278d1e9eb70c9c19481270b860ae27acc03706993d5e7a380ae9eab12042634f538b720aca7a8c31311b93d3e04580b29e9b006409e4f4b8c7e179a7a4c2ef0aa6377a7a3c6cd0df93d1619482e49e8706bc5594f418b6e19742f34f3f8a523caa79ec1b503123cee419831510753ce633183249e6f182c172435f871614c4022835e9e6b14ac1a74f338cfe1a3430f4f31823a04f2797c1f50b9a3cb63d386fe9e5700dc1a84f298b6e37ba793c32905c53c96194832b1e47015410d479587ea1e52790c3f91a95235618a88d48e471c8c39b4f1f80620cec78ece6503e13c6e28583791e33107c23b4f178d52167a743c5c11d0d3c56313864e9d7f006c7048ebe9e2700b40f64f118a5635ca787cd210526098c106850e9e1b07a41ff87949e1719e4344859e9e1317b40a384689e0f060431d848c81a3033c068801a9e0b12e4781c6ab1c5538e671c83369e0318141694eff8d422f261f484e888cf051c2f68466847f08fc5e04ad5892e253a3d0c7a115aa2f2411d8c3e95ab09241218bb08f432b9c57b823d15a91ca627482bf0e521e8277ecd4108e93bde16d8ef6857f) (ReplayFast.packedGroup 6 0xa428c83430a321d3438189928f1314944c9472f802200640c281368e4b135c26d8da68b5f3d7426a81d103b2135c6a385ae8d83198425f447d809a14d41ae429f8b561b046c140478b5a1b84290878b021e173c2e6816d053e0a9c152849f08fa0c5c0a287890f1a1c9439786f1057e011c73b49ef828e1a6435f8e22939b1a1433e84d509ae12fc26081b30ccd0ea62a8847b075125ee22485ea90bb136426d885c90c723c441b849911dd217602b839706ed1f7632e84d509ae114c25f47db8a5238923e6c39b1eb11f2e22585828f4b135c26d80a70ace0efa39ac5b9056d1cb626b84db07720edc008850506a1192e737864a8e23136426b8dae8e1f00c478e83428deb0b4c17246c19c22173a141c0cd050519d6191866a8c430dfc26c84db153a26441c8838b14b629a41bb8375001e140c1a645f18cba114c2f1458389b2135c2c145eb8b6e108a2d7c1b50981160e08e84248a03135c26d847f8ab60eda23cc05706ed118e2f681470d3e0b7c19b873b0dca1e143e48165081f11a41c58612881b218c24b885c86b318ec0c0830c85e3154428e87cc853f16bc31382a683ff018472041c787e60f720c3c6a90c3d04563528620819709242a3404f806e2b6402789ef0d82045451481870b5610b401b80111c3e1be43bb840f08f20ef40658b12830f007408a89ef0a461b042168a29142a16ac3c986f90e021bfc3bb86df0f4e103c2068d830b9e17342678147030e062c34b86250bda193c3ed87dd0f0a1cd4234847f011a1ae402481c6829701341024115807a00dc08a404f806e00f4027811582222b2a027c6c113de013c2d58347085a00dc01e801d001e045455f8ac90a4602340a586f903e9052e284854f0eee1bdc357840d08c60d6452b411593de1b0450889cd1422148c01b804f0a9e16ac216801d0f021bd420681150a620d643c986f90d5e023458a4115868e003c284846306f600dc5864113811a291a065c51b1b25013e286854f0b560d1c2168037007a0074009800f0ab6159c065804f157e2b7456881110a36022c2808a60809f032c14f801d007a00dc21685670ab6153c2d58523009e07d408881130df21bfc4bd8acd1582355c37b87a70f96370c6ef85cf0b9a160c31386970bd61e9439682f0819700dc01e8a11009e04540888ac4809f10b4291800f003a00dc1a385ab0ab6159c0fa86ff0f4e17342e786970a9e1be437b87770a12103c20684cf08c618941bd870f15c617c40458dc30d5e160c0a580cb03fe0d6402786748e1f2b94588808b06b21aba280c5090a9e1c44387877f0d721404206846306b20dec56b4a619bbe0bb415b4a5f89fe103a367c1310dba1b3a52bc37b158d1b063608a2894a71aa430c86890b3928962018493144928a601b803d15951b064f786c11421289624489f988f624fa360c01d13f21b0401b818b16391b0600e87930a4610e42d581110d8128560c48d7903e9284e2ad83ba942300dc56c46c18df21c0437f87770dbe1e9c2078d830d82173a504c509043d27e66c186dd0dfe1e4a4fbc567077927be01b8b2093c7023405749d9897e05dc26449d3897e13244e8c1770921273e0c28f60939b1c0c3c949bd8a620e2c6d149bb811a15441d642078a66081a4dcc24904862cb22a4c531071615224d7c2c1056926963038efa933b141428183cb06f200541dd499b86ea0df402b83a4932700c40fa473183ea0c6c39886fc92ff09940be83068573045415382b903e91c26102829d0e321c224bbc22703e11df62408dee8e7f01044178a0a8e0f27a452b87070a4a00c4216877c8e0f1cfc52b44f98a4616b40f982a50573042437c420385721be40f984f909ea0a9438382028573351408482b88e7f1cfc4f4897713610cd619a86bd0e6d25de3e78977087a271a4bbc7cf138e2a4c220897f0a4a00c44bb81f30df2355c55281b30082198450f82810e3a294c7aa8a6e92ef01041138977145125fe1358a0a92e704544b94977864e06cc330832492e716c4207473f8e7e291245bc5270bcd1cfe39f89b083f70104193832b03fa07ec37a86af0a9e0224134473f93d2024439f8a56905f0a0450f47cf8a4a1efe018877d83ea1c043a583428e7f23ac518873f0efa10dc220843d105e149401887cf153e07d437e8dbf0f7d20be5358a13141228442938f408f7f15443df47cf9416261453747bf941615cc31f87bf0a0a14342f38aa48efb149401889bd14d61efc4e6854f0a0a14340fa86fd1b7e1df42b98f4b139d1cfe177832711ad1c8639f87ce8adb0a9c39086f4811f1a7c19b4047811e011c00644fd88f6103a15cc20309fa0a92048c091057226747ad89dd064e0ca419582b11d9a0acc00c89bb0a1a16e413489f913a220bc45b8325036609c42b689ef0c8227da45bc9f913ba26ec31f856d84e227dc2a988b70f7215b245bc74b1b0d20be193850d065609a44e889e313ba26ec21b804113b220bc14089d2905f0c9c19588b71166117c18a8313117612f4417432d9a8a081215cc091057214844ee42b981220c9c1948f5313f1024614f80910a4a148c5304091857225fc52b832d12ee26e452b897f05720cb44bb899b1eb626bc21b8973006216ac4c981f301221bfc3d382df0b99264e0208227134925de7ad8041138e2a3450a8977044e28924bbc437022225dc01881f30122)) (q (ReplayFast.packedGroup 6 0xb414f42a58b5a0a920f0c69d0f06119a0e8c3831c2d032e4b081d103b2135c26d83bf12f6032c4da8a870202009c09581e1036e2a5c0c582bd075229cc1dc80890166214c42683570d950ea623d8852857b136442840cb877e00ec2958351019614644f640cb877e14ac4b08f5d152e1c94539897b150e11ec1d48a810f9a2644788837f057a1ec437980cb14450ea626b84db075d0af61df897b150e11544e58111085a3d7454b872514e611ec2958a0312c2135c26d877f0ec613f43b0840b09fe0af455183a915020ebe1e1893487531c9453987cd1322011401086b9012a09bc50742bd94661c94539847b0996135c1d483af07860f140498a810f9a26440ae82bd147a0b0448744fd822213f21dfc9610de6253c52d85170e5a04044e587dd0b061acc4da89ed15462a1c51980310b620efc37b8743067d0efe2a78551077e29ca359c72d139625844a78a5b140634dc160851713da28f401882410d651e4e2db842a8e5b296c0968961129e145c01783410e8a3534379854713da08f451147058b7226ba357c5b90bc117ae0168d7903e5109607c8400884714642a3440d881a217a089c47b14be044a1a7c7931b7a1c72096c12d069e296c2208aa8869f0d3c21689da869f04b421b8a5a825b10b41a785070a56108c09689fb0872279a096c961069e10b428384230a56268429489cd025a00dc396834b0736146453989b515022a8c1e187051b1d0d3e3478425085a0d3c1cd867d006e383c2ce4425885a258426c84d70bd6347c0968f85084904b6096898b087207844cc412d82562ac4216872d13da01141218519025a07cc37c86af14e602344da49a193422aac21c8a8a934310fc2198a908eaf1d5c38045eb885a26842f58a97087e2aa24d0ca9708662a1a0a4c033013605222b6c1af098100162b686f7000a3e0a4c1c24d1bd11f764e58101153a1a140ec84d70b06260c4f389a11ede351c3ee89e113be27cc28b842f06761d0c3bb876113ae291c1388ed88eb3136426d84788d931b243ac49bb885e27e24c1c983153a14644dd8f9514b5160e22685829377351c4e549839396040454e823d045a090c4da89fd044a25cc4c180f91bf525ce347867d0b4925962948d7292c7146411e8546877f135c26d809d077d253e1c18a5a90bb04044da474f888a17aa379c5330a6225822e6c019026d101e021874e82030404280894e82032a7426a84d70202272c42e85190052258c37987410e021b4420385cd14f2273c26047cb830a02ca2e6ca9d0a3200a43a085cd14e5101e380874b0b96114422984068de704044e5885d12c61f2c51345cd8aa202342e586f3085a114422985cc92c700a454e851912c61d34381876492c71f6c2e587dd080d218608d81368e8300a43a0485d8202272c42e802b10c2253e347867d0b3d21763e5885d154511f61e1847c90c31f6c52d485d8202272c3ed89df13c2040454e88610a2a023442e48619396040454e868f0cfa167c3ed87dd14fa298c046851710bb15fc26a84d7097e1314216818506863af405945438a861d123e5c67d0d1e15ac2cf45cd8df21c043a5834314aa298c2e685ab0ded1c163da8d6113751bce26a84d70e021bf43688dbf016615cc261c1850c7e130a360c3911b5908162998043046e0812345c5190e0919d628b833f0c1b0e3454045cb888e160a2d7c6a11b9a0cda203ca5b15522a1c21a834283c3135426b844f0d8216ba080c9cb0cea2a5c2e58a7302021f2c33e868b0c32135c543847b129d040654b86750b9629cc3e58a9d09b2135c2038aa90c1a2a1c23d86f30202251c0f084e88203135c26d893507860f8c53481011241078616a87990dca36a2080c0ab03c2074426b885d072a2644540810101ce206a379c4d509ae2532203caa90c1e28f21abc40706ae1aba35bc1130ec61bca2e6c4d909b614cc29889ff1c16292a2e5ca5b0d1619d433e8619152e2a7428b802b0b9a0d0c3a1874d1abe1b4c3818aa90b96183c51e86b713da08b43ad46b794e602340158a9d09b2136c5018e0b0d6e0e841268dfb01c602ba35bc961140629cc4308991137a0f0c54086b70492288a35bc0450706145c26a84db0802038c35b496189b2136c5018e0b14d1218601a824d0f1b015404145cd88762aa22e5caa90056145c342867d09aa135c21d83430e921e9c2e6845712c2258c24b84990b96259443085a90b5a16ac3348321145228ba2e6c43b0a2e136426b811d085616a42e64713807a383a33ac7131396351c54b86750d0a1e344b989db8bd62a1a4b9c42f14491e362f580ab0d0a13540e881d909ae295423d8a25129a1284251895110a60c8c0dd46758bd602ac5368a75149e10bc33a8a7909aa07440ec84d7127e250424b8499128a1e3442746758bd629b453a8a4f085e1a1433e84d509ae15ac49f8941092e12644a28675109d1e3632f81ba8ecb14646cb47138e26272a3b0c47b12e5150e6a685428e272a5c54e842d08aa11343c68a0f14e6155450e8a5508f6044c3b287610e2635444b98a2d13b6291a50ec5550a2e00ac1a187430e9a3584381811313ce1d0450e4a478b7228a608d82b693b70bb46ef478d889a11542168a9d0f1a277c4f989e713c2145c015834308f602343a1874d0eee1b4c4b989d70b72046c15b82f513b628460c780b28f1b2a74216845514b6) (ReplayFast.packedGroup 6 0x51c14388c88e2f2ac416a81f704fa0c4413b8d6d04ae16047aa8f6b0a221c5c14e88f314f61a7c19987370e2a0a1c06688f68e2f1c6c38b86d10df607c459889e317b53dae188834d002209a418f8a7b11ce23cc53d869f06661cec3c2846911fe103c483446990ca11a442d4f55959229ec4914ed98b723b627a5cd0519ba342c4dd8d0c9bbb377429b83a09e8309e418582689e5317741df4f218abe0eea78ec099012e078a4efc9df0fe93c6e01e844b06a13c66007801101c13c3e02d83789d5f07247574efb8abe3662773c45908c216dc2f04ed99c2e11724d2c2e5049a26940ab8e1705a53aee0e58eba8fab1f5478a4e77892e23ba3ebc49902da1f5a734c4b31ced078655587990f921a0c34481e11cd23be2768c99b07391dae344824b1b16055c3c18e1708ed1da632f85e687c71dac39e435587c60d5427487691cb53b2e20e85c49d930f9c2744ec387c229ea2f6c3fb0b41103e0a385ed0d3e0c646e38e610e761e143e4840e83230ccc39d873d0dca1bb40c84467839611ca232c46508cd3af616782cd02a6087a083c1db020d3aee0ed81049cf339e41694e69880639a275cc41308e53ac62378449074139e60e9830e832306440b14ddf86c2377a205c593081539be0ab8e6f134939de20b897a9cdf170c1694e698b8e1712036c02500d9390670583a29c5f11cc237815506f1388e0ab82d31afe385e2e1850e9c2300cc0414e0f86fa017c1694def996e08f45e34a8d951a1d0a557caaf047a089c6084bab975634726f6c6610bc5184e2f686129bbf104c2374ddb8a1e27ce2098d7e848b27cc12287a09b9b03840f14dc3981a0a046134db7924e0f8c49d43c79a1e33741c18cf8829b03340a683c69b53051c7304da78a4e18626d1ceb11e29366e1f188988beb0b7c53d43c786aa17d41e34ae1847a089c5704d978d3239a26c9c60f1a1d2a465488a6104a135e611d8be4975708f45f34761849208c411d8baa8e471d8439182509ae3149c2d048c191860f9c4604d6f880216826b4c019002e03826acc15705a5277e26e89de8d930194128435f8412093a036c04506be1b240364767839212321e3c767078d2a3e0bc8a8f0615354e0a384691a6f11940b24d2d894a0c6453e4cfd85ca093a234c14708d133ee3508e2f14451ca634e872888d30d542f6846899eb09441048ce185ca0952564cddb159133667378ed088f70d5423d46c7808a1b1c6d84cd39ace0562600c6a11cd12cb609181e296431a847304b1b8296300258ac18102f210a2362c0230d160e2c02286c496271eac6a2814a9623055c1684b0f9aae276a0f9c03103e50cb619686f89617005c03f414b8a6a052a582c2b506152b1e0918ac6932f00a45828996961300a40588b059e8e07c20e0c02d03e106460e081909607049c22c40db86f2036c1464af785be2492572c1790bd108be123822f17552b8e34f8e6095bf2b8c57b823315bd2b8e124823117f92b7601b807e95b706041874ad780c2087a567cacf04662b6a102c533040a2b466ac8546857f1a7c15f4acd8ed213a2564cb1f1a5a2c1a563c2f7056d2b1633d86890c3d2b060748b30957f004400a8082955f2f941198ba8955b015402982d295571a742744a9187a21c8e0308378857f0afc3918332951f047c0f146bf8d7e13a2546cd570e392a2e0ed80fe94fb381c6ba8a2294f71a8471d8a228d8f1b1c0364a799dea10aa53bc67b0d12186253ac61905d502d61e68d6c816302d400180b0815f02240574a738392075407f4a6d823e0ad2531c1e50369298602b8378800314cc1c685470f561ec46a2874b00020cfa4c6c98d067d290e08782a487b736ac1ed47e183aa1f822d8c51f14850ae62d882b894bf16447874a578d063b9a52ac0db1d9127362ff89cc9423022c5084a1580522852527cf251bd91cb6091872c949700a40f841d18a2e074208ac32702290d0e0158342946f144c51b4a478a3a35ba517c5131b1d28b618e8e7889cb133427249fd8a4a27f2125c15304951a2e011868a840f08dc10341c78b16071a513c5ff1e31289635387c694471a841994a1d889a3ca24ffc0d51e410d961f9836493fb00c419f49f98392075408246c18a2e1b023dfc525087a1efa14fc439053d27ce3d08239048e2b6a4efc89907ce22824edc08b1aa5273e24083bc939b350400d836908e926f624a8e06935f079475c49a18c0e3b2a4c5c4b3131526662578eba931710444bdc177091911ee67f8cfd08f633d242fc6890d0617146fe481580be0dda3eec1d3039606da3c8c01702a23c6a3c1c53706f11dfe348868909b2055423a877b80b6078a1f2c77b103a0f9449b477b87d20f8c40a424b841e0b4211fc245049608fa1e4c0cd0b0a0f223b1c7630ef6039c0758b3a8ef72aec0748aea8ec731d458b80e516910a1614c832f1b360a123b0c77f0ec21dec1c587628ec31dfc3b08b05070e2c223bfc7830ef61dfc3b147838ec22c0a3bfc77b0726334a3b1c76319c11dee1c78391070a33ea3b1c393071233623b0c76116360e0c5854761871a0e04587472d83b2075c392ce87056d1ae626d80d503c518ae29f862a8d671e443bd458389462e7a27ec3131071139e2b380a7096a0ef222ac5890445102e2c7850e878b1a8427343bf8cf61a0c33243af8d4618621abc4d71d850af634e8ef8853f)))) (q (q (q (ReplayFast.packedGroup 6 0x2d9a503c44117d50a7e291829e8a37146c5034be98a4a2fa275cc5ff1d7139be3038e6e9cb7161472d47918bfe1e4276fc51f149539a63198e689623181c5884ad78a7e2b5a513c151144d0c861908ede9f9b30fc618838318651f4e3e987ac84532fd41148bc08fa71f4c16880331d750f461e887829f9708b45f64b7b85ba2dea7e4c013002e020a7e3c8290626222a7e2c55f076d3f0e666838d19793ef602b8782932f2f746068b49184e343c28c822d132d3dc65de8c85045a2fca750c5291eb139960b286e7065d36ce02a8ca696ef074c24643f787ee2ddc21d8b6887ef10fc21e8c6283d307a41fb8db295cf32dc1198bfa8a7314e410e47618ec23ef2570cae7187e08dc5f64191825e0642567c0951ee11d863b08ae1159d2fae3c4852500623a825bfc52117d52dee16f88a296f32de45bf843516f533c63c48e6513f92fa628e851717d132ce28c851f0a4a33c2653c539043d328e6518441086e32ca651cca70872328a577cc8908822dba569caef04822b4a7e0c5ab0b9d3efe6338aeb071632127decaeb190a08dc5f94fbb95d62ef41218c848eff0dd43c18b9b1f7612143bf4fbb8f062e6c00b84288f8700bc22087c2934b170c4d24fb998ce316c1c18c8497371a2429b8e2f09f92e1e5cd8435170d3ede59d8c85177a30547dac519132d3ece62d8bbd1f2b14947ca44f9821e13e24ddcc8318b631bc4dd8c7c9c7738ec7104fb198763ebe642860f1911160e09785829c6b1a8471a4ccf999e183c6664fad824e11727d5c25f02ea0c741864b2d8d0605e4596830e9f533b6c2624a8b82f62a2a384c5350e113e9e20b84c89f4b149c3574d9586463652716c6910d1e15841348e2d013e078a258c4b10cc93e8e24884be967f0c8c13e48c185322302579cb3f01ca2bca7d0c4ab091d3e7e14c88ba9c7b129c71e47d58faa39d27cdc4af1c853dae14c88b8918b032406388c49ed300cc0614ef987f613b2036c06d1bbf0a6445a4dc384aa0b1c1284d93888634ac42f4cfd813609d23f5c31506321faa390c7211df12c866578d931a2101b60368806873f3adc1cf46498f52192235ac9750d692696093842892e30f9440948ff806601fa46ac80f06321fa2432c6891bbe102a42dc11d08ad103e323831a83c32f746e18c271a0a2e541a78d10824b003c7b4406d9e1a1a2403681e1081e01d40928de31f3a033c6fe85e9055a3dac125476b91aa249a092c06d03c221940a1859900ca049418883230ed61f9616f88f28ed72b8c3f2873b164225c2207c07b00de162c3c188d105ca04e47ac8f9111bd0786786806d19fa23cc4d282df00f6162c2c4858700de1e0c7ce876b00ca07842d0857f11ce216c7cd840f11fd07867ce8f5900ca16842bf81e11dde0f1c0a388e2934b23cc16f89a4979f0e0c6d8486581fa166407a80f90d221a3c0f1886504fa0bec71649a580da03f42cc80f511e601944328125062226940a18ae2934b1a4434781e305f62f3a3b5c689134a1daa7cec57d0b41354e1888ec2824b09f405b80f701e20492432c0f90b3209da42dc85b1aa621927cdc95f1aa625aa7cccb5900522caa67ec06d00de115467e4f97862209f27c8cca9196e0e0c65249719b8e25c27c2c0f90b413e0e6578ca5070232a2384c04d0e11368e2528da2965b1a44347811f16593dee13280a8979f1a4434788c91c5a2f3a572c17d15c93de60f480d507ee04127b5c24d1eab0b94731cd3f05a53906167824d05a538b605188c8962f00c40168b848deb093437a4a8f824617a2497cd7f05c9049609285e890af1a7c19941258d221a0c3478275151e2322036c06d024a15f42cc81031cc6041c05b88570d1211cc6fe841f1399215e128858b1c81212e79d8d2d1ea11c8e42b895680db049403681638b32040a036c125017e038c112867b1eaa38b42c585890afe15f46b9825504a21c8c16a81631a56239c4258dfd00da07866db8d2d106d01b634e8b171a1e337467c81e100d9212e4978d2d10953d562cc8124980b17943324b0d8a6e0df2548c2c104a12a2e248848f08321322385c0230e1525b64b68a8b07260e1c5864a8b963e0e24680496d962e33e41c58d0e92d323a447388e5892e23924aecccd197a0e4457e48c98ac209a23ecc0a900351c6e58b8cdd0722343a38bc1e5017e03fa376c019056d13f629b837488f7072c5454469802a003c1078d3f00c5058e0308782824b16847868163017a2f4c2c385890b1603ec079825504a22a4423d8f11024a0d2a0c9ccff1a320e2c58e41258d1202f405b8efd05aa02fc05586910d1e0b94163820f03c61f8c0b4812502f2359c134845b04ea124c1888a7d11ce23cc34f83330e761cf43c286ed032611a223dc58b17a60f842c48a9102c603cc07d80b704a2095416a8f0d17a6161c348868f05ca0b1c10781e30fc605e4134827506223d52125c24b0fb1041e0e58106850f13f446d41c58a6630120b1c58b0b122f4c0e280ff1e1e033c0ed810307fe0f84539858701c6058c13b827d063a09a20b1c68908ea162c2c3822502c5071608183ff07c229cc5e985870b12162c07182250d12072c0f28a9108ea058e128825505aa07dc13e831104ee35b412b86830b021c5c095808714f6239c564844b08a212440b1895d12d211ec4b6416394f61a7c199873b0e6e1b9438a8163038a) (ReplayFast.packedGroup 6 0x16d42db897a8efb060431d830a8c9b0c643264779873a3cac1d147758a4e1672326c4a70c9a38f23b7c52b06911d7e29389e48ebb28f42db85b303ba11ca20ec41d08e51726285836d0b911d561f08d3c8ea7256425590108d67162c1ec463382f6006a2e6c0110b99172620583d907ba0ecc0ed85759ffe143a257c1d507ae1242233c5750bf6119a254ce710665000e0018a9a88ef3d64081441783b611da204cd911c3d0fbe0c08e58876318cc31b850e86b7162c6b1433b8a4610c43228fc083d302941de404f81aa378a001c00303d2134c26683eb0ede357c0278a6683d30e1c5334003954e000c0f4833b14b20d6c54a84a915090d6e19d86b306b60dfc1c9901a86b71acc55384d3099a2a1471289c908721de4204409d80760274061433b867607a452c86b3076226cc1ad8a950886347a1adcaa7000607a452c803b0d66134c266835b0f1e1dc41f5837f06990ec6553800303d2296435984d3099a0ec44c78f6d085a110c54a90150f1e1dc44e283ee87630e4c3ba89ea86b7267c80a433b83d229643598f1a83d30e3476489ea809f0e1c1ad4003a03a000c550804f03d23adc4d941e9954e1acc0f48443085a0cec4d98a851ae610241cb8781134e263a0f4c42d0d662a9c0f480371eb20e5c4d98a6706b61d543a98d510ebe1024542841704de28341d88a711ede027420c900c882f0f8426984cf082e24d20f4c6b3154e0f844d9898f1ae60e8c0f4844b0ef907a621689c11509013e80e8003009e1acc55380371eb20d441cb842d03d212bc54a84430677299c19d8a84895f1acc26984cf09a213341f0849308b6105c49a8947129a219480084ee882f134c26884cd082e10444a4893309de102c80041e98d6600dc1a8842d03d22a9a027d01d00062a84553804f0e2610b40f4c44b201e1024542404fa03a000c550804f154e27c40f4842d131e2a544f584430d161d7454241e9a03a000c550804f13e239240558aa70ce6134c26784d1099a17244a48933128e07a454a8819095e12b4074885112960c6473945c989a6133c2668361126e24c449a8a95095a24ec2e48db1127127c63598aa709a613441f084930efa39244cf893d1fce24c24cfc43f13911df626984cf09a2133422d877d133e2524499894709da0d8c20b8ec113cb156c287499f89a6133c1b0841112691df626784d10ef9013e3598aa7099e13441f083a3069a0d2451d842d009e267c249877d08b5013e02789c188121e044d3ca2113d5267e26784d1099a247c4918921082212ac544475d934e102219dc35b1efa1022001d01d14b22a84553800314e2156c3ae80310056145426984cd133e0fac3b88745067627c421a8f6513c91d76553851509a613344e040038a2a134c26689c109a6133c26680030eba0eaa1d8c4d3099e02542aa83b0a03b1acc1bf838d0726296480dcf59131d1dd626984cd07d61dd4510c7030d151d761f587710eb91ace51086b29fd31aa47f44db18d563fa2510c5290c5127f602b839701051df648f841112411ace52c8aa70d6614443be8a9508760cec3a2877109a613341f549f193fa0cec21d89f0938b03a4510477d8d66144426984cd0efa00ac4e0cdb1067d1df655386b30a221df421a84091aa21d2419d477d954e1acc4d984d3099a406c28884d3099a1df46d8833a8efb134c26683eb0a0e141428884d3099e1dbc3b88d610e8a0cfc00183ab0efa27047b289c48efb10b421d8a95150a1df4538501b9b62361a80ac4cf099a4052204c4cf09a216ac20446b394b20e3454d44a9899e13442d5843109521acc20444a9899e133432084310951406604e801aa02f026c00d50158c8212a21adc4d309a20d6a809c11d0035404635684eca01f134c26687798ef21dc41f5500d86ca006a764c4d3099a3b2212cc2ef05020962805c42f0f9d25de292897692e325c449183e7123540262e885d70815401e19485fd0d2539562bc8e54a00b16347bb49f7814e27da801c3f901a604ec7b8c0611ee140060e683dc9a47348c1114f718a7e0de2557caaf1ee13ffe30184749ffb3a1c15948e191d23fec4704f2f8a463cba7fdc5c911e53fce6b68ff307753fe62df85bb0d253fde2ff86930b7e11da7fac52906993fce06b8d209fe3110c7244ec993fa36c63b983ea9ab7204c033888c8ee71dcc3a34a3d8b6a16cc34947218d3e1c8419b45679b1218e42b3830c947328f451c81e29a9f1cec39e87850f3a3c247648db11ab6353a7f7c5f90bee143a373c2dd0dcd3fb62c68feb8afe3c5a7f4c5fb0c313a7e14d8e399c7203ba710c3f50b163a7a373c067053605943738e209fcf0d841d14fe5876a0f7a7f1c6a30cc93f8616f8e20875f17441d74fdf808227a41168a989fbb17ec23a4fcb8842124211acaeb190a0e4462d42299f9608a41208235174d13f61ba84fd1fb714ec3494c058a0a14343168c049c13006c704805505252ff6113823917f91e4e230879308b13f667a38f4e9faf3f5c1ec4f0f95de316a5b8c50b1e1d0fde1fb8c5d191e11045b84fcb987e3f2c5d84fd786f6016c6b14c7f98ba31fc21b8b709fab00f41a5466d8ac60eda2ecc5d9097a19b27e9c6830cee167a2d1c6830cee168a7e8c2eb059d032e0658a9c8aeb1aac2ba4f778d521692115c22b00863ddc0f64a3f808a144c1248531071628fa7e7c18b031e)) (q (ReplayFast.packedGroup 6 0x9664f481fd1462291411380310a4a002c54f83390c7e197411889b10e0e09bc0fa8a0b0dfe0bbc39982b906362a0c0c2811d089a2aca118ca9313d2089c01885250d0e075c0fa900b0f7e1c0454189c70da22874508848f130a282a113caa513d207f4518800b153e0104193832b044e08c44d8826f141609c452282ef054508c60058a9f064e1f3c21d8a9304b208c452242598f9e10d4541811d085a07f4518803100162a7c193832b1b021be43808d570da20964505855d04d2004404487cb027d09660208259143d08c60d88f38844f27a40fe8a310a4a002c54f833900820c9c4e387070882043c3cf8a15152629143318325030a287c11385ea83fb3d6c5418f7f154a16ac21a83390062077419381df039e075c1948ecd138e117446782d7046228e2005c3270652002c55281fd1ea628c20fec1fd13d10a8e41788b283fb07f46ab86f90a3a264a0fec9e9054a02ac1518a0b0a3a0ce4018870703ea1bfc39981fd030a06b40d78a4515260bbc20741fd8546282c28e803103ea1bf46df82a501560ce4383800b154a15cc31f81fd148a0bbc32382b91ba62a4c5418a6f09022872204cf491aae1be470f42a5936200ac1518a0b0a3a15ac152818504f2010419383250c7e15cc50f87b505022c3a152c0411e9e1b2c6ab882f13b50a8e195832712fa29bc2a8804113d2287c11385b083fb0c9c192400b864e0cac4f482a3148a002c505897d04d629bc20489b0801727a401889a7085a11044e3843b152610d4541811d1eb628c42d6851d0082154c0fa86f91aae042437b81fd054a002c417825a83fb01040fe89db13510a8e4f48031134e10d45418f5b146216b42e3851d0ad6010434383270cfe0cac18886431c4e199c37c86fd021236fc5238a6f130a282c2a982ef05461bdc0fe88bc93533d0c4d849a78f9e27a24cfc0cb1479266626c8e8a931f16344c4c6a50b3d261e23089cf08b925e60ab86071b160b4c10482ea92b705ec20c848a92b314ac1a8494b86420c2c31a85e6928f00d4809493397c610fc5f3493185d60b42481c5030a16179a151c5ad05de0a8a432c5fd0c3d102628f840890a3328c5bc484f8a12143415b8ebc909b23ac7fd88f48f8f14640f747958d1236cc168478f8ab60ef23aaccd303c51d4e5e8851716fd1cbe01481f51e8e02b2396c5170a42347238ecca5196210dc5be471985ba22a2386c50306f51b9e6bf8d3a8da7268456b8b108d870cac356858d0d251a7635482e10c3d13be2fe82ce89a33a640da429d9bfa167a118c4391e6e3cba115c027031202ca101c51f1aee3b7a0a5c9e30da61eec2b74091932a08c450b83270656024434e855d04de09a44d489dd0052010411381ed0e021bec3688d4d02961cbc4ee802906560c9c34e897d149a02340208227015a038c07289871b1a0dfc52e8989040314cc2a3414b86560c9c34e897d149a02344df8189053202b2048c9dd04620c9c1958091140a25f42ae826f149a09a44d4808d135200a400c8a170082089c1158a2b029607b410186f900123514100422b864e0ca4158414b9352285c193832b11660104113802903da1be46a2814b14920a841158987053a038c0748d8d0732294214ec7010da20c4c056409186220c9c195825704e602ac0488a2b05de22ca118ca17008229041368a050d3a0a744c38043046209c44d4897909de277214eca17148209b434e8a050082297411982711352277450080290e82134437c87010dfa01346ab86d10e32292438e8a4d0afe26a45008a1704da1a741938325053a061405680e914a20e641e58d8d14250a76071829c89a32814020869d044e1342353c3f91ac51a76020828114091a3e7c288fe8c2700d409e42bd8e7a1e7477f873b0f921e1437282df0d3a3c240a38613057a1b9c0b28515008a353a339c3030e5905362c2814c8ae7154c2b946719f9e2c940c68b368c9b213c4a284a5128118ce7498f4e8a93039451f442589aa136c21244fb8d1e19f47fa859e89ef00ec06144ef8116134626884f709ea13b6386825a89a307c419686f909f6355c12d44ad8a32090c3458e850a910cb619681f082c3072c268888d0d2a1a84450869b114a1f1c44d8671028612ec2788f0d0f2a20a425687f51132227c064816d0d8604bc03486e502c1134635084f3114112be2ed85d30a1d0ece19585950d25070e0f280bf0375000e1d984d3099e24d41f084af0766000c2e3867309a6070c33884ed0c9a13bc0e486a70c66134420887548d4f12bc1d980030b8e19cc26981c30ce21a9a277c64d00060f8425784ed0766171c33984d3038619c427786a789561d52326c3e10766134c2578999109913461f084af09da0ecc00185c70ce6134c0e1867109a2256c326875289db1a9c25684ec8eab24ec32689308c67123433b84ec8bbf05fc31945c980664062266cdfd1eed12be1d984d3099a24da1d9c00307c235c41f0875510a2240c2e4878f0cf619dc00185df082212bc1d9850e8bbf1aa435285de90a32194428490390ca133c266890290cb1ab43aa478f8eaa1ab4266878f099e25323c7c8650eaa19dc00185b70f1e12340e9867909a21334239894890cb1d541f08677000616dc3c7848d039213ba3c7c4cd0f1e12ac478485189a213344a444af87b212bc6b1478f8eaa000c32d86a90bc5105e20b83dc8f03) (ReplayFast.packedGroup 6 0x8060458aaf114500061cc839701162abc11c87f5000209fc19f400186fe0cec2c88519040203a45a380011665080619d8b4919ba145c01586b10401152678e8dcc87b71fc419fc29910d908e63e5808b155e08e412ccf0d114108e60458aaf114620bc0458aaf01e20e646f1857f0afa15e418d805700ca0d4c16f82b904b234b411c88ac84b320ac11cc4390fc507ee1b381278c0e388a045c39915ae3a9402b81271bf620bc12c853f1b760e641cb833f15ae16342d286a905d61ab429f837f1caa15f42bc85971b560f6c3ef898703f6022c73484930472220443f882510ee17cc703423984721524652433f87322b5c2c685a50d521ab402b812700fa00cc6fd882f04b214fc6dd83970bc60cfc2cb8e0b07b6379c0fd826d037a12042b9889b0bc621345d547ef8a4e1fae2db85e68ae72e645a88d11175615ca2cbcd3b1afe2b5c2c685a50d5214fc2cb459195822f7212cc057024e09622c1c32504e50d5e2c8850f0aba348219fc1271bf62b5c4178399072e0dfc2c685a50d4a20cc1e08de7117609b4264833f06ae1fac2c18f3a8fd72d140748cc48b0706240c68b4c867f0cfc3f582871046160c3f748bb95ae20bc419825f1bcd20ce56b8d3b0a7e0974705859792f2170c72a4357972a03a4595412780ae01dc03d8ad7024e163475f4127873201ec56b83571d76015c7ba853f1b7634ec41781270b2e09746b288330ebe18042dc8a3d059e185c17548339c3a395433c8677055a17122cbc82f00f62b5c1cc85971aca015c00c853f0462108472a4597905e14fc705841f883e3952093c07b15ae20bc41986890cf60a2c2cb825d1c16049c21c82470a4e29d21abc07b1a762b5c02b87e3029e0d5a45ac5fd0d46187a41dc93316b120ce2ab855d1c6d1f5634c84a50fa920be1cc85a086af015c29f8dbb0032034c03d832b073203dc1ab8ef50462359412e47b59d223c843da47ff83e23a142a647fd8a0a3e3a3e5c0571c351f1614f87bf824e35fa3dacd6d051d1e7e3558e448ee7054415147418b6e10a239fccb317d22f5c2898bd48e6717442eb850e87db3a446b6433f968a331465e8ccd07da145c3b9833e8def14ec2fd837c867f00ac19f46e792c63a143a046df80ae00cc80b425b8502154c6ae800704b50cee19d8d0e8d970a5c14d87fe8d4f1324262866989021172331cef30991197654584c484f7143413d45e186ce376a2d8c29b052e1ff22b9c0e90fe9152665b8bc7047a3e5228dc0d5019e0eea21cc36702a210e227fc517000110e6239841f0a1d103e01584098a2e14cc4c64405847a2ff21b7c58d00d90806687820118190d0e67e827c867703a45a7431b8cf21a242d242ef8a4a3c7a123cad71a76379c6c58e0a8473091c11c8be48573051c69b8f08854f162c58642a581aa162c35342a38bf611ca150c3fd20090a7e3038d5884f7098c3e8425d8dce382a12cc01100f908c61de81fb141108ae00f8548844f158c24383bc83fb0f2c7b841fb93ee379c1dc41f9933a0f2c1a6800f00223e041bc41f584120a4a09fc58b06de0f72059c0110066393a048c2430d89022e6e885e0800b19fc34880050b3d002e2278dec800b0cac45a8005148a09b439f40058016024400289c7011602cc0c4818d13623d7454940b381660c44343867f027e07be2bf866a827f02cc0458005138e0c440058091064e0cac7ae865d13622a7c01389e904f6387c4be870114de1b447b040b3811600144e383110016024419381cf03ae02cc7ae813e816700144e38311064e073c0eb8a930372063479d408b800a271c193832906562a944f4802d0a46022c0fa86f90dfe1c0c3d381ef153e190c28d88dd11a622ec5418f5b1462043c2d682ef016507be00289c7154a27a40168523011607bc0fa87010dbe002c0488eb703f21914549844315060c646c141f994d6282c020832b105e22ea045c9e9000a271c552831100160244343867f0c7e19a4333852903f2347c0458443150507e634383110cfe199c334863f13d200144e38aa50016024419381cf03ae26c40da818910660a7c5418f5b088628c47af82ef141507be00289c706220c9c0e781d7027f3cf44d8400593d2002c0488d4706221a1c33f8aa5000a2a4c334864511e900160058091000a2a0c225811d154a148c19383291d9a28c42d683110d0e19fc19587db1e862a7c33389b10c8623740148d810812234c45d82a10df21c0c059c1fb14150016552832706523b3451883110016024402081dd0d0e19fc346832b080611cc0598a930fb6114454f86670c86237447e890106261014002883b120a25f44e840b38a460c442498645067619a446988bb0f8a07e438181ee811716ac21c8523005a173c79681f4800b291450582ef0016024402087db153e09ec28f85531eba2a9454c8fdf0b5a14cc002400b80162a7c04580b304e226c2059c00b153e022c1368a0b044e197c4f4803100820c9c1928185143e3f644bb408b844e27a40fe8a31006214940058a9f064e0cac5228259046207d438086d10e96022c505855d04d200440448019068610b411580b3138e061409f408b83ea1be40848d5701160bbc12e82b91ba613fc5418a6f054e16dc2228481021610a212cc25913d207f45188a4500162a7c11385270062149419c89b10e0e09bc50582ef05722a0c2db844d0bcd))) (q (q (ReplayFast.packedGroup 6 0x1940f78a9709aa136426b84030e9e172c3888aa9139628cc017844103a216b43a1874d0e921f0c08487a70c1e011c5218ef7028a259c2328164884b2a04212885d09f600bc310806509aa135c4ea89d71552110429087430e9a1d2408486e10f4e130c5438711146616b40238a430f863bdc49544c389f61104017812b067207bc54b84d509ae100c6c18fc108ba130a4ebc4fb03de2a5c3a78a8713da10dc5f549d589f614944f6497389f607bc54b84d509ae13042168bea927313ec11682ee884b109431043e79272207c1f3895289f7296c4b98621006e0e6c27d49919c3e00a47ab46218c4226444f68a9d0de6090c3458519136d1db6007876c8eef00d443041139ac21ddc08949cf806a04da431c02f0262372c19e45ab8b5616b44f3871113ad1a161bb85408cfb08cc11689d483df124c43189cf0d0a19f40f7486390c60c8c4e749e58afe19924eec821092e206a4edcad512ad25364528497113d24fe49f894d12aa126c4a0493f927e128424a8950927f251424b893e8d7f051c35f449f90a625544a6849f10a9214e4ed8859092e214a4edc499094a25424e7c4d509ae26ce4d988f490c7135426b88628bef17e42fb86891caa3c5a364c2bf028a07dc36488b093933e7472849c7862a29f24e2c0111a9127060198eb2937f2b5c4d049b39cee23c24d8c58b07e616924d4c1451cc91da629387688ef71064099845880bf017c3bd49a7830218ec7838df30615267e1f98140933b175c2e8829c9327037400d49859fde20b24bcc0c1017235024bbc6610b6e2c545ad497195ae35947b842fd85fa0c924b7c6890cf6186a2a6c4ab09e2072c76d454b864606f227ac54d09ea152a499c5371fb524b620d85b9025124160a38c00920316fc241842a83b3075c0ec48dd8d360cea45dc5071175208e01a882291a701044cf475d89b21d72258c62f09610f961f28970919f0ff4801489b82f2226a09fc0dd027d07d62c681f48d871354361417b82f63f2a1d7c5f7075d07e61ca81f88007000c53f4047899e011a3bfc5370efd22f634c8da29177142c76c424b8c02092a458c2df15c50afe16b82be81ab03546b148af8d5a324a456c0c90d731a7c71c460781aa0ca40ab86071c821ae45478099020922ae3508e9e914f20b430e85fd05c5226e154830e913316642cd8a3c909324b4424849f12551e562c687949117149428b8bc0910b17e42a04877839a075406081b690e3127425384a312dd19c63388e0290df162c7bb486d9686331c0c58b8082bb057457548338ba6176c52f45218a420d02417c6a91c2520b6354861890571a8471d47978d52186a19ac16d066918462fe82d08bdf17bc16c861086770cec6ec8e0683231a7c16f81908b0b0dbc2cf43558b0a0d52324c6490f2d07660ec86929047114c09e41f38a4a07ca183c175060d1f4e1e38381071a3402387c5250e1d10763e9841c87df13141f783248faf1a643eb47d9979608ec57e469d8bfa1a722b7c51d0ade37046d6422f973233b45d184371a2908a611782288fab06c422e47cb862e3c523d1c5fd030d1d660e981cb0371165e6898ce9086a346a15cc6ad1df108c6281850b053905a67338fd5036d02062cb88a0800300040b487cb00ae02047b8853f1a760ae40ab8abf0eb239543d1823105491f4e18c8f3a883b3d4479d4231883a08c23acc00101023dc42b987a28dc7129c42a408180021d640b4808b0f963a44700805706f21b8c0e681db110e097c3e986ad010200d401981d51ade1a94356888704be095c2b5826d036a2abc44588a5105222847e387d48fa714ec19585a50d26384c2bf84011b9213c424184728f9707fc74884788f47000404246e39d221e0c14946bd9f521322358c52706ad05a60008169010916461e58a128aaf0a6443744e58d5a38aa12cc25903690cfe15c82d084b305d44fa416982d2000427282590aae1a841a9833e8aaf366c44642598aae00040b4825909ca2b5c04583f90afe013c2d286790b22165a2f9cd2d104d165e4148d2d1149164616a87d28aaf00040b482590aae15ce1fc85a08aaf015c708827d06222b5c23c82eb16221eb41ffcec30b410ae629d86071ec505a600080571f922afc708825915ae01941a9855709ca0ae423c837905d6140c2858b1102d20ffc3568e5082d31eb445788a7110a1a7c26980cd0b0a17bc0a281651cc21b8c18886bd0f4627d40b4862316090ae67bc88af07f20b7c0278ea9057220b445888ab06320bac5718b11028a22122abc86d09cb096456b82eb045d05f60be8f7a880b3374688844117290cfe44c8871159a396a19dc3151e290b6e2528de0845f10141178ae68547120c31e425980ae000412c83d107f203e402b800106f2142c35484790dee2b5c3ac8fc9030e3c9c34982e3053e0adc18082f904e5096600086a90b4a022e2c58fbc800320bc1cc808b00021aa42d2858b00ae1a2433d8557158a2c3430c852703f60b8a11cc36714320a8a100c5570ab21a4a000c82f0afe20bc2be800101162abc12c820101162abc4528005073208e40008ebb13f201dc0458aaf05b6124c25084a5092e226c414889f03ca135c3f081e285b70e6411c800113f201dc0458aaf105e015c032835309ca1e6437287851e12227416d88830f8a034419d42db828a0b6c0b2433b83f61f142ad855d0fb1) (ReplayFast.packedGroup 6 0x180c4fd47d5898a1f5425f4161828605847304697914a228c44e86971b512a760a388b0953716346d94a99966a30fc6188229081e2fb254bc92512463bdc48548839146220c77b88a0952b0c9c08048698e66199a24ac49510d1081e11b853315a2081a3ebc0310a6608b43eb47518f1a2a5204ac555012a0f0c3a8847c952b2afc498cd3f126116be2d788f095271aa430c868d0d5218647f4868109952a3e14f8f7113412a2647985f510fd1b165d98c5115d2090c3624a87976631441218ae8950b240422e4a838d4a199a467cf73119e4012362cbb318a22ba43628c46950332141c68c5a94ff1ccc53b4a7992222524461814d126d212642988488af71a942bd8e5092af254c6cb895694eb145c2898c6094e301d40378e9b01523682537c02f16a529ae18d82ce94d307d41724a6791e63bbc4784a5d9056248a52dc601059d289e76a813a939b180416945698ad2143a21cc9cd0872289a52ccfa70989294600281088c730c3c31ac6350c71293e26a84d708b9280e4a3870707d51efe3df8d8a83a30c9c08481d1140529367f78618949332dc1c68ca4948f3a6c0db4a4595ca35040804a438c762b6a520c2010c7928660028a18947f149c2b685e689ff0a0427f4a3d89aa3b5a4eac58713a9264600a89909473135c2134a33839e077c07f460982da04dc3b686089463214c4614609803203822f2c4d50bca140c3044a2b8cfa086a510c1e5036d287e01d85050699287634082f905a5286e07d80f3020128663008108942f1a0417c82ce90c7005443145f3912e17cc4494a1595922232508ca7b1125283e1718ac4941b163419586a91fde0422505c0010739282621e8620888318842208cee940b1564501c6350a1d218e007886293332664301850e9403129441b49fb86ce15024f8c0e9168127b61d083a507e6382a4f5c6ad07f6169231cc6390a1d27a61d88eca93cf110421f8ce88c0b169c1bc46018c0a180428749e1832e13f24ebc5df091d27562578a7693971a8c30a83b30e65158e2b181089383185430b8108936b15742874991803205624c6c8d31b9d25ce04f80e092df17a406880a892cf350440a46c7804a145c363438987122c044b78afa8713259c66183891991259e4b3896f870e0e4c57c4967871633024b0cac51e2d253e6678c9c927329cc531492b92562d0a499c96f1e2d24ae07480e515f50b2e0fb8041086a0b2c100850e9133382c1d0422184423a6469f810090c7005c704485d83aa06e60e681b8901306a40ce8100822b045460e84be8ff712bc1a847eb82b204023f0c24d1c951f5e28b898c8f87140c11147bd85823dca3d3c6a9158a16923d2c23f04451e2e0c3861d0a4e3fba323c6410c8e31523b8c52b08921faa3aac809025e1fa23a7c5df091904160e781df02091d361d884888daf0c944fa42fb84ee0bec13e46cf8a4607022a8cf0712f9080e2a8820283171fec14b87f2816304440c480270d9e02c2089c1110316009c08986d702611d2604689908e8f1f9c71f8dae8e8711243b747258b4211de4b2852908ed1c461fc81408de7053c09446ef89661f820bfc01902fe361424846e1955635d47f046938b363aea33ec05d00b2040233ac1d51b4a34c42c783dc8cdf3c040a7842a8a4311043c58dcb0a410546239815102791886310866f173a10ec5c1466f885e10c45c54621970e2e92307cad71ee60b846c5460d87760ee42b1848c8b9f0a2c46445cb82023a640b645bb889a1fba02fc6890a7603541bc4007800e017a2d6c0071d6516ae00389c08b4f001c499456d800e22622a4c0071ff9140600385488403001c10044fd800e1d521d9c007076513ee0038ff689b7001c39244d9800e3c7226bc0071ff113560038a3c8997001c27e44c3800e348a232c007200d04560038114886b001c7434425800e3b82201c0071dd50fae0038ef486bb001c75a433d800e3a22122c0071af9090600387bc847f001c5f041ef800e293a0f1c0070cdd07460038d5482db001c2d3412d800e359a084c0070d25040600381e281970b5411f824515a5012e0038ff914f1012600381950b4d011e003805f06f1002628585bb05a639047254007800e040400489b5085a001c0f78a9709aa135c2b689ca8013002454e89ed09f6011c1f0860d127225841a982ef044a280c310803306720e743c6400990ba001e54e80070a021e9402383e109f600bc33a87471b7e145c5518db5141d001e19e816d153a074433e804707c213ec0178a9d0cea1d143b887490f4e1d0c6b08d5f0a2e1bcc0848961019604b41e189fb06ba16ac0038009009601242e783ab10c61f5c1f5416d808e0f8427d802f153a19d43a18d611abe1bcc0e88109048208b44b0812d07860d740038009009601241d5886302da188403284cb0ddd0cf64f08a9d008e0f8427d802f0cea1d146a686f30212258c50d41d183a2042427d802f067a361c21b81ef152e2aa43a78a8683a31d146a6810909f62a7437985170a8d042627d80470c42136426d837f070211e4534404789b61364310804706fe11e427d833914d2253c54e404789f618842128a81073229a454e8047150e074421b8109019624e44f6410982122aa20e8c1ef152e272c08089b513da06bc4b9410989f610d428b81d10e9a1d2437087a70985011e212862115022a741cc8a6909f6)) (q (ReplayFast.packedGroup 6 0x1bbc25981351a8502d617282e3049a380403786991e1a028c16a857507c20fe407e80f502b209dc78b80b502be109453c892282bf255403283111c5a050c34d8e6082b3001435482e30bee186412680a300de15d41fc80fd01ea1664353832502b216ec095826d1c02019434c8f0d05aa05944f0814314e211bc1d3835311ee22e40af86e907911a9e2be85f70d521a6460e81d108fe2214212847882b3028c171806f0aea03f418e8a47000a16642bc80f501fa0fe435485f70c323c34084856d0c7a12cc0ac45758d521a647868a5710de04143928605070e239a269c3b10b89033647b88b911b6134c0668e5b02d63b12051c0a30a3715fc41882e489c7178c4968ed6884b01d4193817d14890cee26e833a87d72b2426e84c510a62c746748cff0d8e34621e3c3fd07463dcc12843559a8211ca19dc4c510a606ee68c8be319fe024458e40a385ca0b8c05181bb1f0a1aa405f85f70c323c5c2c38231095e192426e84c90aea2c720ddc0a3017a02dc05f82e30d5210942fb861909ba0b542be826f037609440fb88cf00823bf419d8dd506b20f1c2f384c507fa03cc07d8ff502da0faa19dc0a30af20b8c16a81bb04a2233c4ff8d990bee02f405b8efd03ee01041378e33017e1aa430c814507c215b472a821310460d543f1414593fe15ac26e8a571d5e0e8c39283c70ba616dc2648649092205120ddc26f1c6615e42b580bd016e02fc05586a90bee186426e807b00de03e407b80f11d4217a44378f7714ae0f1c5968a030f2236642e98aa50cba0d540a2c33b1e95028e212827d05c61a6435484250bee186426e85790afa028c0818a3308f6058c1f083f90ada27042f386230376307427184c510a6051428d84fa828b0b8c2b586a90bee18642e384e105aa05142bacd1901c609445f188cf012233fa271c1e51272114c6f241bb8146058c17186a9084a17dc30c8a33138215f4081856d0bce29cc2bc82d50c7a06ec35485f70c3215f40818a330ada179c2168e550d32094410689f500223fd442587ce8377079425981ba814715f41718699084a17dc354824d00de01d475082730d4e0fe407a80fd0b32028c193826503a22b9408089670a81028e21282e304e6093403786991d421a9c1fc8d6d0b3203f407a83e11c0201942be85790d5217dc30c82d513ea006405185750eba39542a080051332040431e814308da122c2498e1909c5208e20e8cfa8aeb00142ba47c1959a208c53146a784e61a6435485f70c3213744378a57020a27e41e386051ada174c2db8387092212fc0e1864915a91a661fe8e5c8ad337f42b44425884a09c418882d507fd109621282e4890b121403a846108ba1a9c331896e890f192453e4425884a0b54243451b9ee20942243cd530205109616a82e30a3603f407a83e10d5217dc2438f17132a08c42c383110c3212bc67d80750926192452384250279121e16a82e3049a146c2cc85f701fa03d41fc86a90c32121c34c832715ca040234cc06f00f600140b2448784da166407e80f507f201d403d80650622050c0e981dd021215b472a854112ce02a43368c1d090e0c94523812b14461cec372815e8a371684136807b1eee022c2c485871d7627e4082886f00ea01bc35489c90ad61c9452b831b0d520c4426e8619070e12bc3f78dd7064a07946f187c10a3612fc7a58db712421a64511849719b120fe2bf88318d4a08c42cf858714fd0d56249885312b6192219dcdb70d320cec6968845106220fc1aa8842950b028c134444199de110467286208c9313743244917860209ca1f5c45907d61e4a3ccca8508c109e619288c904f11b5e0e886d68ed31324241845c8d0b11ec71682768c93193425084a310b105962bc857d1fde1aa4084861909aa1da472a863d1db61a120a2c4e30f321b940b28145028e245a270c6990c9213823e0c7c115492c161048e0092671a944ca8f0b046224cc1208732871732dc65481391f220e2c3e68af4870332bc6548ca5178e0e047ca470985021c22580c0fd01ea04024ccc999021113f635284fc8fd71aa411844fd800a2bf20acc06f00ea3a6408086a9116e18647f486810fd6056427e83eb1f46291a57fc18d0bd519ae352866a83df1a0430081ee95fb3fbc526865102112bee33e821e84772c745f1823b19051f3e5e587cf19792be662d87cf17792b8e11282ea8493092411e8ad881ff0be426d40bb83ca02ec0798d2e817703fc08080bb1d3126de0bb89b695b7120c25f4a838c622a0a520c1151bc926fe341866a936f075c0ec817514810cc634f83308ecb2b5c19f422d996e2f1c5a08bfb0a321d94299822d136d20567838df3148508fe020823e86eb205456b8f0106e91dbe257876e853f26fc14f4ad5981e34645f187d719d12b4e6098c4b17de311c04a8c4887870f0c6244ad1912e224c2528826959b06ec0de80351d312b062ef848a95672f3457f824319a1044e21981129557074c0548d3e9553055c40a82c711092a9e1948d3f0036040409182d28fd7156c3f54aa58036284c0bd47eb94261fac4c8c99102012a8e78684c48fd7177c0f447d38d520c6c26685270c350f1e35483c6890b118422e819f090a13122bac2450fd50f1e18d8da70999032e06587a0870f0f1c3e98cd5070e33aa27dc4fb0ae92a860178b2293fb00dc4fe4a9f8c0615024fdc50f113b) (ReplayFast.packedGroup 6 0xf842be869905aa2c14128821105923dc40e882cb1fea004419589f4871722c44ab438580e22a44051438181460b542d083e104fa0cae188824a85972b2446f424b94f623c2051c071014615e42be82cb017a02dc1258e550c02084472f42cb80e2028c1658075160a093c1088e550496033c2be85790c021a64750806f0afe08941c28ebb14d6378c69485b906561e5c1528f710fca0e021c2c0710146093c1088e550afa15e43008699044a0ca41fc856d1ee21e5c3f28574859715f42bc810308f6058c300859b14b60b4410882ca8147028c7c280a300e202f405b8d3f065216841298f0b1436083c167834582461f8a09ccca915ea01141a240a380e21a7412a8bd301c615cc13b8d6d01463d643f28138861309dc6b680a38fca052a038c0a3061209540384309861215fc7c2807100de0c242bf8bd30d4a0f1c05188d1070a0894709859f0a720dbc045845517da30fc6188b351f9a103a1c2cea906110d1665c8ca515ea2f1c654851f070a1c2a0a5c14b068a32e2195c97d0b050c2603880a306560c247c2825484572bd46548cb9168232dc1158c3a86130cac2b980a3078e038c1c5858d06123fcc4688cab178e32e43a48b408d8f3a6c57283248a731f343e1824e87170f1c051807106562f4c2d088d1049e3dcc1c588de865701c405183c70afa14e41958e330b1a034c1308a5f04de095434c80751c123d6446886c70b3603f42b684d7025a214452788ea8d8f14e4719826f00e20f1c051857d04aa1a644688f590be514e62be807101460f1c29c80bf016e093c12a8f7300f63d6407c85e913fe295c4c0865d15160e1c42488d1196914e603880a304aa01c41e388d10a7215f434c8f59085a01c40518225049e3dcc7c88bc705de3292325c38b178e2fac65245f3994a32dc657838d11bd15d665d8b41071632dc5e38ca90a2a00a47c54539878e028c2f188d10a37213465d44fb8afe24ca203c5f7030d01c603883c70f5901c6038857f0d4a028c709859f0a72101c7c284a910f5101e038857f01461a942cf8ea91c26101c18884fb07c214f227dc5390a35101e2bf827c8793048c080430d95a233ec449428790960a1a184c2631c650abe4f18e931b1d052e6528b41197232ac28e802b029508b600284d4820b214c67d4071820a0f1c2038071017e028c1e44071817e38a405180e31f0a03e4791827104de295c1848229061a048c3f1807100ae259411687ad0d8e3e0c27d422d86361aa430d8dd50fa50416082827d080e0c740828f0b045a028c0c383c8820b0abc0828575045a040c1fc82731ada028c0718cb7178e2d046558519011a1cbc0c283c88aeb041411680a3080e0c741e4c0cb079113ee4138319112d08b6051822d055e3c2c0c387ac855f04143d6422d880e38a479180a304520f1c116827d063a0f22116c3c7080e38a4791822d080e13ec1398265014638a4791822914ae27e418582af1d42038c2ba85f2855f0c6c2be8e291e46028c038807700360abc72a8dfd0a8227f432544fb8146101c7148f2304521c941fe84fb11191c96203831d014638a479182290e4a3a842f9c5f3149232ba392c407014638a4791837f0c960e5c384cb41195230ec65b8bc70a621b9a377c6a91fde0742212c5790f15101e05180e3078e109405f86ef064a1eb4065887f083a2f146508af10a32024464c8d3b17f2101c1c98a7a8ddf109405f83c70146038c7c2827104de38cc7918229083a1eb4363cc1b17f230bc38480011931109621280a302060f841e387ad01c6032c374841d0aeb0614363442581460f1c3d684250b420f845e9806504fa1bbc1148d3b0ae91bbe18886e98f5a14f653d887e884b028c29e832508491a9e479841d129d14f60c280a301c61a9c36382291e462a6c6f4878d1c663934285853d006a09b42cd89b714c51b1e5a08cb7178e146458446a780ca0f1c05183fd00e20c6c75d8de31c9a086c067822913ea0c44325839708ea1a5a325c37f14162a622bac3e107162a5a28dcae7187513ee61d8001071508b6051822d02721f32254cadf15c1109620e8c9c87931eb4040422d81461eb461d822d00023e421e3c0a312c204162bc80a30f15033642a831912a902d648388db062a1a6c25440a38a360b8c05180b505ca033408286a90bee18645e98f111e1a0f22082c0a305c602d417280cd1e1a09bc1288e33119e0f1c4b283a6819b3c3403d8f8501f225947bb892301160e1a05ac0b504fa0b9435482e30bee1864066847b1466040c2ba86991e1a028c2bc857d02c615b472a892307c209447b8820d09f629e2066c2e3016a0b942ba86a90bee186434c8f0d01460934037807504e609f4700855d1d4205342128923020a0f8407e80f50b321a9c002856d1caa22141a981010286033441c410594ae041430283868aeb0fe4437442584fa15f40f284d10f8204cc08d8019129627d20a6cae5150902d61718f0d014602d41388bd31f0a15cc17282511ee23c2c3548f17046218642c3876f074d02d617280b505c61a6478680a30d5205347858f17046218642c3876f0793094446783a79592248a0a6c2e30d5202d408183f907c211ec519869906223c3405182d50ad615e42be826d02c638cc12888cf0bee29347ee81090b8e188c491815f1232257c465814d12d5057e34d864b1b8d056618e87170c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1207dcc470786312a03ac075016e02f4048804f00e203ec2bc857d1a7e0bac52d40fb80ea02dc05e8091009e01c478582eb010734fc167407581f615e4038808308f602442be807514b5050e6bc8b1e81f70244041847b00e23c2c03a82ce81e7124424784430991020e048804f00e203cc04140d197962d1466686e71899020e0a18091009e01c407d83f901a215fc2bc857d0b36166414f8375053e18045568083006a3a847e482eb02c505ee182827282c71804194810914b6058c3ee816716f637bc61d4163920228f4117814b91e60b7c32540d180e2024407d83f9009e3c2c13b8aad1ada3bc406841438122013c038814301e70ff407941438b1a38040388217009e0ca43c68035006e03ec0a1859b1caa15b426b845d045e23aa0a1c0710122013c07d83e100ca3c2c13e8e1306221a945bd838b02863f4207dc0710122013c079cebb05d629aa068c0e316f60bac0a5409182c6085404880d10d5201c419480f3016e02f469f80fb020205ec09185fd0e6a186210ac09101a21aa42cf8e13042a09f4125868503ca20c4192421582c60ff406886a90122013c709859f0b0e2afc0c1c277049609a20bdc2f705fe09d209cc4331412339a068c0910ae601c4027807501223c2c0bd80b7017a34fc19485a114360b4409187e3042a04e406882748273048c17f884f150903460bd80911f0a01d406580bf017a21840388bd3016e34fc78582d11ee20ca42d08a1b0246013c07182f7158e1f9c19287350306141c35284b1069a04e411780d082f7058c1fe83e100ea02440bd80711e1611ec1688f71009e08aa125c27705ea09f2115c22b05ba09f41888a8882f701c4027809100ea058c1fe8f0b01c605ec02a8ef1061105ee55f8e5f006e0c220b1c0910b41034616f88a8814708643f1409180e20ca42bc80d10d52028c05b80bd1a7e15f43008163012203420b1c599143619cc08440d180e20ca405180b7017a34fc2be85790c02013c17582d101a202fc2bf80cb02cd034607b80f100aa0d1408040a381460fe42c58f77009e028c4ff83f90206000475d89f9054a15f403885790c020bac1688a5715ae14fc6f38e1713ee1234249887b05ba16ba051c57901461e2c068414d842e04ea069cabf13e9034606880a30afa01c42bc86010afe013c19480d307fa166c2cc8435021239541e3816308f60b4410b814c82c73f24139830109b5034e06880a30afa01c42bc8601009e3aec08182d10f2a0154139816300ee3a740bd8ebf01a6085c156835682f7392c134850b0dd9059e5bd808082c715f403885790c02028c75d82d108ee3dc40b340d1814615f403885790c02013c194826d1c6603440818a7308f6058c06583fd0b360b4421a810915ae285c02785790afe22341928ac902b23922068c26d1c66028c2be80710af2180402780d107fa3aec1688e4b0a5e05ea0bfcda9129105ee1bf8b7b196e2d0461d86e7178d03460278abf1426028c2be80710af218043a880351d4209b4719857f0652034419282ab05f237f408486930b361d942f9838702cb0b7443c40d19f920c743f382b70a16170445d8e4b13a212fc3ee82d0814701c403a857d0af2180405183fd099a16e441640a3814601c403a86a9058238042be85790afe0ca40688163086a11941e3814d922e1f9c31e817f13e90346354804f00e22afc13989f506020aac6fe8464814701c403a857d0afe028c1fe84cd02060aac1568077064a03446f140a380e201d435482c3058215fc19480a302c6119417c80ff002e0592051c0750d52013c03883291f92028c2cc80ff08c9028e03a80918d5215f426685a50b7229da03ac2eb009f01c405182e1009e01d41fc82a5012215cc7ce80bd016e34fc2bc8f6f0c020b4c7208211041e3abc72a83b10fc6108424686f30be21712048c14d0ae501d6038804f017a02dc69f80a300ea01ec1fe8bd31f3a0c6c2bc814d05a6084472a83a30872382a03ac0750d4a01c405182e10496013c0bd8f85160a0ca4048407580e2092c027817b1f0a02f405b80751a7e02fc582832901c616847858a1b05a6083c7b887e30bbe09d40bc833b150a287c1d3424b82f601c4051804f05c234ac7c2825082f701c402780bd016e34fc05f80a3044a038c2bf85790afa26044b28601029a2a3c72082d30422083c0ff8e550fc62b2449183eb076205ea0a6c57d0af2180405b80bd05c234ac12880f701e201bc5534075809e09c42b980a3009e09c47c28bd300e20b84582832900ea1a940a68091951e2f4c0718fd30b3e132c0368c67177a32140488aea829b013c1388f85070901d6038804f017e09c47c2826b064a3f4c128889b041e1f8a027c07101460b8416a83810af215f41958065049a1804027840f05a60f840a18a66809f013c1958071160a0e042bc80a304e6053434c8ea100ea01bc19482c31d3a2c043f3897d1afe0a9423c8167870e237a027c69907020cac7508075014615fc03882e105aa0c44136816707f2013c20788611f4a121424388f082cf0c4419580a300e20b540b3840f07c2092a207cebb063639020b3c07106520cac05182c3070215fc3638b0105c23e9413683110d323a84126806505aa038c4cb88f11b6e29f42508a2309261cec372816702562884230864c878f284c23f80191b090cae1c081030b3601c4051816307f2) (q (ReplayFast.packedGroup 6 0x16b213dcb67188a315413d8c2a888304b409e443f858e172a1aec00506b904e62208621087e04e223dc6ab10c911de10b8884881f14647c4423d847a0bba1dbc427076d0f3609e800502590ee6415887e873f21d420742b39e4e0ee41e6839e8247048c08f8a950565114e2628792888b2ecc1778c4488730dfc05144338cd21182213c55f0ac510861fb848119010cee19d802f00562c92207c87d120a21fa1fec5191f0d0fe608e89ce87d7046c7d643db84960ada1e3c5650ac227021e1c46505c50ee679389c08523185c148438380620e0a0c4ccc7169606245cb43818f6a0e021d7c3af0aed0e7e79083bb077218dc4e0438b884e08ba1c2c02b15410e0e014802d164d0e064fb877d12f90dd62178d1486af322462d843b19050d163518afc86772ce40138b68866b32646508383192d0cae76e8ebe862f37241024305842e0c12186c943153a24f2089cc39166a30d461e811316c90c260098dea860b0a2435842db907633c405e4163809e00040b18f0b010a0e6c1bf82db0d521fac30f8e130fc203c40b042db809e0214168c00116f60bac1cd82a186fe07be5e38ca5187637bc7ca4163809e021400081ef07f60e64032855d02c61e2c15082e2854b20dc46b88f5062e0b6a150c55d0f160b541f082a482c707bc02789c504da28d42bf80010b32166c51e81ef04da0bac02789c5146a00042cc859b010a0e6c1fd839907c2019415081631bf60c120b1c1ef04da0bac027808500020e641cd859b0b32271451a82a10f5a0dfc1688162860b08a444142d18f5a02141cc82d0854315f42bf855d1342180408482a1020e10d416642a1809e1804150805500fa004c3cc82ff96f6146a150cdfb05410bd61608435020d0b9e533814711d90b3e7cc8027166107be13b81ef0af21e2c16782e285bb145c2a1834085b720dc47882db11e90b3e027800103de02142bc878b05aa0fec1cc83e100ca0a964d088ed120a23c2148c615040212ba0f7c1ef155e21ea0f7c04f010a00041cd839906fe01940fb8dfb1e4a2a6c02a807d002609cc13b85790b3615f40f78109059e0a440ed8df505ce1eb4152898d05a337bc2ba42cf8b3604242bf859b13420bac18881f7054a2dec6f78696854b26340b18faf0f323c3c38c42a1938a00d44984297839606d20f7c67903dd0a1e2c489d484f700bc29040098b86002213cc44512ed08fe34f85ee847712cc3bd42398a0a09ea115c39b1d41085603c8073003508160fb823e83f708e47ee41e5899e0cd20c5c5530add06060fd89a082f708dc102416396ca30c45d88a07188505866428bbd18b61f5c5f9415993be22820a9cb7b187505160d4819d0b55041e2be8e551bfa1502000c5a10afa15e4027808500021aa426685a50a16162c54d89d50ef227f44cd81fb141d04166338c1518ea31bc04a8bf280030bac000410391ea235c47888bd106d000602789c5000200dc03e805100aa04ec18d804f1cbe1e9c3d680f11875000602780850f4e2dec1ce8001187503c62d883da81a7038408040cf8172006a05ecce919da10fc5c240bb976e2ee45d38bbb012a2eb205bc033024a01f2051cc5b16de2ef45038c8880ef1b2c03b409188ba1184259842a8103013c04240778fee0a6443940758536062a038c70f19b9013e7868075107e01c403a85fd0d520244027810501020ff415085a50b1201dc081810705a6275456b839e80ef01d4354808107fa169403885fd0122013c556807702a62a6c05b80f701e22a9a040c10500e201d42fe8091009e0ca407180d3028a0f841fc8599010202fc05e80b704e2259404182d51a7e0b4c50d8f71014610740b18ac90619028e03880750bfa024405b80bd1a7e0b4c2be857902f2028c377408180ea1aa40388105028a166423280d30af217f41948a7302c2142c040815901a6020438b80cf03ca01c403a85fd012211ec1698161042e086408281450b321aa41948939017627d452084530c3105660ac8a3f0c31020603880750bfa0244069847b05a605141fc8f7109de0b5435481050b320f8402780e3030202040bd88a0810301d403885fd0d52041404880d308f613bc16a80e3009e05141f083f90b320b4c7b88161042e06044918325183a2a8c0408fbf04760a5c518418194f60a1c60e833a82f703340b14161828a01c403a85fd0d520604082414581a604142bc807100ea17f404886a9009e11dc52b85a51cae38740818eaf020e162c18580bf1b3213bc169897105aa0e9c30c8fdd0289034e082807100ea17f404886a9009e0ca45568e1102a60fe42cc846502c20854115850b01a62aa458040d3955a38444db82fd02f6034a115c071009e024403a81050bfa2ab470881530d52060619481811ca90856038804f012201d408285fd155a38440a980f50d5215f41948e01042e0d5c0c0c56d0c31058603887a300e9054e03880750bfa1aa4048804f0b4a3aec54d82d2820b01c403a85fd01221aa402787110b422f4c7e98e130b3e16242c38ebd020a054c0a782c702c21f8c23d416183a60b5407c8abf1e820c440328aaf02c104162fe8ebd07c20ca407182d31ee236cc653801500b21c5c0828a1b0c323f7478884af045609d45428181042908ae264826b064a205410ac33b074d041679082d504f229cc18583110c321dbc25784c9091e04141d341638fb2) (ReplayFast.packedGroup 6 0x2bb40738b3c8bbf1d3424582190bbd1e663b188d518991e567b88d650cd91e4e2ff815087533afc11140fb83ee010413986b50266078a022c0fb0089063e6268c6f1676320c63e818f07511e460d1819704891d4e3b6879a8d27004c58545238a461d4a1a7c11702661c42177cbb705de315a017c34f0d262c5c0178bd085ef2c6c66a429384da0bdc192428f851e0a4c13786368f1b185c1ee477b939e0c9408c8117143a0c3a08dc07900e634e43bb811b1452085474e80b904e51d9662f82ef17811d761398751014e046c10a4751870209ca3a4ccbd05de2f2a2adc84d0ab51d1e2ef84908e5f015c1cc83d08e5b265c7db872917a22d1c6758fb5183d1ca627f870f17c901c60388bdc8e4b2a0463a44ff8e1e2ea427f8bae8c2318445ee471b8d6a02e40f242fd864a0c9c17e47199ede09ca388c2e510c23902385c9750b9101ee03d80008ddf093400046ed80ae23fa35fc0db1ee50bf608082fd02111a66002820081b7379c06d428d901a1afc40540db851a3dc428180da85d3286417445758b8233a434c8be283cb06840f245738aea15ca17bca0505ee0aac18746e7855619a20c6c18d031e2ca2371c85b08c119d650c82e483730f7433a81b88da7060417243ed87da25f2365cb970d8a1d522e0c5c111d51b1e6b682728d8b31dc5a580e516311b0e400872910191ac66338c85095a2baa34ccb9f140e346a34bc6ab149900be396802f0d2d0d3e349869717a233b460f834f19b51a5e177834117b62a345d7469396b20bbc5c2466f8a1636bc337442f98fe31f42178c5a8d1709441708f7289df04d427746858172030400d467398b60bbc5de466d83fe35fc7b94045976631445748c470d1601144d642c794f623ea069c67d058e034a146cde71ee21f445b8828c8cd325fc7314659841209422a5c4bd0a95195e11182e1043d192e7d286498ffa19064e682e48c6f07540e681b48987094417084c2877b094417542f783a60bdc169435991c2322209ec597027a34fc08d82d283b30d644bf83bc823f0b0c162811f03b20402310c74705a5185e06c899282070acc081461185de33722f9c40b0bb917c666f82ef17bd17be1ee80d90f1d17761b68a9e834b0ad42394199834a0664080459780223d32151c6570b7e0a8a196c0a91a810c0e299832c823f0404181811e8a471cb4291851919e50c5e18b821e894f2acc5e682ef197d10c641484a711490dd62cb8375087610c21bac37519d9170647884a3106d16c60bb848a893721ac24d88668ab72f9c6788cec856b1a04344868d133107a62ad81e88247048c15a44318862338a114c5a70a1d07ee1ce82010c32149c0fd822912063b42280c1a9033a14022d6c04f080310042d0449187621242200ce8d08010ebe32486e312a9099e19e8267075d16ae6188f951761160e0038101008e036400d4577800e040404f801a8aeb24ac07480eb157115ce59b8c4b01ce2ba22b7c0cd07d223521d7c33d075d159e08d84da8acb0c9c78383b68ac736745a044a9854e27aa078c04f01e105ee4098299117d01d60bd842500e912061808480854331546298641189d05ee0bd825316f505ee0bd82a104a612a44464381814e0e022b0ca7b0ff101d612980748abf0ed400d453783b62aaa290c0a10201144e77483590cd90b7e16f8952883315040e841e582660654003801a82cb10644bd40759e163f4c2908075009e07943618ad71592059429b41e59e16061c2d083e10a4201d42898e130d4a2dec3d08cb715ea32941c88a11062239ec0f2451395ae2b240b2804f0a6d05ee65b8af50722329203acf0b030e2dec290804f187632dc57a8cb917f63294289839102f609fc03a45219e16061c5bd837f0a41155e2ea85dd0a1d150e0f584d9018514de61d807580ea14da24aca2509290afe48582bf12490cae2c6832a84cf099c2874539879e038229bc5570fe5148606584b08a37290c26244ef82663afa267c58d1d8d1336209845c896332947ca8bc6892b12ac6e4421b8a52086a242c3fb074912062b2863c8873013c200415d987605745b7438f956e2bcc61b438d8e360e3c58f838d160d0e3e1c9838f19d50ebe73f850e859b1804166439f868e006a10ec52b0437113c1a441558da6086c56b821d02aa3ffa08fc11f056d0d1643884a109290c2646d8315120d043e087811119290a5e30b84d5052d0b464938319108d079644b83151111051e0a381e4856720dc18c88f4852f18f44e04229875e14dc1a2419f8cb2194450c416383a60a5a0a2c1ab033e0402000c001010101f62ef84908003013c00040778bfa2a9a000c48502c6271401980c305a2000479981451e0601f402984b100ae18447ee8065073a0f84114839e800327140b1803301860004793848080030b8c0b189c50066030c1688001073602ac383814500fa015c0298fdd00a20c24258860b06fe17f416982b31be610e426687350b7228b403b810716ae1cfc5578dff162e1ffa266c82d05a110e625882d10bfa058c019807d00a60b4c02b8fdd138a0c24000839b018602ac3838145056637cc02884cd08721cd40ba89a70ace26ea21cc001073610e2159c45908c21e4c3a387e70c760aca266c0ab0e0e132e0d3819b020112c60b1803300aa121e027807c890b0e6c00043c98a06385208fc11f0791120601981950342))) (q (q (ReplayFast.packedGroup 6 0x89421687fd06fe02441cb81c708fe02c4126813b0237201c6ef84f8816323cc5908fb1129e1f945a08b7d196203a40584091805e072403181bd0886058c07d831b012103ee031802f0c6e15e42be87fd0b3616641cd839504aa0b9415d83290c0207d417a8ab1100e377c1214063839200bc1a3844b08a2018c80880fb03ae046a07dc02f03921144031901108960d1c07d811b94ae0c6c2be876d0b9a04dc43081eb0e9e1e3c42f85c50b4a395433f8173025a03841068ee3020d03ee01781c908a2018c8088a5708961ff42b5837f026625ec69780fb072e08540e3847f02fa046c12687cf01a30344666853317fd046e4d9836881f70724017844b00c60c6c2288d33012311cc52b85790afa1ff41d1825504a20b946958e0b0b8a102a031c1c9005e0d1c3fe83fb07e60e6c1ca80630d6a1ff40e4802f068e0fec1f9839b072a018c0f585cd0eda1d5c1398a350f8205b2031c5990b360f84228844b0af215f40488d33034a018a048c5430ead018e09984510afa34cc69780910a2605d4133817d00c6006a048c4511a5e34cc099844b025615e42be809105aa0b941948601065611a417a818d05a603ec10880a70e8e23cc34f84d30519024612981f70082159c52d88d111e6158c361402f839202441ce811b053215f43fe81c902363b9c249845d005e02441d2807900e60e74216856b06fe0a9c4f585a50cc6085475f8d27044a052a08dc02f01220e9403c807314ae0c6c1ce81c90afa1ff42e68137128e218408c8117069e217c2e2830b1c8227ac72a841d11a2180c1b183e7193500be04883a500e60e740e4842d0afa1ff41bf8eed02363b9c22e8493096600bc14cc4cd061100be18d82250ad60a9c6d785a51a4a0d841378f6f0a4619cc12d8299005d0d860b18e4105ca0da208dc091074a01cc52b831b073a07242bc857d031a02e408d836706c217844c58e5508fe104c75c85c503b605f4766411b839202441d28073031a3bb41ce842d0ffa15ac15384ef02350da64798b211f62096c3f289f082370e741d28073054e169469380b9063608941bf8273014e027c1ad837d1c16142c127811b05ca0b4c6998493029719cc6ef825a815733ec478409181220fcc1fd85990b360f840e485790afa1ff40558ee708ba1314241841114320b9446887e300ca0b9a055c3f307f617341dd80ab0742156c2f08ce0815701e44e786e30cba045c26286810c761c44353409187e616642cd8225039215e42be87fd06fe052c055826f018202e44c081d71dce1c1c5278e5501220ad41b38efc812302ac3838a4f035212cc22e8523085a012c04881db002e140413f802e83af02e409985430a41052e0e485790afa052c0b181d7056a133423a830986ce39520ebc57907e607242be87fd02963b9c259816308ba0fec2cc859b07c236bc0eb806500e601e426881cf149e3954184824d1e020b92184c16314b6234417341d793da19043f1414b87f607243fe837f02660da40398399042a1664277859b07c2089421685790afa15ac0a582d505ca09cc194860104ca0bd47208d330e92124c18481d704b5052e216814a86d3072409a81330b3215e42be87fd0742156c2f0836706d20b941d482528ab727b412845438266078a269c9b31bbe16ba20dcdc30a8503360738573083a0334783885285ff1fa44068d2d101d07be2628a5909a5075e4158f9f0532271c45940eb818202e474c801b08361bca073c6c501d6039a0e4c7fd03de0bac0f7857d0ffa075c3bc81c9072e0dfc2ad41c98afa1ff40f781d7074a0d4400882510e263adc52b82e51a5619644fa830b039205d427984c90b821d8c3aa8b9e83af166c2cc83fb05fe01e41268399045615e42be856b05ca0ca430082f50cd228640838541076216fc0eb84bf06e90bfe2be825105fe3adc1a8801105ca09442cc859b0af215f41088659143228144fa42ff83ee01042cc859b0af215f41d089ed0a7e266472a85bf125d096e12d880c83df1ff417f857d0ffa0dfc12a807906a21f940f747fd8afa15e44c241d7868a075a3fcc5bf1ca90d1647888eb094223d20c4c189068a1b2a0ebc1d711f51f0614489728f2f15f42bc8fef0f2d1c2e1dd80191a69180e159894e895b346458e8be3095a33fa12dc80f11ba200a0ebc8fd11ba2362024c1d7009108ce119825a8b2b049438545139ada144a23bc59508ed03fe33b80fe8bbb180c3e045598b261772151c5590545059625981648fef1f9453e47698c5e1da22f2c6790bc901260e4804881ff1a0c07f457b8d4621a224dc57b0b41103616b89a8868b10341a2849a8fc7226412947d9882627ea3ebca051dd10cb60e981db06591f4e1088540831b04d4099801a831306340c440eb81d603a455e45eb849a0e92290c21504a107a60f485210f1d145628a85ea83c707dc02081e284b337e412c47cf91ea0c5446b42b58cf20ad23e1c39d074a015c68b4431886219321dccb7b0771102e300850f081608441b18540875735841d540638426018a0c0c18113421ef414f47c186ce11ba3dacb5917422b2c2568b8e8f4714a451d854a82e70d8c2c983d8815305cc05447a1872e1a2a2b7c56f05a11d5e11582508e9b185c2058d6289f331d45b78c6717e62ef46378f1308fb1d5c23e4243977a3214575824319122dbc5de84f9185906360c6886c81cf) (ReplayFast.packedGroup 6 0x1e5c5bd806281d700842bc857f005e166c2cc80eb0f16373c51e85b3039e077c0ee82fc81d70fec0178001019615fc3cb8166815b1294410402f81d614a401082710af20bac35480ad14ae16945068589050e0d44007821f00021d84000802e815b00840ba82e30652061407585290af20bac7f786a90c1615fc16a827106220f842cc83fb072a119417a87fd0b6a351c3b88a3f0522041c4db842d068e0864379801b011214f40008ab102961ed408781310db61b34056829b039105d617586a90af203ac2948021000205d452b85a5141a0a1c1a8800f037e05f40c08a0e837f0004294857914ae283435485a50b120d44007821f0ec21c4c2c5857f04e213240ac84310d9505d607585290af20bac7f786a90afe008400082710b320fec1ca87fd0532113c7938109064a18ec088c49f02e903ae00083a501d60bac2bf82990ff903ae2bc802100020b5418882eb090a0e943fe83a107c212bc29f87610a79033e1028222804315fc01040a584560952017c7630fe1008605280210af200bc3c585e2814b04442bc80cf068e00bc224844f00421e2c76b85b5014a149c35782b91a8e095407587e5037d03ae03980eb037906fe24f82b3193d0446067802f0892113c0108d47085a15e43c5800116f6032c5e38c9d19622df465b8cb50a32044457f40cf804215e41bf80cf044a1e2c0c4c7e5096105e6002856c819f00bc010800100ea07dc02080771caa15b41d240778a7e0e82010c02f004216ec6a380cf0d5226c403b8f77074a0e742c482870c261dcc4cd4077805e053c2cc802f019e00846a385bb00ee15e425785dd0ab6042e1cc824d1109033e01780211a8e16ec03b85790a4e178c76b83c90d5e16cc06783a5073a17ac172803502f20ca41a7861706b61c6c3ae40cf9dae16d4293859b0b3219d2010c0770af200bc293837f0042042c30a86a90d3a26c445b87ef120616d4506814f1eee1de43488f73038e09443d0807300f207ec768807d0396119c1aa84bf1bf2127c067414f800a28fa085c0210bc600ba075c7591d3202e40948214819f320c68c8d1319d22e7c5f18437047903366428bf30a66108a010c021019a0a1c7bb40cd8af201dc0108a57005e0c6c2938ed701d6113c2db8347014a404435780cd019e127c3ac864a819f0d1c017844f005e149c35782e50c9619a43ac841d199503362db824d0746018416a82e5019e0bfc08580cc81d73b5c2db85270d5e0f241d2839d0bd601e432582e51a7e072c0ed8157029e05e42798df908a60ed41ad40cf81d606f2010c0770af200bc2cd85990042033c257888507320942067cf45147900861f983fb0b32166c03b82250af200bc0fb824d0082234c0e38a3d1caa182c29f821307421124227834715820a5c17680cf037a09bc4d98020819f127c2564077805e01dc6a380cf0bc622dc35485b5051a1f0a067c02f0af201dc6a385bb0f86033c25785dd1a8e00044f68266819f090c76b40778af200bc29380770bc622dc3f78903037e1aa42da85b9141a033c14c85a50ef2162c50781799afe383a067c9031c962b5c14c83a280ef00bc2bc817905d61aa429385d31ca20fcc30a8287136e12bc0008f2705c627040678107113a0a3c1ca836b00ee06f43ac84591302188203bc2e30af2174c30a84b30c7a062405c81a90182038403b418984e6058c18082d2819f14fc16082190742112422783470de6033c0de41798af200bc29381790bc622dc3f781bf0b7206241fd89eb09e6119c3bc82e30b16072c70582d2831300040bc84c9005e22dc2dc85b50bc61aa429387ef053216943bc83a50b16097475b87610ea205642448188853322dc2da85e30d520a362cc83c282f305e44f5828705d505e6000857905d61aa401785270ba639441f981c7050e12bc30a828d072a11242278347110a3ac41718477058208642ef81eb062e25fc0bc428d85d600bc2bc84af074214fc133c76110f5090e2da85270b36166417441c98d622ef20bac0d102e905e619380d313da08640bc839e838f3664363402f8afe00ba0bec3fb13d60a9c1d1402198522e7c68c8be3163a341c6e980211b7a1d6a0bac0e50375052e5a789b9157503460688c82814b12343a78489014a0d941dd411b84d22a1404f899081cb277440e40d1963a03945a64091800a293a017c02f000200bc3fe82eb019621ea031c38f0fe100be0e4857d0ffa0dfc017834700c6024413780d1013a030c04b8e0502960e5c115822502ea093408d414b868e094412a810b07f640446c989ea821709440fb804104aa106c17240d1868e08942168185017203441158397042a0c6c085817d1a7e3904156814a82fb0b944688b7d196e32ec28a8bc681a3094412a8d2b05ca084410780eb1ca902c608485410761024603181c9005e08943fe837f01620344356901113d612ac4d8836f08fe02441cb817d049a13e20becfb111e5024606880b10ffa27ac1b780910f310346058831b0122072401783470ffa0dfc0be839702ea093417281070dce1074068417d816202443fe817505aa1d8c17f41758c0623ca058c09100c6072401785790afa1ff42cd859907f60e6c1ca80b1098a116c12a82e50652180426b814b9caa03ee1088106816316642cd85790afa1ff412a82e50c0228643e983b0812300bc0e48063037a110c07d84b30c6e)) (q (ReplayFast.packedGroup 6 0x120408441bf886627da0ddc281009a13b20d5c5310a6a30420c4c8f1068a38c20a5c67b0d06199a0a1c5a706f5044653d8928821f018400d40e991ea280447840d183fe094203ccfbb0492050a017c00b01a21a940748fd30cce199422381b1096e002c087802f05ca07ac3b689b1065235fc709859f0c1201e46ee40d18312002c07480d107d604440d88457063a1f9a088c6bb04960c92068c00b0b4203a40c483fb07e606ac371845707c2002c08782d505ca0bac0ba814b01a204d40cb81a3022201941cc89a105cd0446785832907420444236857704ed0346194845707f207ac2e6832505f603420a5c00b021e0bac7e980e9031205d41fd83f30356115c20881bb0296390a0ddc45707f2156a0d5c447036202d46b683ee8317002c2d04189805e03a40c481d70d690626005827c83032bb46468c5d0316305a0bac1ad0d6903a600580e90b4104c625981bc8097012c6b4842a81d310b400580e9021e1a941bf859f05d608941b7867281d3002c08783f31fa63c2c4ca80e9026202e4060818105d611740ba82e4830311840d4819d096611741728d3f02fa14046d78007134105f669f80d305a503a6230813100163c2c7e9810f092611741f982e505d6052c07481759f5608243f38a26829735b413b40e980160fec216814b01d23e5c3fb41318016043c230849307f604c20a5c33b18de321c1788c5a81a30344128413185661fdc4784111874236bc4f6866f1c1d043e785882c8217222c5da851918bd006600c841506a901de002807680431aa4010410591f6241447c40eb84123a42068c65901a50296306848a80ef0804114402f914e0baa010c2a70b49002e2bf802f00421e9c005402f805e002c03b80210a5240147bb87a1050e1de2010c00b004201dc01780a50eae07dc02086a90bee09c411587fd1a8e2ac451f844f085a1dc41ca83f30af20b84305822506fe03443858565064a06143da810f02621b6436e8d4d0dfe13d40f68be481a3008401780770eae07dc020800b014a0e5411582710af21ff41fd8599147e1dc42578347089e084c5608297063a044203bc00b0af21e2c010802f00161aa44d885f701a20894138826d06220dfc16a8077200a3ddc1d289c90d22162414380790b6e07ec76881d308ce0cb46eb83b7064a1e042498fb314fa03a67b5881c81cf377c4034077805e166403b81791ca901de085807704a103463fe800b804200bc005825504e20dfc068802f001608941bf818881a30e5c3f28708816b146c192400b805e15e42be80d1049a1b4c005857d005e034403c8351049a019401080b50636178c188837f05ca04f407382db0619039e010800b0afa00bc06880b500e61de415382d513d6169434a80650622124c3fb817e81a3008405a82710ec6201a05ac00b005e00841bf83fb0b36166405a807907360e6412685790afa09c400280d101ce0b9430082f5027a1f7472040e78bc6021c2ba40d1897e02c430082e4816b16642cd800b005e15e42be802104a207dc02080b513320b9410887f91afd02d612881f7008216642cd83f307f615e42be82710ab6382c1a8801100260eec51c80b5068a018a05ac4c9097e27441d8821105c9002e017857d004209b41bf80b506360b940738073049a002c2c585891bfa0dbc14989f31cd20a9c7e2810480170084136802f01ce093444382e5016a295c18d85790afa09c44f580e900160c7444d8e79139e3e9415580d11ca903a63ec8d7e8017008419280b5005e27ac13680e7049a221c03c807300ca0b941948a57063615f4138837f01d20e5c08385a91cd2002c075864b00120b4c22d82ad031a068c2e586170142052c0ba81048297343467c8d0f1692309c5ee8d0b1a0a14c42aa85190d6d03ae0ed853707ba11fa005c3251cd20b941948311036206ac221800b0b8a0b0c15681e9028a185c07583e7020a230454e881881d7078463a40e993d603a47d287e708ae008419284b30fa903a601080b5005e27ac13680e7049a221c03c82e5063610b4112827106fe390429b8d3f01d605f40c080e5029619cc0748729168d06062f8867319d213fc68c417d885a08941da86110ce605d6460880681d700bc073802104da0c94126888705aa15ac24984b301d5052e112861081d7134c12d40e785ca00bc05a82d504a2083c16082111caa27cc1d184a9004209c413680eb063a290c17f84c5093e039a075c0210636295c138856b064a39a41d2814b001603aa0a5c5c5088603ae4d980e704b502d601785790afa0084138826d07e6166c2cc82e50652180405a8079049a0e6405882f508fe14dc72040b58b3615f42bc8599004203ac1728a190c460c741fd83e105aa00bc188856b04a208441d889b319f602d2075c5990b360fec01785790afa008413682e5064a0ca43008a190c7628f40e882f9098a084444e866f0eae09443bd845e81a310b418d822506fe16242a08ee306c6028c30888c10e59018e06881ba805f00040a5802f019603ac2bc878b004215e42bf857d005e09c41888dcf0bc62dec2da88af00c60f842cd859914321ba20a5c02f0f2e0084065827116f6018c010802f0f2e2dec065827106220f841fd85630ac103ae2bc802f0f16052c01080eb005e000406585790afe15f4138826d0d5e0e8c12382cd0f5a018a0a5c0eb005e008400080cb04e2) (ReplayFast.packedGroup 6 0x3e844a243ab82be234418780ab0d5a039c14d822905f21a7c42b87390f520eac3648909107a2454709856b0f950c3e0af88f285bf0a6c07382d506be2342055c15f0452040c1f082f9061e0b7c055430f82060f8411482f902be1f9453d410381ce16342d286ad1d4608a42d0856b020508a60af80e70b1a0a6c12f87df110e075410682291f3a18e469585a10536039c2c685a50d5a221c10488d11bce002c1ea42298536039c12f8de7045210e435682a51c2508a614d80e704be221c104815f0b1a0b9446887df03aa08940058fd3061e1edc1e4839b0eee1c7411442a58af215f42c6825f0fbe221c0ea820d0a1e07442de863882bf001414d80e707de0be42fb858d0d520424311882f0af215f42b5900507c23fb447a815f05490fe600285f7105e1aa42c6861b09aa3954106824e87df0014417857d0bee1634354810904be2814106888687d70a6c07382e10bfa39b21f3cf910e3a24721ebc27304ea002c47f43d587ca32ba1e4c2550535056e045815a87870bac03a429b809e21ec14d8806877728fc3fe415f9fde1a5c30f85c705aa057a1dbc15f0b8e1ff21d5ce8f0b1a039a1cfc7eb0b3e3f4c2c3857a873b04bc4754393801617b21c8c04f00163c2a1c7c04f00160c221c5c58b1e2d039e02780e68713002c4b24385891e127a1bcc02d0e610dae0ea83cf09210da67b98d7f1c1508ce6ab8d450465097621d8ba283e709740f9870f0df212741d5436796260cb2151c57f05450d961a18f6904f90a7e562858d0b16149c2eb85db053e13ac2f685db0a0e1dfc30582c383922b240bd429f800a16342c5804f087213244ec83a103520c640038a0f0a020a9c161829e86c7194c32d820480d708940354361800a27021aac6310cd501ae0358d5a86a30f2c6cc434f817a279c21e8d1a868f013c409433b897a12d44d2404980921e6a18bc689062d01260028048867314746c7432d8a2e2f3a00cc013003105063568140865716344f5423d867208f206cc0d91fc9016602c87c081ff1a1c07f404587120112194c6af0c910bd62618254858b0b1417a4327865210fa069c32901a5079601c81e486331a2c12a43178d1a17920eccd6b03b10a8628582a085931ccc7f1417b809e05ea15cc57f0d4a16b2158c58b08710a766fb86a5150618b415c42539fa61a9433281738baa0a720adc4390b4104362c5804f00160f92066c2e50cb20baa062c6ef1d21024e16488808087013c005402191ca249a006c47308e214ec1bc40038b260084158859307b214fc12882b10b260f6429f87610562164c6b18253018a0f641b6853f06a605cc0018c75190a2dbc6378bbd17e62bac1c9802d0086224444a815b1e121e1c3788093021a00343d980cc80430f641b68371004106d63cd81b485af10b41c542b182e6164c1ec82530a7e1684750872502c1094e2c980d51aca039a11bcdb904a500960128391046e102210dc03705ad071603d800a837f013c03f408b8d5a1612038c21b1d420e1c04585a5056209340278071110e039a038c6ad0d52086c750824d0afe013c137826d070e071418b8071037e3e943a840719d420e1c136826f0d520c6c2bf8225063201c4178431980ae1ab4354822506b6076c31b86bd06f601c61e48070862f013c1f28fc30ade12cc31b81cf06b50ac610d8ea10e49086e1c6857d1fe2086c1a6801312da094418d8a570a7e1e543368f711caa0f541eb86590b8a1f7c158405d91fe270c0288053101101060fb8041024a016402e88088627207c2318818854317fc4f441cf93ee1c620e5c2a1039e072a184c2871e2d0c0647f826580aa099217fcb6f087a320a17ece3111e103b6197873d0daa03b4064893b126e125c49a42fb929a228208fc435023d067e2848503033e0f2217cc8370626235a178c38714c20e32174c5ef08fd0b9e0ab86be85af015c16b42db87fa258a16bc39700fd0b4e28c8f92859b146453281c080931db4028800f0092068412242c986322092160c99902850af60e182bd194a15fc65c8cb70c7e15c43dc87bb0e961c0c3608af5000208940f98bc682971a942bf83230296167a15ec2bd09f6234205fc0bf0a010af645a87e4855b11cc4bc816285330d0c10a41c386460ab414c800b017e0af43ed89af038608ac53942bd855a0a6400580bf064618dc2a58f3f0e2d0ab659f82ad06463d7415dc0f513110ae67098268855b0c8c151c14b13110a6614c8e48837306e46cc429992ca1e8a149c81707d22502146c0d314550a0e03487f484cb093c000425d80523d9c525425b8052008c55a424b844a00040654249857a3f82091c4eb08c1047e08f8122805f013c01742478d5a13c2121c8af087105061fa814080df01bc000423d87060e12114cca50e1e2f1a111c2d7119906ee29a81ba825b1a6c32740fd98c61c3c5e140f58cf626fa057cbbd18b600c40028223006a1bbc0008aaf03e63ecc380837f1f721c94368805700fe038c07e80f501f204b459d80af0bd1088e03c82351f65086625584110a9a13c4340876683d30f641ee81db03d10806005879a80e3101403841fb90221b2440f41c580ae1e6a0d5c1ab038a34020f6c461054611720f0c2650efa1e3a0efc8e711d225a44f788e283bb042416487a483af1c341a641d3926e0a0c46141cf8c8a191c64841cb991a190c64741c7886a)))) (q (q (q (ReplayFast.packedGroup 6 0x944133428b8f06167a122c24506a1050e34085fb02850a2602883de84c738bc23981db06b509866b68274807f030401f402187d20082056c7ed015a207212ec05104b908c60238c3a843f011c59d8bbd190e080c63740f181e20ee2102c0ab18e9070e69583bc82d733a47ca8be282b7081410f414b9f723eca018c03114de2ed2018c031005a2da203ec07d0579040e56483a102f501f60a581c30cb615fc11881c30afe0c8c13a814b0ca6056c175857f064609d40a581c30ca601f473e810302b601b44c4415b84c215ea081ce7d0afe0c8c1a1827d0182070c0ce81a9020609440b5801b04ea052c32984bd0a061424285826906420aa45368727066640241b04103838615fc191827d0352067406082750686052c329865b097a01f4027836300820a6c13182890516272c081815b14a2082418b429b843e1f840ee829b00d9070e2bf8323057501f6191857f00fa09d427382ba80fb0cd415e807d0dde15fc19182750586070c0a582eb1a56089467a832113563a9c21682350ce501f616180b901820af42bf8323009e12ec3528e131e1610044c48fd305d60b9473189b101ea094469f833b097a01f219ac57f06461a8c1cf42c38afe2cfa14bcead04a10286050829583f60942050ccf51b860404050853883ef0efc4c44103851207da05ec0bd069e040c5cf4293852624720dfc015002206fa0f2c53117e10036006837681270114354899c808b011404987a6808b024c3fe85270d52013c0f28389001609bc1388e1d1eee394443785890b6e26041788b9b052a16241c7817b15a62a6c022429585c20e3c0bd8ad3130601120f2c6a90c2a1a6429385d11bfa13f2049c04f07121ff402784250b320d84328814f085a149c35486150d3209c413781790a1e002c1618001052a2abc3e8888505c60cd404980b90182090c0f28e631a7e0dc41e9801b052e2c0a19ac95d02f6111214ac2c300021ff4212859906c2194429386a90c2a1a64138826f02f2143c29f8ac90002013c00582e304820a540bd8879150e0c1e3b5830705a10b0e2cc87fd02f2013c34e8389001609bc2bc8e550bee1e2c161824d066a1502161c60b04a21afc10682c2871f1dac3eb82d0870b03e419ac3990dd9078e08e81e31ca5086610c86790cee0422015c02b1b8901f601983330982049403e4333835206740b580be862b236418a88fc814b122c1e780a481fb178c023884d1e1e03f2195c9a304ed0c3e356859e8607011c11a42f9829e293217ac6a913610bce68f83a085bf0dbc2d2405d9b7e28ba002c00500b90b160028790817f001405f42c1800a0b02146c005051907a600281e8828700140a1411f800a047a0eec00503b9071e00281c6857f001457d404b800a012a0bec00502f902c600280b08237001408d41e5800a07920ccc00503310a6e00282f4852f00144044291800a160a13dc005052d0516002814484c300141e3425d800a132a122c005084d090600282c4847300141484237800a2c02114c005133108860028a3c8417001430241fb800a19f20fbc0050441001e002800683eb00142d341b5800a15220c8c00509b505fe00284d882df001426b416d800a10d20b5c0050489057e002824082b700146d0412d800a05b2080c0050201042676d841116ed040e21e825c81d32d4c5b58b7305a62b0a070c0051f1a038422040e782f61dac13d40ab809e0f92023c0e70b1a3a3c073829b008e082412880e70536011c104888704be01a405581030722289c3f3804f0016384c34a832b0f9e1f940328d7f01d205fa081c209110e07d40e681d50b1a3b74075804f02b609bc13681b50cb1011e02386ad01ce01a433b8fab05361a5405588d1009e1f3c47883330e7a1e7407488df179207ea074c04f00160ffa023c00501ce163403480e90792218c05588d1009e0a6c11285a51c26002c1528ea10f3601fc11b820d1caa15b426b88510f9e011c702826d178a1c3c64b4047800a07540e680df10ee011c21c84b907cd03a605582e481af146418140ab81ae0b54055829b01ce3fb41f787cf1b8e23d206bc29b07f2039a055c0050156035c0739005077620ba055c0050156035c39c87a900d20a6c0738f050b1a1aa4802882f0bee0fbc1c781090ad61f3c21c8623025a379c748849304c209b4137820b031a06f2055c0ab01ae1cec37280e912aa1a8439e879d01ce13a41f0900481d3039c027832b10423a5c49340d780d212ec191857f0d4636542ec88f111de1cf43ce89bd11d502ae39e879d07d601a4055891509760c8c2bf86a3122236542ec890f137a2432055c0050c7e0a6c073858d0d5220bc2fb83ef021215ac3e78623076d01a6027829b01ce16340af822900d2124c05580eb041239f40fa8239110e0fb40ea81db01ae03a42be816f1fa60e12074c005092618044e687e7014a127c35681c68157039c2c68e8f02be0b94074829b02be02ac08183f501ce0cac468822905f2093c0fb8f71057e0c9419a40e98536057c055816f020603a40b5416f8afa022a0b5c7cd04a903a60af82e4815701a40738e7d01d101a611482f902be039c055830f075639f416f80e70536082444382570656215c39b872b02d61fb44208859108e01a43138ed3116105ae42b87370e56039c14d8209110e095c0fa81d507da064446b816b02de0bcc73a89510c46) (ReplayFast.packedGroup 6 0x17e023852900be0c6c52b80f50af23a841a38349069a094412a800f002201c47df853f06f6143c20981090f1e098a02fc04f0fea002c7508078809b0e1c0bd402d805a013c2ca402d800200b4027804d1ed208946c6837f008e3e5462f404d9ed20494026821b0136097c036824d00be0dfc6c6406d808e30fa02fc04718d631c460c809517e901760238c84805b013c016837f138500b6023804f1ed2026c092802d0a3200041128d8d07ae002c0ba80311f2a07c462c8c6100ba1bf2016c04f005a15ac09285a1009b00cc6cf402d805a000410d8397048e35cc2818a6101f203dc06a82310c0e08f4172402d809e01341188f69013602241c4851900020894126814d1b1a05d41bf839b005a2dd463d8bf718da11f40e0402d80be301c5c885330059017e298805f031600b45b1405f96be00b601682da809b000411280af00be01b47b48389013633dc6568c25049a05346398c0b02ea01341408b93005a035a036c07b12ca342202fc033072e091c4b2834b1ae6140c530805f18e6036c10d80f901aa08f403640af815e030e027821a80bf015c019814901361b7c061805f003102be2b580af02921682057c001015e03e41188c23044a093463787c70df21bec1198d4d181228dc60140af9ed202242b5851900020894118824d04ea36340ba837f015e070416686f9180631941198c20815f2d845c68b5d03762db201ec46f1afe0c641714035815e00f401a8047046a00d40658255111a0dfc0238035007a02bc0658fb2815f011c01e80ae80530f6c28681828047008c38f8023018a2b62011c0c5004600a455d40c5880e0adc159801d0586031409b876d0232045c11b8200818b0acc06282c3059e09cc02782c504010b3e377804f0aba080400a805704d215f4354858b0bee1062161c2b707e6013c3548e2108010ade17a801d009e0adc7408d4a856f037403f42b39f3200b4167423d94ee163c2c984af1e69009e11e802715620adc2c382b3003a29dc29587fa856f1aa42cf8ab1047a009c1158f76856717e4354858914a23ddc1158fd2804f0e0c597802716a90aa61f086b307c90a9e2c6858b1ad10a8603e8836853f33d40bd429d91a208c210ac0491ca604cc10a428d808e31d20ddc55303750a2602b8288850f1f94118428380b20e8213cc2e703fd04060cb81a3020108662558218828f356c0358282801b0f4c00640c9923620dc4908813123e249c064814684cb056c557425f808e31e212ec50b056d094e40c891f07d22522123cf590a063d8a10bc07d010d074615a81d0829b00ec0618389068504be354858d1c26092c3548e13084a04bc3548e1304721ff2097c58d1eee1aa470985030a1217e41d98a4d0f1605340978253087213ac24a82a504be0b8c10b8886829b04bc3548e130a12140c526878b0b1a3ddc1298439048e0734419814d05c5094e2858e911bce0c1410682e2849715e4122cfeb1eee1aa42be82f883e718cc6da41e3806e099403f40f3898a3f4c079418b8aaa06ea0b3c00f1fe905867dc8af682ab0e1c750896c82a31f9416a8406825f013c005882e81fb15fc4c48f2904a503d6027818a81c3013c1c940b7825e20d205ac525011a07ca04bc12500a60972020c04512c202d4020837f012e09341cd804702c1025e0208045048a3c5c53b8287012d010605b804f087201040028f031385010602280b5105e02dc21c869d009e0aa4128804108a902de022838a816b0114354859f158a0114354859f0b0e3c2c3f5882f048a013c05a8125016e195c5578619095e025c7338a14816b0114354859f0b0e3c2c3f582450c3212bc05a80c10d52011478586190fd6167c2c3804f095e256405c858b105e100404281e71c56283c195819d03660a7c464828d0dce37f2020c0411e06049205ac001012f0e8429582f280b309141cc839507e60fec04b80e102a2013c02c826b019a002c7e9812506fe02d44c485891df60a9c07a8661005e14b4260856903860a8207ac989077a2b5c112806d0ce60bfc62d40b582a2016413580e107f60e541cc824501ea070c05a40f584d603341bf82eb044a09443de83251486127c0b54059872a013c070800b02a2025c1fd83f307320dfc122827502aa094402c8a6904a2382c112827506863c2c1b487bd08da03f414e8e8f01ea09e42e740fd81fa1af42168edb093e0acc253415581c209141754151848a038457180c101720e641ca804f01c2002c04b83f3048a0bac1288f0b00fa382c087801901f903861ca839900ea0fec122804f01c2002c125825515ae263c0b340e187e60e541cc80751c1a382c34287bf04aa34ea04bc3f3072a0e64027803901c201d47068e0b012e394c0c681e300163c2c0a840979c16025c04d8e0504aa0552070c3f3072a0e6412282bd0342065400382c30172068401c804f031a038473e85e28587068401c804f005e165c06680e0857b013c35a42a98d520aa2122c245008a0c2214dc2870b3d099e35485ac848b09141c2804504ce20bc18c4267808a1fac00b86a904ce0fcc709859f06fa2b5c3e28a0e84cf011400b86a90579091614d86850536011435482bd008a1aa42cf83f305361bdc416809312060df41fd84c90d5209141cc80451c260b0c39a860f04cd0b0e71f83190e8235fc50742bd87a2167a154c0450b3d0a6e02b806104cf)) (q (ReplayFast.packedGroup 6 0x166c05b85790afe15f4021804f0456009c0068221017a0b94773869308ba388450c8a8f1201009e05b859b0b3208ac0488e550a5e182c022802700d204d60058225190a042c2a287b30e061d6c5de411f80160224128411b809e1ff411c8599110a01142bc857f00860c9413d811f087207ac2ac811b04e5047e021800b1c42086405740ff8af215f4005812f001a0b94063c6010412289a006c5990b36010c005816d1caa031c1528a55041a04ec0da87e703b6003412040c785ca002c05e8e210b36166405b85790afa010c3008a19048202bc00c80c712ca044a063c57d009e15e42cc859b143205b42bf80bd016e002c02182211c4209040578601003203fc72a83730246047c78c807f004a0c0c16840bd807a166c2bf8599044202dc2bc857d08c213143b48674816f031c47581350afe053c2cc859b008639242bc857d009e08bc0b78e55016e02f42638483045207d416b8693159102de05b88e1174504d606385990495031e47580431c9204d48028f7710de1624063817b016e2dba09ac0431c9215fc0058111026a1ab416f8f0e826b132405e412b825e0b92031c49f098a018a088c57f0bc502d662d8b3b18de320c05a8bbc8193257408840ad8a1608440564095808e00f456480c88017013c0058001009e011c04a40a78b3231d2035c0910c790096710804f008e2ba46288c45004a1b045f787451ee23534623806b0659027e04f80a707bd049e093837a822719dc07f89170321043e3568204821331d4055810d05520a4c21081e88203094401f810e81f3075474140f785060e92072c76312da2012071c7c70f123c4c5c440db8a1a0aac13440d982de08bc07140d78d261e6c16289ce814304043b640219be2008471a40498aa227da01cc039034206540d7804901ae013c06c824d03f6036c78184f10cee03946e18209064e02840bf80d31f3606341f883d31e620d2c07ac103137503960d780db1e060b9206dc1a1032a03640fd80db0072063479883cd01ae01f4126804f009206bc09582d500820b9467a80a11afe034c2d883f307a60d140c981de81b7035c06c81a1049a01240bf8dc300820b9206cc0490082035c02480db052e036c06c804907c206b40d7819500720b9475582d5027a01f479885e30d020dd418580e3862a0b1a06dc0b9009e035c10a825081b306bc27240d78092010417540498092036c02481950342036407180d901ae06846e1817e81b3013c0d681a1035e012474a819501b1035e02480d705c9038e14a818c81b7035c17540d986ba03d46c640d78d520114529859d0ba6176c6fe4049835a013c01c8eab0b4203d475b8045009209bc2bf80cd071a0c1c0bd8c4c812f011402085a080df01bc04b40d5809e0a9a041c17d0105034602382fc809705bc02540cb808e074a063c37f05e103160f081d8815f11e406840ad8a0617ca024c00b009102260e28ea08043013c01084dd09260f8404480ad0526128c15040ad8c5e026c2ea849a81371a944f2408989ba02ac01084df09260f8404483e9124e12942508837123a026c12980ad015e0d4c16a8047066e1cec37287850dd6242c16a80470492391c49282e1028d02be1f080ab02ee162c1ee80d9039a03740c680ca815b0f84055809b02ee162c03b80c5018e3f5c0568ee507ba073406e80af036e172403a8255057d031e1f080ab013601dc06281770b16031c1ee81cd01ba032e0db80af0d09031e281809b00ee03140ff837100ea08ec03281771af6011c06380330fba06f419f8311081a242a063c55f0e9903162c58133026a185c3c6835b015a0dc41da818c815f073442e8ecf02ca09c42d140ad9ec607fc03a409b82ee162c09f84111316122c3408677076a105c0c6836d07621dd422d408989ba0f8405580ad0042208425088171026162c0238f7714ae262c189402189ba0224010808d809e0392044c04f011a0fa4044881a811b2484044c499054101ee0238fb880ef0a1c562803d1e2d01b61d7864c80bf011c0c4403d808e14a403680431ae60d2451d80770d5600f430e861f08f608743a185d30bf2088c3af8112807b01b4294804300ee182c1a6800f00be08ac02383f50af204bc3fe8fef0e8600f41bb81c880ef017c115804700ee09540a9407780da017c11582eb0086094402383f51ee23efc46f406d8086017c2cd808900be08ac0368047056215fc110860b025e0c640e4406d8112017c10e8529147635cc158807b0442017c115804f07c2011c097806d1f7e204c49188bf111a031c0a8806b115501b602f85291ae628ec1a6800f01121d0c097821d00f605e42e383e10ad607e4336814300ee2abc31188a1114a01b427084a50b6220da044c5291476017c11583e1008e02247df804702ba0b5452e40898a52017c1158d7314760d34008808903f2013c023808d03fe094404ac14715d502362cd859908720f04023836d16762dbc6378079177a322404686cf0df2358456783ad182a153c0e882688113017c2cd85990a520d340078439147635cc11583e1008e379c0978e910aba02240fc81ff058214fc15a862b136a0ec413681c70b7e0ab40f7818e8113011c7df892512463ebc41540718ce201c203dc04700fa197c338883680e306f441b405f80be14a40388f591ae61d8a038c05f01c6002a036c8a1114a0bec44f862509c1) (ReplayFast.packedGroup 6 0x760a88230802b0cc439d87c9047d004e0218298801f3ee4339400d96a61c3c5b4400b800608c2004c12f19e9000e00185790086003403e800b0012004c02282e1025e1ff4007801514ae3ddc3cf80690b121dbc01140158486053a009c00900060034021807d0026166c2cc8243044239240238fb906b1004e0018043001600340098047021d004e72280268013000c2be8043001a01f400480450d522a4c007820b0b6a295c12185e68013010c0018f71001a013c005800904de09b400782510f361e0c147825903ce004621c80ab0519002602180031ee20034027800b05ca094405780570d260f5c5308a8f063a0972001c04f002200d4021800d0072003c03f80030afa28ec004800b0b1615e403e827300262b2404f818d029e091414f83588027002c0278011006a010c0068039001e01fc12880030b36162c29f81ff1caa05e40b780130f2500460048043001a013c0058025007a0f2c008838904de030405c83851bce005400d82510cda14fc20f81fe80230094004803d001a06f400880430456392410e80138ffa012a008c00d001600942c5804d0086166c004803d0afa15e400782c10026044c00e80110d02058c01f824d1c823a4417289f50c1618d42978047026901360218009007a013c007800b00fe01340978318809b013c021800f001a002403f857d069a00942cd858b007a15e416081bd07c2388403e82d50442012c340811515b608bc18a80c88013010c1388008807b00f42bc800d0b1600942cd857d002203040de863707be1e3c113813114320914172403d8af200342c5804f0afa010c1a6803d001e18dc03f83df159201341228131039d0136012859b0016162c006804300fa061411082e501d6090406280e6807b15f4021834d0af200942cd800d0b1603e41f0800b1c4201f416a8045044200f472a82e50c0203ea01ec091067a0362012ce210b1600342bc8043009e3ddc001838904e209bc0608de7004a0e1c1ec83dd01f21e340bd8d89037207340ed84b31eca042409485b9122500960218003009e1bb4021800304e2002c52b800d04de3ba46f380b9009e0e242c58f7700fa06141288101071a070c13c817109c6039a00ac0dd002e162c144810107bd0026001800d00fa002418883e11c42017a004c00b001a003c001859b0afa15e41368009063a162c03e801501120094170804d14310096001859b0b16003402780151b1a0224005824d0afa0f0411282e50bee009405884b30b22011c05a40258b16000c2cd800b001a0b942fb8a51063a0054044800f0afa15e4136800900fa09ec0f640158b16003c1368de70006166c005825103ba003418e857d0af2002403e8025069a005401e804d844207b201ec65704763722012c00f04da000c2cd800b001a15f4004803d007d00560ee834d0c2e006c05483b500d500266f3831d0b1601f40278a3b006a1e6c0d88197034609440ee80090266063430b80a9064e0ed46e483a88013165c79883cd014a0f4c1e780f48007003c027800b002a000c3cd857d147603ac2c58f77001a01f41c6817b001204441ac40098b16000c007804f0f3600347bb80350266012c3c64003802a000c72a80250012055c75c8e488013005401280031caa002c075858b1eee055c18d8eb908e60444004838d02f6028a012c04f00063954005801501d6162c7bb8e21001e003403e837b1fae0f741748155039a39a40bd85e31c920422001c00b002a15e42be858b1eee3884007804f05aa142c10880ad033e0944001806501123634349898705ae0a4c08240158b163ddc17240038006049c359400f802a003c2be834d004a0134172800d00fa002c2fb87fd025e040c028814f02f208e4109810680a31aa4006879f0b4a043463a404d804a003c2be834d001a0054030805b02760b9435487fd009a0e342d2817b014e1e7c086404d801a01f40a7824306e208e2012c00b002a083c1284015802a003403e800b00ca0934028805300ae04ec0b3802505c215f42bc83290c02273408380db0b8639bc13983110142051409c845f061900960b380510016093409d8053001a00940f384e5028a066412c402580a2002c126813b00ae008e17286a90bee1ff4083822d02f2043402680a6801b15f4021804f001a28ec35a8035004a1d4c03181eb0eda04dc305812d01aa3ddc21c83d301be020c32b80230a5e040c09a4083801a010c0278753006a00940f5812d00c604dc06a8f770872037c1e9800b05c217dc35480870afa106408d4063804a003401a804f0d6a15e42bf857d0086002c0f588610b9a04dc172812d0232047430080c71cc6084404180630cda0392031c36b07a6018a013c43901560b7c63a40258afa15e400680351c421ab40278043147615fc73588610eda04dc08b811d034a0ddc56482d1004a09b41928a430129003605b857d0086002c027800d14ae009c4b28089069a0944007806900960392034d0050d520b84067404b8016094402181ff0a7e395467a84130cd9009e034800b001a02dc21682250e4a19ca006c0b7085a03fc013800d0ffa08e4297803d00160114305822506322ac45648103190a103c16e8bb4801b03fc2cc859b016e15e42bf857d0086013c005800d044202f41728e210c022a3c02589651fea047c00882110dad012e773812308ba12ac02540278b32))) (q (q (ReplayFast.packedGroup 6 0x3e02581e708062322003c0090032011c2168017001e06fc019801b00aa133c0048027000a0e1401a81bf11be00cc0058fb9069a3c4403e8007004614442828b6f0396061462689ab05da0de45de400f8012009c02c839b044a003a00bc019003e005c0148026803f011c00c842d006200dc004802700ba08941bf8059003a0094126801e806f011c00c88df1f7200241c28026805f00cc0df83851df900ae67f8b1d05a62f8a00cc047005601dc004802b001a01ac01380090032016402e8aeb177a0b4c6334019801200fc46f8fbf04a207fc03080190d0900b60d4819d005900ae023801501ee002200ac23511bd002600a8009008e005400e824d1d2200ac0378027044a00441cc814a805700ac00a835f025e00da015c02b002a1964095402b802a1634013886300530e6c03d40158016011c6438029002a011c1128c6f04062ef2014c0471675007e29981e4802b00540138029008e07e47df88df009a007a00ac029002a007c013804d07960b2a00fcd6d001609da00ac03b008e00a401f823511be00542e3882d005e23ac787821710990056023800b003e0054643401f804e0f840148047046a237c026808506a600ec16a802b09260c641e288c3126e254c72d83e3011d00560148047010a00ec16a802b002a007c1888071063200a4023823511be00ec01582d5002a013c017804d010a11341b48250809f23ac2f18356802b08d4005805d14ea005200fc02707c200a4023823511be0134005805d14ea00ec16a802b065e1cdc38a801f03020f1412b80ca803f009c1f0804d00d200f4027801f093e1c8c24484110e421b844a4401f865e1cdc38a873d0daa0614721808d00c6021c077801f03e6032c2fa89da807b014c0364015804e0f8446f882b00a2230c74785890b0200fc0af804d00d2017400582c90136015c01e89530b8e0c4400a82070509014e721893e807700a412a403785ca0a72014c027044a011c01483990736052a014c047001600ec13e80451d1e00fc01a8075049a00a462d8af9085a178c577402980ca06fc01480371ea900ee013858b005600441cd80470056162c01d8010805700fc005804b0d5a388407085890b0e237c041802b011201e4045807b037e019402980290de9022e1288f711f7d02263b786188107011c07088df009616247108082810f231c37088c4810b0e84165402b80560952041cfb914c208d2037c6ad00dd020601c82bc80f3002c045406f8016384a034c00b1fa5018e076808c80bf2604130405780160aea027c6a900160a6a00ac2d9002901361f980268047003413a4003801a000c034400d808e003401180f7000200ee112837f1f65008e006800311be08d4037868e801b001c006839b004d003600681a70336001c011802d8172094400185a1012e0fcc066806305c9008e04b82ea800f237c00681b3007200ec0cd81a706fe05a46b98f1108b6140c0038fbf00de016a003c00703ae11ac236801905210036001826b009e011c006804d004601f412888df1f7e3dc413c817f0282015a011c00d11be011c006804d04690036023804f044a0af413580030086168404b8fd30bda0164006805f00fa00b403c8099091e127c011400d86fe00c400685e3085a1d94012853105dd003600185ed06fe00bc03684c907ee00346458081177d00b602f837f05aa00b412680c3073602ea040c2cd19ae281c681407f8746000c1fd83a100f301f404c805f01e5013e000807910f500f6027803c80fb013c27b407b809e2b7203ac04f01ad01ae027814c80d3013c1b24065809e1a4a031c04f01a5017e027809c80b7013c47f4057809e07aa028c04f103900160278004809b013c4e1404b80160c3a022c00b1e2d010e026804b0086002c4c485890722057c03e804f12ea17b43528e13008a19842ab84c10016013c1b2834304ea094412a82690e0a1df2026c04b001617b4022849305460c44005862901a1010e352800b1c2601f4027812500a20134021405181c2012a021c043009e002c3528e130096267c0ac80f0809b002c7e982648097009c15c80450016010403e804f024a012c70884b71cce1a947098fd302b60f0a025c045057212dc733807d009e049400581410d4a237c41f808b05163ee2022c00b0576014402286a50016013c026865500fa03f44c4802712ea049435a8c050b160dbc77d804b00ae016c02c828a80af013401d805680b7002c709883711d610bc2db842913ae02cc1ce80e880a3014402282ea80a301440378033090d0146027800b00fa04940288075007607dc02bc6a500162564295817280a31a94005804d0caa384c0ad404d801607da025c00b063e0d52022c00b0082024c2d18fe28087002c020809314a500fe0058f0a807b011c4a9881d118a1ae201ac035009e0214013800b044a093c180803d03fa087a01ec04f010a08940f1807b008e2bdc2d540358056002c133402b804e00ac1fd804f03c500ae1fd86ad001600ac01a8f0b0b3e061c397836f02c100ae1fd83f507c21ab40058f0b0b3e061c39785871f22011c6198c31188230fc01e8225065a1ec43d7874b1b7e00ac59a8d99067230d201ec047009e019454d8aaf1146223c45687f2806b0fec04040278b42002e0a8800a804b042c3b285470f621ecc3a5870306821d6c5da4023977e2bb464582d318d1) (ReplayFast.packedGroup 3 0x16013800900b20fec0268003001a001c021806900ba001402f803d00550016004802d000700240068007004e010c0348005009a0fec02f800f13a6000c09080128007009c002800700120134007807300b20dfc0058ead0e7e000c126808100ba089405f827f0356151c3d587b31a8a1c0c17b80e317520d9c5ec400f801200340138005009a017c1fd837f000e3ab40218069044a00f40b540058012000c12680330016020400681bf000a0194011885d0eb2133c00780090066093403284cf00b6009c002800d000e00fc00882b1051200bc0248df30701001e0048007002e020412a40178012001c00e80390005)) (q (ReplayFast.packedGroup 2 0xf2c0134007800a01340008007008e0c447108021074d001e03b80050b1601140034005801635b413b8003800a00060018000800b009c0028041000f000c175400580ee03dc0238014800700740028009000e399c46f8003060500160018009001a001c0218027044a0dfc1fd8059000a01b4035807f02d5) (ReplayFast.packedGroup 1 0x1008e0014001800b000e2bac6378b3b177a321c101851f00ce0aba003c25b177900160028003001609f2002c007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27168 : (runProg 6 (evenMask 217) (s27168,get4 s27168 0) p27168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h82 h86 h88 h90 h96 h102 h108 h116 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4813 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u17 17),(R (R Z6274 u44 44) u108 108),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z2078 u102 102),(R (R Z7357 u44 44) u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u127 Z3057 127)⟩,⟨⟨Z190,(R (R Z5234 u26 26) u90 90),Z190,Z190⟩,⟨Z1130,(R (R Z6636 u44 44) u108 108),Z1130,Z1130⟩,⟨Z2326,(R Z7556 u88 88),Z2326,Z2326⟩,(R u127 Z3253 127)⟩,⟨⟨Z401,(R (R Z5576 u26 26) u90 90),Z401,Z401⟩,⟨Z1491,(R Z6836 u116 116),Z1491,Z1491⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3495⟩,⟨⟨(R u79 Z660 79),(R Z5974 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1819,Z7121,Z1819,Z1819⟩,Z2806,Z3706⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4875 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u81 81),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2128,Z7453,Z2128,Z2128⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u65 Z233 65),(R (R Z5281 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R (R Z6683 u44 44) u108 108),Z1247,Z1247⟩,⟨Z2360,(R Z7640 u116 116),Z2360,Z2360⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5756 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1536,(R (R Z6877 u44 44) u108 108),Z1536,Z1536⟩,(R u49 Z2549 49),Z3561⟩,⟨⟨Z708,(R Z6036 u82 82),Z708,Z708⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z7164 u44 44) u108 108) u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u120 (R (R Z2908 u88 88) u116 116) 120),Z3764⟩⟩,⟨⟨⟨Z88,(R (R Z5129 u38 38) u102 102),Z88,Z88⟩,⟨Z985,Z6494,Z985,Z985⟩,⟨Z2156,(R Z7510 u88 88),Z2156,Z2156⟩,Z3194⟩,⟨⟨(R u86 Z290 86),(R (R Z5473 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1369,Z6733,Z1369,Z1369⟩,⟨(R Z2396 u102 102),Z7698,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3341⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5798 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1736 u33 33),(R (R Z6977 u44 44) u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R Z2645 u116 116),Z3620⟩,⟨⟨(R u15 Z731 15),Z6139,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R (R (R Z7212 u82 82) u88 88) u116 116),Z1977,Z1977⟩,(R u113 Z2956 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5176,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),Z6566,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2188 u108 108),(R Z7529 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3222⟩,⟨⟨Z349,(R (R Z5544 u26 26) u90 90),Z349,Z349⟩,⟨Z1429,(R Z6776 u116 116),Z1429,Z1429⟩,⟨(R Z2475 u44 44),(R Z7751 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3420⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5845,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1796,Z7074,Z1796,Z1796⟩,(R u113 Z2739 113),Z3666⟩,⟨⟨(R u79 Z755 79),(R Z6204 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2030,(R Z7279 u82 82),Z2030,Z2030⟩,(R Z3013 u90 90),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4819 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,Z6326,Z948,Z948⟩,⟨(R Z2104 u33 33),Z7370,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3068⟩,⟨⟨Z194,Z5248,Z194,Z194⟩,⟨Z1167,Z6659,Z1167,Z1167⟩,⟨Z2342,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2342,Z2342⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5589 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1495,(R Z6845 u116 116),Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3501⟩,⟨⟨Z688,Z5994,Z688,Z688⟩,⟨Z1825,(R Z7134 u116 116),Z1825,Z1825⟩,(R u127 (R u120 Z2837 120) 127),Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5064 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,(R Z6398 u88 88),Z972,Z972⟩,⟨(R Z2134 u97 97),(R (R Z7479 u44 44) u108 108),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u63 Z3140 63)⟩,⟨⟨Z244,Z5296,Z244,Z244⟩,⟨Z1273,(R (R Z6688 u44 44) u108 108),Z1273,Z1273⟩,⟨(R Z2369 u38 38),(R (R Z7655 u44 44) u108 108),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨Z455,Z5770,Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6894,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2573 113),Z3579⟩,⟨⟨Z712,Z6062,Z712,Z712⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R (R Z7183 u44 44) u82 82) u108 108),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2912,Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5153,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,Z6534,Z989,Z989⟩,⟨Z2170,(R Z7514 u88 88),Z2170,Z2170⟩,Z3198⟩,⟨⟨(R u15 Z309 15),Z5495,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,Z6740,Z1376,Z1376⟩,⟨(R Z2400 u102 102),(R Z7715 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3359⟩,⟨⟨(R u15 Z525 15),(R (R Z5803 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7017 u44 44) u108 108),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2671,Z3637⟩,⟨⟨(R u79 Z742 79),(R (R Z6151 u44 44) u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2003,(R (R Z7235 u82 82) u116 116),Z2003,Z2003⟩,Z2977,Z3860⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5186,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1075 u81 81),(R (R Z6584 u44 44) u108 108),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2214 u44 44),(R Z7535 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3226⟩,⟨⟨Z369,(R (R Z5550 u26 26) u90 90),Z369,Z369⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6795 u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R (R Z2479 u16 16) u44 44),(R (R Z7759 u44 44) u108 108),(R (R Z2479 u16 16) u44 44),(R (R Z2479 u16 16) u44 44)⟩,Z3439⟩,⟨⟨Z618,Z5858,Z618,Z618⟩,⟨Z1800,(R Z7085 u88 88),Z1800,Z1800⟩,Z2750,Z3684⟩,⟨⟨(R u79 Z793 79),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2048,(R (R Z7290 u82 82) u116 116),Z2048,Z2048⟩,(R Z3017 u90 90),(R (R Z4754 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4829 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z952,Z6334,Z952,Z952⟩,⟨Z2110,(R (R (R Z7389 u44 44) u108 108) u116 116),Z2110,Z2110⟩,(R Z3094 u44 44)⟩,⟨⟨(R u1 Z207 1),Z5271,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1179 u88 88),Z6672,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R Z7566 u88 88),Z2347,Z2347⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5621 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,Z6854,Z1500,Z1500⟩,⟨Z2541,(R (R Z7826 u44 44) u108 108),Z2541,Z2541⟩,Z3524⟩,⟨⟨(R Z694 u16 16),(R (R Z6012 u44 44) u108 108),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1834,Z7143,Z1834,Z1834⟩,(R u127 Z2847 127),Z3745⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5090,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R (R Z6430 u44 44) u108 108),Z976,Z976⟩,⟨Z2142,(R Z7502 u88 88),Z2142,Z2142⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5309,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6713,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2380,(R (R Z7673 u44 44) u108 108),Z2380,Z2380⟩,Z3318⟩,⟨⟨(R Z484 u26 26),(R (R Z5789 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,(R u49 Z2597 49),Z3601⟩,⟨⟨Z716,(R (R Z6082 u44 44) u108 108),Z716,Z716⟩,⟨(R Z1897 u33 33),(R (R Z7203 u82 82) u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u49 Z2932 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5159 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6542,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2180,(R (R Z7519 u88 88) u116 116),Z2180,Z2180⟩,Z3208⟩,⟨⟨(R u79 Z331 79),(R (R Z5519 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,(R Z6749 u82 82),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7727 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3378⟩,⟨⟨(R u79 Z551 79),(R (R Z5810 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7030 u44 44) u108 108),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u49 Z2706 49),Z3644⟩,⟨⟨(R u79 Z746 79),(R Z6174 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2009,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2009,Z2009⟩,Z2992,Z3866⟩⟩,⟨⟨⟨Z174,(R (R Z5213 u38 38) u102 102),Z174,Z174⟩,⟨(R u86 Z1122 86),(R (R Z6611 u44 44) u108 108),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2237 u108 108),(R (R Z7543 u88 88) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3235 63)⟩,⟨⟨Z380,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z380,Z380⟩,⟨(R Z1470 u31 31),Z6818,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2503 u108 108),(R Z7766 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3460⟩,⟨⟨(R u79 Z645 79),Z5871,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1810,(R Z7091 u88 88),Z1810,Z1810⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3690⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R Z6219 u82 82),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2061,(R Z7311 u88 88),Z2061,Z2061⟩,(R u63 Z3035 63),(R (R Z4770 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4870 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,(R Z6366 u88 88),Z963,Z963⟩,⟨Z2116,(R (R Z7408 u88 88) u116 116),Z2116,Z2116⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u65 Z225 65),(R (R Z5277 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1190 32),(R (R (R Z6678 u44 44) u108 108) u116 116),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2352,Z7634,Z2352,Z2352⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z437 65),Z5649,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1516 32),Z6865,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2545 49),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3547⟩,⟨⟨Z704,Z6028,Z704,Z704⟩,⟨Z1851,(R (R Z7158 u44 44) u108 108),Z1851,Z1851⟩,(R u120 Z2888 120),Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5111 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z981,(R (R Z6474 u44 44) u108 108),Z981,Z981⟩,⟨Z2146,(R Z7506 u88 88),Z2146,Z2146⟩,(R u127 Z3165 127)⟩,⟨⟨(R u86 Z281 86),(R (R Z5427 u26 26) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1287 u81 81),Z6720,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2387,(R (R Z7680 u44 44) u108 108),Z2387,Z2387⟩,Z3325⟩,⟨⟨(R Z507 u76 76),(R (R Z5794 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1712,(R Z6949 u88 88),Z1712,Z1712⟩,(R u113 Z2633 113),Z3615⟩,⟨⟨Z720,Z6098,Z720,Z720⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7207 u82 82) u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u113 Z2947 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5164 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z6551 u44 44) u108 108),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2184 u108 108),(R Z7523 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3214⟩,⟨⟨(R u79 Z341 79),(R (R Z5525 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1401 32),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7738 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3413⟩,⟨⟨(R Z562 u76 76),Z5817,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1785,(R (R (R Z7048 u44 44) u82 82) u108 108),Z1785,Z1785⟩,(R u113 Z2731 113),Z3651⟩,⟨⟨(R u79 Z750 79),(R Z6190 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2024,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2024,Z2024⟩,Z3003,Z3875⟩⟩,⟨⟨⟨Z183,(R (R Z5225 u26 26) u90 90),Z183,Z183⟩,⟨(R (R u86 Z1126 86) u88 88),Z6624,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2295,(R (R Z7549 u88 88) u116 116),Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨Z392,(R (R Z5566 u26 26) u90 90),Z392,Z392⟩,⟨Z1480,Z6830,Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R (R Z7777 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3488⟩,⟨⟨(R u79 Z656 79),Z5954,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u97 97),Z7108,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u120 (R u86 Z2783 86) 120),Z3699⟩,⟨⟨Z922,(R Z6230 u82 82),Z922,Z922⟩,⟨(R u120 Z2066 120),Z7332,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u127 Z3049 127),Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4814 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z939 u17 17),(R (R Z6276 u44 44) u108 108),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2083,Z7362,Z2083,Z2083⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z191 u76 76),(R (R Z5238 u38 38) u102 102),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1153 u31 31),(R (R Z6654 u44 44) u108 108),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2327,(R (R (R Z7557 u44 44) u88 88) u108 108),Z2327,Z2327⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5577 u26 26) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1492,Z6839,Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z7793,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3496⟩,⟨⟨Z669,(R Z5976 u88 88),Z669,Z669⟩,⟨Z1821,Z7131,Z1821,Z1821⟩,(R u63 Z2824 63),Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4888,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u81 81),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2130 u97 97),(R (R Z7463 u44 44) u108 108),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3124⟩,⟨⟨(R u65 Z237 65),(R (R Z5283 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z6684 u44 44) u108 108),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2361,Z7646,Z2361,Z2361⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5757 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1546 86),(R Z6884 u82 82),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u49 Z2550 49),Z3572⟩,⟨⟨Z709,Z6042,Z709,Z709⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7166 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u120 (R Z2909 u88 88) 120),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5130,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,Z6498,Z986,Z986⟩,⟨Z2167,(R Z7511 u88 88),Z2167,Z2167⟩,Z3195⟩,⟨⟨(R Z295 u102 102),(R (R Z5477 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1370,(R Z6734 u88 88),Z1370,Z1370⟩,⟨Z2397,(R Z7702 u116 116),Z2397,Z2397⟩,Z3345⟩,⟨⟨Z512,(R (R Z5800 u38 38) u102 102),Z512,Z512⟩,⟨(R (R Z1737 u33 33) u38 38),Z6985,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R Z2668 u56 56),Z3632⟩,⟨⟨(R u15 Z734 15),Z6146,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1978,(R (R Z7214 u82 82) u88 88),Z1978,Z1978⟩,(R u113 Z2958 113),Z3848⟩⟩,⟨⟨⟨Z139,Z5177,Z139,Z139⟩,⟨(R u86 Z1053 86),Z6568,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2189,(R Z7530 u88 88),Z2189,Z2189⟩,Z3223⟩,⟨⟨Z353,(R (R Z5545 u26 26) u90 90),Z353,Z353⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6788 u44 44) u108 108),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2476 u16 16) u44 44),(R (R Z7754 u44 44) u108 108),(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,Z3432⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5848,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1797,Z7080,Z1797,Z1797⟩,(R u113 Z2743 113),Z3668⟩,⟨⟨(R u79 Z757 79),(R Z6210 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2035,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2035,Z2035⟩,(R Z3014 u90 90),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4820 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z949,(R (R Z6330 u44 44) u108 108),Z949,Z949⟩,⟨(R Z2105 u33 33),Z7375,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3071⟩,⟨⟨(R u1 Z200 1),(R (R Z5249 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z6660,Z1168,Z1168⟩,⟨Z2343,(R (R Z7561 u88 88) u116 116),Z2343,Z2343⟩,(R u127 Z3258 127)⟩,⟨⟨Z406,(R (R Z5608 u38 38) u102 102),Z406,Z406⟩,⟨Z1496,Z6849,Z1496,Z1496⟩,⟨(R u113 Z2531 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨Z689,Z6008,Z689,Z689⟩,⟨Z1828,Z7136,Z1828,Z1828⟩,(R u127 (R u120 Z2840 120) 127),Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5067,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,Z6410,Z973,Z973⟩,⟨(R Z2135 u97 97),(R Z7490 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3151 127)⟩,⟨⟨Z247,Z5299,Z247,Z247⟩,⟨Z1274,Z6700,Z1274,Z1274⟩,⟨Z2375,(R (R Z7662 u44 44) u108 108),Z2375,Z2375⟩,(R u127 Z3296 127)⟩,⟨⟨Z459,Z5779,Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6896 u44 44) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2575 113),Z3589⟩,⟨⟨Z713,Z6066,Z713,Z713⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z7185 u82 82) u116 116),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u49 Z2920 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5155,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z990,Z6536,Z990,Z990⟩,⟨Z2171,(R Z7515 u88 88),Z2171,Z2171⟩,Z3199⟩,⟨⟨(R u15 Z317 15),Z5505,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1382,(R (R Z6743 u44 44) u108 108),Z1382,Z1382⟩,⟨Z2401,(R (R Z7723 u44 44) u108 108),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R u15 Z530 15),(R (R Z5806 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1760 u97 97) u102 102),Z7018,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R Z2672 u56 56),Z3639⟩,⟨⟨(R u79 Z743 79),(R (R Z6152 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2004,(R (R (R Z7243 u44 44) u82 82) u108 108),Z2004,Z2004⟩,Z2986,Z3861⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5189,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u86 Z1110 86),(R Z6590 u116 116),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2229,(R (R Z7536 u88 88) u116 116),Z2229,Z2229⟩,Z3227⟩,⟨⟨Z372,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z372,Z372⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z6801 u44 44) u88 88) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2495,(R (R (R Z7760 u44 44) u108 108) u116 116),Z2495,Z2495⟩,Z3452⟩,⟨⟨(R u15 Z621 15),Z5859,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1801,(R Z7086 u88 88),Z1801,Z1801⟩,Z2753,Z3686⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z6215 u44 44) u82 82) u108 108),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z2051 u38 38) u56 56),(R (R Z7291 u82 82) u116 116),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,(R u63 Z3023 63),Z4756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4859 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z6346,Z953,Z953⟩,⟨Z2112,(R Z7400 u88 88),Z2112,Z2112⟩,(R Z3096 u44 44)⟩,⟨⟨(R u1 Z212 1),Z5273,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),(R (R Z6674 u44 44) u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,(R (R Z7573 u44 44) u108 108),Z2348,Z2348⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5623 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1503 32),(R (R Z6858 u44 44) u108 108),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2542 49),(R (R Z7833 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3525⟩,⟨⟨(R Z695 u16 16),(R Z6018 u116 116),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1837,Z7150,Z1837,Z1837⟩,(R u127 Z2849 127),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5103 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R (R Z6432 u44 44) u108 108),Z977,Z977⟩,⟨Z2143,(R Z7503 u88 88),Z2143,Z2143⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5419 u26 26) u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6714 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2381,Z7677,Z2381,Z2381⟩,Z3320⟩,⟨⟨Z492,(R (R Z5790 u38 38) u102 102),Z492,Z492⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z6927 u44 44) u108 108),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,(R u49 Z2598 49),Z3602⟩,⟨⟨Z717,(R (R Z6083 u44 44) u108 108),Z717,Z717⟩,⟨Z1911,(R (R Z7204 u82 82) u88 88),Z1911,Z1911⟩,(R u113 Z2940 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5160 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6546,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2181,(R Z7520 u88 88),Z2181,Z2181⟩,Z3209⟩,⟨⟨(R u79 Z334 79),(R (R Z5520 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,(R (R Z6750 u82 82) u88 88),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7734,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3380⟩,⟨⟨(R u79 Z555 79),(R (R Z5812 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R (R Z7039 u82 82) u88 88),Z1765,Z1765⟩,(R u49 Z2707 49),Z3645⟩,⟨⟨(R u79 Z747 79),(R (R Z6178 u82 82) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2010,(R Z7253 u82 82),Z2010,Z2010⟩,Z2994,Z3868⟩⟩,⟨⟨⟨Z177,Z5215,Z177,Z177⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z6612 u44 44) u108 108),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2238 u108 108),(R Z7544 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3239 63)⟩,⟨⟨Z383,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z383,Z383⟩,⟨(R Z1471 u31 31),Z6822,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2505 u108 108),(R Z7767 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3463⟩,⟨⟨(R u79 Z646 79),Z5879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1811,(R (R Z7092 u88 88) u116 116),Z1811,Z1811⟩,(R (R Z2778 u22 22) u38 38),Z3691⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6220 u82 82),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u120 Z2062 120),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u63 Z3036 63),Z4774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4871 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z964 u81 81),(R Z6372 u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2119,Z7423,Z2119,Z2119⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z226 65),(R (R Z5278 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1199 32),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2354,Z7636,Z2354,Z2354⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5753 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6866 u116 116),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2546 49),(R (R Z7845 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3550⟩,⟨⟨Z705,Z6030,Z705,Z705⟩,⟨Z1857,Z7159,Z1857,Z1857⟩,(R u120 Z2899 120),Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5114 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R (R Z6475 u44 44) u108 108),Z982,Z982⟩,⟨Z2153,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2153,Z2153⟩,(R u127 Z3166 127)⟩,⟨⟨Z284,(R (R Z5430 u26 26) u90 90),Z284,Z284⟩,⟨Z1341,(R (R Z6726 u44 44) u108 108),Z1341,Z1341⟩,⟨Z2390,(R (R Z7681 u44 44) u108 108),Z2390,Z2390⟩,Z3326⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5795 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R (R Z6954 u44 44) u88 88) u108 108),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u113 Z2634 113),Z3616⟩,⟨⟨Z721,(R Z6102 u82 82),Z721,Z721⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z7208 u82 82) u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u113 Z2952 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5168,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z6552 u44 44) u108 108),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2185 u108 108),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3215⟩,⟨⟨(R u79 Z343 79),(R (R Z5528 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1404 12),(R (R Z6761 u82 82) u116 116),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7743 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3415⟩,⟨⟨(R u12 Z567 12),Z5827,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1786 u33 33),(R Z7049 u82 82),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u113 Z2732 113),Z3661⟩,⟨⟨(R u79 Z751 79),(R Z6192 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2027,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2027,Z2027⟩,Z3005,Z3876⟩⟩,⟨⟨⟨Z186,(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),Z186,Z186⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6626,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2300,(R Z7550 u88 88),Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨Z394,(R (R Z5568 u26 26) u90 90),Z394,Z394⟩,⟨Z1481,Z6832,Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z7779 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨(R u79 Z657 79),Z5959,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u97 97),Z7112,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u120 Z2790 120),Z3701⟩,⟨⟨Z934,(R Z6232 u82 82),Z934,Z934⟩,⟨(R u120 Z2073 120),(R (R Z7338 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u127 Z3050 127),Z4803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4816 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u17 17),Z6310,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2084,(R (R Z7365 u44 44) u108 108),Z2084,Z2084⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z192 u76 76),Z5243,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1154 u31 31),(R (R Z6655 u44 44) u108 108),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2328,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z2328,Z2328⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5580 u26 26) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1493,Z6841,Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3498⟩,⟨⟨Z671,Z5978,Z671,Z671⟩,⟨Z1822,(R (R Z7132 u44 44) u108 108),Z1822,Z1822⟩,(R u63 Z2826 63),Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5059 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,(R (R Z6390 u88 88) u116 116),Z970,Z970⟩,⟨(R Z2131 u97 97),Z7466,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5284 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z6686 u44 44) u108 108),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2364,(R (R Z7647 u44 44) u108 108),Z2364,Z2364⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5759 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6887 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u49 Z2551 49),Z3575⟩,⟨⟨Z710,(R Z6046 u88 88),Z710,Z710⟩,⟨(R (R Z1870 u108 108) u116 116),Z7169,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u120 (R (R Z2910 u88 88) u116 116) 120),Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5132,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z987,(R (R Z6514 u44 44) u108 108),Z987,Z987⟩,⟨Z2168,(R Z7512 u88 88),Z2168,Z2168⟩,Z3196⟩,⟨⟨Z300,Z5484,Z300,Z300⟩,⟨Z1371,Z6735,Z1371,Z1371⟩,⟨(R Z2398 u102 102),(R (R Z7713 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3352⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5801 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1752,(R (R Z6987 u44 44) u108 108),Z1752,Z1752⟩,(R Z2669 u56 56),Z3633⟩,⟨⟨(R u15 Z735 15),Z6147,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1990,(R Z7227 u82 82),Z1990,Z1990⟩,Z2961,Z3849⟩⟩,⟨⟨⟨Z141,Z5179,Z141,Z141⟩,⟨(R u86 Z1057 86),(R (R Z6582 u44 44) u108 108),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2211 u44 44),(R Z7531 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3224⟩,⟨⟨Z365,(R (R Z5546 u26 26) u90 90),Z365,Z365⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6791,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2477 u16 16) u44 44),Z7755,(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,Z3434⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5852,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1798,(R Z7083 u88 88),Z1798,Z1798⟩,(R u113 Z2744 113),Z3670⟩,⟨⟨(R u79 Z786 79),(R Z6211 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2037,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),Z2037,Z2037⟩,(R Z3015 u90 90),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4822 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z950,(R (R Z6331 u44 44) u108 108),Z950,Z950⟩,⟨(R Z2107 u33 33),(R (R Z7378 u44 44) u108 108),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3082⟩,⟨⟨(R u1 Z201 1),(R (R Z5268 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z6662 u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,(R Z7562 u88 88),Z2344,Z2344⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5618 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1497,(R (R Z6851 u44 44) u108 108),Z1497,Z1497⟩,⟨(R u113 Z2534 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3519⟩,⟨⟨Z690,(R (R Z6010 u44 44) u108 108),Z690,Z690⟩,⟨Z1830,Z7137,Z1830,Z1830⟩,(R u127 (R u120 Z2841 120) 127),Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5069,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z6412,Z974,Z974⟩,⟨Z2136,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2136,Z2136⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z268 u22 22),Z5302,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1277,(R Z6706 u116 116),Z1277,Z1277⟩,⟨Z2377,Z7665,Z2377,Z2377⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R u12 Z463 12),Z5785,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u32 Z1617 32),(R (R Z6903 u82 82) u88 88),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R (R Z2593 u82 82) u116 116),Z3591⟩,⟨⟨Z714,Z6070,Z714,Z714⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z7188 u82 82) u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u49 Z2921 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5157 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,Z6538,Z1004,Z1004⟩,⟨Z2172,(R (R (R Z7517 u44 44) u88 88) u108 108),Z2172,Z2172⟩,Z3200⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,Z6746,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3375⟩,⟨⟨(R u15 Z531 15),(R (R Z5807 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7027 u44 44) u108 108),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R Z2673 u56 56),Z3641⟩,⟨⟨(R u79 Z744 79),Z6162,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2006,(R Z7244 u82 82),Z2006,Z2006⟩,(R Z2989 u26 26),Z3863⟩⟩,⟨⟨⟨Z164,(R (R Z5208 u26 26) u90 90),Z164,Z164⟩,⟨(R u86 Z1111 86),Z6608,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2230,(R Z7537 u88 88),Z2230,Z2230⟩,Z3228⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1447,(R Z6802 u88 88),Z1447,Z1447⟩,⟨(R Z2501 u108 108),(R (R Z7762 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3456⟩,⟨⟨(R u15 Z622 15),Z5864,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,(R Z7087 u88 88),Z1808,Z1808⟩,(R (R Z2775 u22 22) u56 56),Z3688⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z6216 u44 44) u82 82) u108 108),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7308 u88 88),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u63 Z3024 63),(R (R Z4759 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4868 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R Z6354 u88 88),Z960,Z960⟩,⟨Z2113,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2113,Z2113⟩,Z3101⟩,⟨⟨(R u1 Z213 1),Z5275,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R (R Z6675 u44 44) u108 108),Z1181,Z1181⟩,⟨Z2349,(R (R Z7618 u44 44) u108 108),Z2349,Z2349⟩,Z3264⟩,⟨⟨(R u1 Z426 1),(R (R Z5624 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1504 32),(R Z6860 u116 116),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2543 49),(R (R Z7836 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536⟩,⟨⟨Z702,Z6022,Z702,Z702⟩,⟨Z1845,(R (R Z7153 u44 44) u108 108),Z1845,Z1845⟩,(R u127 Z2850 127),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5105 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z6454,Z979,Z979⟩,⟨Z2144,(R Z7504 u88 88),Z2144,Z2144⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6717 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2384,(R (R Z7678 u44 44) u108 108),Z2384,Z2384⟩,Z3322⟩,⟨⟨Z503,(R (R Z5791 u38 38) u102 102),Z503,Z503⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),(R Z6947 u88 88),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,(R u49 Z2610 49),Z3613⟩,⟨⟨Z718,(R (R Z6084 u44 44) u108 108),Z718,Z718⟩,⟨Z1912,(R (R Z7205 u82 82) u88 88),Z1912,Z1912⟩,(R u113 Z2943 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5161 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6548,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2182,(R Z7521 u88 88),Z2182,Z2182⟩,Z3210⟩,⟨⟨(R u79 Z335 79),(R (R Z5522 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,(R Z6752 u82 82),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7736 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3397⟩,⟨⟨(R u79 Z556 79),(R (R Z5813 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1770,(R Z7043 u82 82),Z1770,Z1770⟩,(R u49 Z2719 49),Z3647⟩,⟨⟨(R u79 Z748 79),(R (R Z6180 u82 82) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,(R (R Z7254 u82 82) u116 116),Z2015,Z2015⟩,Z2997,Z3873⟩⟩,⟨⟨⟨Z179,(R (R Z5222 u26 26) u90 90),Z179,Z179⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6616,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R Z2240 u108 108),(R (R (R Z7547 u44 44) u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z386,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z386,Z386⟩,⟨Z1478,(R (R Z6824 u44 44) u108 108),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R (R Z7771 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3465⟩,⟨⟨(R u79 Z647 79),(R (R Z5935 u44 44) u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u97 97),(R Z7093 u88 88),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3696⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z6222 u82 82) u116 116),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u120 Z2064 120),(R (R Z7317 u88 88) u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u63 Z3037 63),(R (R Z4775 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4872 u38 38) u102 102),Z35,Z35⟩,⟨(R Z965 u81 81),(R Z6380 u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2121,(R (R Z7429 u44 44) u108 108),Z2121,Z2121⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u65 Z227 65),(R (R Z5279 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R (R Z6680 u44 44) u108 108) u116 116),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2355,(R (R Z7638 u44 44) u108 108),Z2355,Z2355⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5754 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1534 86),(R (R Z6874 u44 44) u108 108),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2547 49),(R (R (R Z7847 u44 44) u108 108) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3553⟩,⟨⟨Z706,(R Z6034 u82 82),Z706,Z706⟩,⟨(R (R Z1865 u108 108) u116 116),Z7162,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u120 (R Z2906 u116 116) 120),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5118 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,(R (R Z6476 u44 44) u108 108),Z983,Z983⟩,⟨Z2154,(R Z7508 u88 88),Z2154,Z2154⟩,Z3175⟩,⟨⟨(R u86 Z285 86),Z5453,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1364 u31 31),Z6727,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2393,(R (R Z7692 u44 44) u108 108),Z2393,Z2393⟩,Z3327⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5796 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z6955 u88 88),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,(R u113 Z2635 113),Z3618⟩,⟨⟨Z722,Z6110,Z722,Z722⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u113 Z2953 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5173,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z6558 u116 116),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2186 u108 108),(R Z7527 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3220⟩,⟨⟨(R u79 Z344 79),(R (R Z5531 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 (R u12 Z1411 12) 32),(R Z6762 u82 82),(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨Z2454,(R (R Z7749 u44 44) u108 108),Z2454,Z2454⟩,Z3417⟩,⟨⟨(R u12 Z579 12),Z5833,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1788 u33 33),Z7060,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u113 Z2733 113),Z3663⟩,⟨⟨(R u79 Z752 79),(R Z6194 u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2028,(R (R (R Z7273 u44 44) u82 82) u108 108),Z2028,Z2028⟩,Z3008,Z3878⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5229 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6628,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2318,(R (R (R Z7552 u44 44) u88 88) u108 108),Z2318,Z2318⟩,(R u127 Z3251 127)⟩,⟨⟨Z397,(R (R Z5571 u26 26) u90 90),Z397,Z397⟩,⟨Z1483,(R (R Z6834 u44 44) u108 108),Z1483,Z1483⟩,⟨(R u49 Z2515 49),(R (R Z7782 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3491⟩,⟨⟨(R u79 Z658 79),(R Z5962 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1817 u97 97),(R (R Z7113 u44 44) u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u120 (R u86 Z2792 86) 120),Z3703⟩,⟨⟨Z935,(R Z6240 u88 88),Z935,Z935⟩,⟨(R u120 Z2075 120),(R Z7340 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u127 Z3051 127),(R (R Z4804 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u17 17),Z6322,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2096,Z7368,Z2096,Z2096⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z193 u76 76),Z5245,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1155 u31 31),(R (R Z6656 u44 44) u108 108),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2329,(R (R (R Z7559 u44 44) u88 88) u108 108),Z2329,Z2329⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z5583 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1494,(R (R Z6843 u44 44) u108 108),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R (R Z7808 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3500⟩,⟨⟨Z676,Z5990,Z676,Z676⟩,⟨Z1824,Z7133,Z1824,Z1824⟩,(R u127 (R u120 Z2834 120) 127),Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5063,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R Z6396 u88 88),Z971,Z971⟩,⟨(R Z2133 u97 97),(R (R Z7469 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z239 65),Z5288,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z6687 u44 44) u108 108),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2367,Z7651,Z2367,Z2367⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5760 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6891,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2572 113),Z3578⟩,⟨⟨Z711,Z6050,Z711,Z711⟩,⟨Z1871,(R (R Z7174 u82 82) u88 88),Z1871,Z1871⟩,(R u120 (R (R Z2911 u88 88) u116 116) 120),Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5148 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,(R Z6522 u116 116),Z988,Z988⟩,⟨Z2169,(R Z7513 u88 88),Z2169,Z2169⟩,Z3197⟩,⟨⟨(R u15 Z308 15),Z5486,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,Z6739,Z1375,Z1375⟩,⟨(R Z2399 u102 102),Z7714,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3357⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5802 u38 38) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1753,(R (R Z6996 u44 44) u108 108),Z1753,Z1753⟩,(R Z2670 u56 56),Z3635⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R (R Z6150 u44 44) u108 108),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨Z2002,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2002,Z2002⟩,Z2965,Z3854⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5183,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u86 Z1058 86),(R (R Z6583 u44 44) u108 108),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2212 u44 44),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3225⟩,⟨⟨Z366,(R (R Z5547 u26 26) u90 90),Z366,Z366⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6794 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2478 u16 16),Z7758,(R Z2478 u16 16),(R Z2478 u16 16)⟩,Z3437⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5853,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1799,(R Z7084 u88 88),Z1799,Z1799⟩,(R u113 Z2745 113),Z3683⟩,⟨⟨(R u79 Z788 79),(R Z6212 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2039,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2039,Z2039⟩,(R Z3016 u90 90),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4825 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z951,(R (R Z6332 u44 44) u108 108),Z951,Z951⟩,⟨(R Z2108 u33 33),(R (R Z7388 u44 44) u108 108),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3086⟩,⟨⟨(R u1 Z206 1),Z5269,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),Z6670,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R Z7563 u88 88),Z2345,Z2345⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5620 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R Z6853 u116 116),Z1499,Z1499⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3521⟩,⟨⟨Z691,(R (R Z6011 u44 44) u108 108),Z691,Z691⟩,⟨Z1831,(R (R Z7140 u44 44) u108 108),Z1831,Z1831⟩,(R u127 Z2846 127),Z3743⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5088 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z975,Z6428,Z975,Z975⟩,⟨Z2141,(R Z7501 u88 88),Z2141,Z2141⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5308,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,Z6710,Z1280,Z1280⟩,⟨Z2378,(R (R Z7668 u44 44) u108 108),Z2378,Z2378⟩,Z3317⟩,⟨⟨(R u12 Z472 12),Z5788,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z6907 u82 82),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,Z2594,Z3596⟩,⟨⟨Z715,Z6078,Z715,Z715⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R (R Z7197 u44 44) u82 82) u108 108),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u49 Z2930 49),Z3795⟩⟩,⟨⟨⟨Z113,(R (R Z5158 u38 38) u102 102),Z113,Z113⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6540,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2179,(R Z7518 u88 88),Z2179,Z2179⟩,Z3201⟩,⟨⟨(R u79 Z328 79),(R (R Z5514 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,(R Z6748 u82 82),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7726 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3376⟩,⟨⟨(R u79 Z550 79),(R (R Z5809 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1762 u97 97),(R (R (R Z7028 u44 44) u108 108) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2700,Z3642⟩,⟨⟨(R u79 Z745 79),Z6166,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2007,(R Z7251 u82 82),Z2007,Z2007⟩,(R Z2990 u26 26),Z3864⟩⟩,⟨⟨⟨Z173,Z5212,Z173,Z173⟩,⟨(R u86 Z1112 86),(R (R Z6610 u44 44) u108 108),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2236 u108 108),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3229⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1452,(R (R Z6803 u88 88) u116 116),Z1452,Z1452⟩,⟨(R Z2502 u108 108),Z7765,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3458⟩,⟨⟨(R u15 Z634 15),Z5865,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,(R (R (R Z7090 u44 44) u88 88) u108 108),Z1809,Z1809⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3689⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R Z6218 u82 82),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7309 u88 88),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u63 Z3025 63),Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4869 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R Z6362 u88 88),Z961,Z961⟩,⟨Z2115,(R Z7407 u88 88),Z2115,Z2115⟩,Z3110⟩,⟨⟨(R u65 Z221 65),Z5276,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1187 32),(R (R Z6676 u44 44) u108 108),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2351,Z7633,Z2351,Z2351⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z434 65),Z5642,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,(R (R Z6864 u44 44) u108 108),Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z7839,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3546⟩,⟨⟨Z703,Z6026,Z703,Z703⟩,⟨Z1848,Z7154,Z1848,Z1848⟩,(R u127 Z2852 127),Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,Z6458,Z980,Z980⟩,⟨Z2145,(R Z7505 u88 88),Z2145,Z2145⟩,(R u127 Z3164 127)⟩,⟨⟨(R u86 Z276 86),(R (R Z5424 u26 26) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6719,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2386,(R (R (R Z7679 u44 44) u108 108) u116 116),Z2386,Z2386⟩,Z3324⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5792 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),(R Z6948 u88 88),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩,(R u113 Z2632 113),Z3614⟩,⟨⟨Z719,(R Z6090 u116 116),Z719,Z719⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z7206 u82 82) u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u113 Z2946 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5163 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R (R Z6550 u44 44) u108 108),Z1023,Z1023⟩,⟨(R Z2183 u108 108),(R Z7522 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3211⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R Z6755 u82 82),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7737,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3412⟩,⟨⟨(R u79 Z557 79),(R (R Z5816 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1783,(R Z7047 u82 82),Z1783,Z1783⟩,(R u113 Z2727 113),Z3649⟩,⟨⟨(R u79 Z749 79),(R Z6184 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,(R Z7255 u82 82),Z2016,Z2016⟩,Z3002,Z3874⟩⟩,⟨⟨⟨Z180,(R (R Z5223 u26 26) u90 90),Z180,Z180⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6622,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2241,(R Z7548 u88 88),Z2241,Z2241⟩,(R u127 Z3248 127)⟩,⟨⟨Z390,(R (R Z5562 u26 26) u90 90),Z390,Z390⟩,⟨Z1479,(R Z6826 u116 116),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z7774,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3467⟩,⟨⟨(R u79 Z648 79),(R Z5943 u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u97 97),(R Z7094 u88 88),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u120 Z2781 120),Z3697⟩,⟨⟨Z917,(R Z6226 u82 82),Z917,Z917⟩,⟨Z2065,(R Z7318 u88 88),Z2065,Z2065⟩,(R u127 Z3045 127),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4874 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u81 81),(R (R (R Z6382 u44 44) u88 88) u108 108),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2125,(R (R Z7448 u44 44) u108 108),Z2125,Z2125⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R u65 Z232 65),(R (R Z5280 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z6682 u44 44) u108 108),Z1235,Z1235⟩,⟨Z2358,Z7639,Z2358,Z2358⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5755 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1535 86),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u49 Z2548 49),Z3555⟩,⟨⟨Z707,(R Z6035 u82 82),Z707,Z707⟩,⟨(R Z1867 u116 116),(R (R Z7163 u44 44) u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u120 (R (R Z2907 u88 88) u116 116) 120),Z3763⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5128,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z984,(R Z6482 u116 116),Z984,Z984⟩,⟨Z2155,(R (R Z7509 u88 88) u116 116),Z2155,Z2155⟩,Z3177⟩,⟨⟨(R u86 Z287 86),(R (R Z5464 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1366 u31 31),(R Z6731 u82 82),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2395 u102 102),Z7693,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3333⟩,⟨⟨(R Z510 u90 90),(R (R Z5797 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6975,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u113 Z2636 113),Z3619⟩,⟨⟨Z723,Z6130,Z723,Z723⟩,⟨(R Z1923 u97 97),(R (R Z7211 u82 82) u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u113 Z2955 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5174,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),Z6562,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2187,(R (R Z7528 u88 88) u116 116),Z2187,Z2187⟩,Z3221⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z5542 u26 26) u38 38) u90 90) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z6767,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,⟨Z2468,Z7750,Z2468,Z2468⟩,Z3418⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5834,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1789 u33 33),Z7066,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2738 113),Z3665⟩,⟨⟨(R u79 Z754 79),(R Z6196 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R Z7274 u82 82),Z2029,Z2029⟩,Z3012,Z3879⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5231 u26 26) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,(R (R Z6635 u44 44) u108 108),Z1129,Z1129⟩,⟨Z2319,(R Z7553 u88 88),Z2319,Z2319⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5573 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1490,Z6835,Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R (R Z7787 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3493⟩,⟨⟨(R u79 Z659 79),Z5970,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,Z7117,Z1818,Z1818⟩,(R u120 (R u86 Z2794 86) 120),Z3704⟩,⟨⟨Z936,Z6256,Z936,Z936⟩,⟨(R u120 Z2076 120),(R (R Z7348 u44 44) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u127 Z3056 127),Z4806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27168 ok27168)
