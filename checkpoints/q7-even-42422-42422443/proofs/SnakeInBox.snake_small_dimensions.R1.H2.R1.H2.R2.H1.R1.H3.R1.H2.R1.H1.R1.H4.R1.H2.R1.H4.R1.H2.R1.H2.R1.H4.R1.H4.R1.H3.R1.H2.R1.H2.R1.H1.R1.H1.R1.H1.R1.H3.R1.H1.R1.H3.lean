import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 7674647256766074994708) (lf 57349)) (node (lf 12953329809) (lf 16913031292) (lf 9003074065242245660740) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 9298167914032467279916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 13556768842) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79174032212100) (lf 3391835) (lf 1098981670956531748) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 927833887449874456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178595473) (lf 123157516910646) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679251) (lf 936859785985917002) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 13087408144) (lf 1044928579018391594) (lf 10134659219)) (node (lf 31339638464533) (lf 8043555121041219354652) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 105012487716872) (lf 15101272279) (lf 15101272279)) (node (lf 16980598971) (lf 127552476479496) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 864786790463569966) (lf 127557845188696) (lf 12550643867)) (node (lf 68723570860061) (lf 100066832859176) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1004417076045676564) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 15570108428) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597575) (lf 3277107) (lf 1044916484390486036) (lf 1597575)) (node (lf 1368103) (lf 79168327057424) (lf 972891874896052304) (lf 1368103)) (node (lf 14698537163) (lf 9298023799943902789678) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 15838576735) (lf 16980517101) (lf 16980517101))) (node (node (lf 909820593553129611) (lf 3195235) (lf 1044949469739221028) (lf 909820593553129611)) (node (lf 12617883818) (lf 11677319192) (lf 12617883818) (lf 12617883818)) (node (lf 14698569875) (lf 119859653066816) (lf 14698569875) (lf 14698569875)) (node (lf 1675407238955417700) (lf 1099000918584492112) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10182836929063844724740) (lf 774708756574732316) (lf 14093533240) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 1008892084880834588) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 81370235961356) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 936823495458422792) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 548916) (lf 846774592655032370) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 123156577386536) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 12818251812) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 945864778902454284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 13153894436) (lf 4630683653)) (node (lf 31338833174565) (lf 8855220860888101011472) (lf 31338833174565) (lf 31338833174565)) (node (lf 15839346884) (lf 1008906378532012084) (lf 15839346884) (lf 15839346884)) (node (lf 16175194287) (lf 105015977410616) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3408241) (lf 103365233573926) (lf 9731956871)) (node (lf 1071961176664260750) (lf 927841584031383576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118761350267028) (lf 119861129461846) (lf 118761350267028) (lf 118761350267028)) (node (lf 7986667575) (lf 882780298318807048) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 92363473453096) (lf 108864805060676) (lf 14429642887)) (node (lf 31339638497305) (lf 9298023790048298139676) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555800657) (lf 111057050353676) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153060609606910140) (lf 294924) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 188431) (lf 1008906383028650038) (lf 114355383959608) (lf 188431)) (node (lf 1564859) (lf 981879282806980652) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 12819152934) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 118753430536204) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 97862709297188) (lf 13355835527)) (node (lf 15570641032) (lf 138548129792016) (lf 15570641032) (lf 15570641032)) (node (lf 8781650092566125297806) (lf 14630469684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 891820484734795844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697059465) (lf 3391869) (lf 936839988132839462) (lf 114908697059465)) (node (lf 1089973376620322978) (lf 16912449560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248887001) (lf 972852292208590856) (lf 17248887001) (lf 17248887001))) (node (node (lf 84628054144109948558278664) (lf 11543273516) (lf 115462277578826) (lf 84628054144109948558278664)) (node (lf 138001260044443) (lf 7895981175048344272936) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1004393986301149204) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 945847186716147724) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 981890282822516800) (lf 891816086486958140) (lf 1826959)) (node (lf 680003) (lf 105564659515436) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 93464864456746) (lf 15638241449) (lf 15638241449)) (node (lf 3440925) (lf 1044916484390027284) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 7674692292762348781588) (lf 155655)) (node (lf 319523) (lf 981902379597906006) (lf 7969930299621600002122) (lf 319523)) (node (lf 127007486173319) (lf 11677368366) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930605) (lf 14966980688) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 92368641532036) (lf 3277149) (lf 108857825738788) (lf 92368641532036)) (node (lf 33538124898341) (lf 94561490010136) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353681) (lf 105565599039546) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395719213236274) (lf 1004418179181199434) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013723795) (lf 92369915805720) (lf 114361155321906) (lf 12013723795)) (node (lf 64325524299813) (lf 783712100559470620) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961290) (lf 1004411577682149384) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 7969795155348894924808) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 13087653934) (lf 15838576732) (lf 12550627467)) (node (lf 35738221912093) (lf 9297978760649094119464) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 1004421474092253204) (lf 7315726437) (lf 7315726437)) (node (lf 2105569) (lf 97862709297164) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335443) (lf 3359035) (lf 909818389160312868) (lf 1335443)) (node (lf 100617059377319) (lf 702640710196887568) (lf 1044950569250947154) (lf 100617059377319)) (node (lf 14698504331) (lf 123156980039726) (lf 14698504331) (lf 14698504331)) (node (lf 139104127590573) (lf 105015306289202) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 1044950569250865188) (lf 9887580933094851559428)) (node (lf 15839232173) (lf 1135002771930857496) (lf 15839232173) (lf 15839232173)) (node (lf 8929206034056095482002) (lf 8043708263219759530048) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407238955302964) (lf 1098993770618060882) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 10537312389) (lf 107212853116956) (lf 15838576696) (lf 10537312389)) (node (lf 1107989974220161190) (lf 100066027552796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1567305453124927516) (lf 105014769303564) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672121417788) (lf 8707836055084459556872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638229) (lf 119859854393396) (lf 909830483788398648) (lf 103914654638229)) (node (lf 139100905906333) (lf 8855364989270316662824) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008067021611204) (lf 122608834625572) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3211529) (lf 945866977925742604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 14093533220) (lf 13221666949)) (node (lf 57728185999399) (lf 927820693310439440) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139599) (lf 927843783054671924) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 122609103093816) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3539313) (lf 115459861659686) (lf 13892706443)) (node (lf 32439284441139) (lf 12482723864) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154915709076) (lf 123159932829786) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023607) (lf 1062924286097981448) (lf 2023607) (lf 2023607))) (node (node (lf 31337759301653) (lf 11275624488) (lf 118760409858116) (lf 31337759301653)) (node (lf 32439015923739) (lf 123155772080156) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 115454224359436) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056863) (lf 107756703219724) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 864793393975787578) (lf 1062964968028782648) (lf 1319063)) (node (lf 11806208975238779568160) (lf 7084369473998944649260) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1004421475300212774) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 129749620588556) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 111055640920100) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 783712100156669976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 1008919572671742004) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 936856481008582724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114358941237384) (lf 3359103) (lf 103365502009386) (lf 114358941237384)) (node (lf 33538930286643) (lf 1135026961187029016) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571270) (lf 9298240000213807661152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135256306680024) (lf 7674593206973476683784) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 84628054252200188107194376) (lf 981891932693938220) (lf 134153975529546) (lf 84628054252200188107194376)) (node (lf 9224227824150619963546) (lf 783718697629237288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 860285395295158292) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 846770192460890124) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 13826023502) (lf 936852082760745020) (lf 2214830097)) (node (lf 1728707) (lf 9298023798844391161900) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 14966734898) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 9932570644) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 8560199058696801173524) (lf 1106053)) (node (lf 1400995) (lf 1080983768276009050) (lf 9002956974950468698186) (lf 1400995)) (node (lf 1035945575395639430) (lf 1135002771930906670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177963) (lf 14967046232) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033271307) (lf 3375457) (lf 972888576092618788) (lf 5033271307)) (node (lf 59927477723179) (lf 927836086473162776) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668972421186) (lf 9298023806540972556346) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 1062972121162809418) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 100066497314840) (lf 127555295051826) (lf 14161436819)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 945860934235734024) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084829) (lf 74772965163016) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15944730714125) (lf 1135014320159031342) (lf 134156257230956) (lf 15944730714125)) (node (lf 68723570810925) (lf 7600923341861002149928) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 1098983322371915796) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 114354578456588) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3350935) (lf 91265639432228) (lf 872488965)) (node (lf 127005875314855) (lf 92368640737296) (lf 1099005860212703324) (lf 127005875314855)) (node (lf 14027415749) (lf 8265105211006091182126) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 891817741525762098) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605188) (lf 3309929) (lf 1044953867785797668) (lf 9887652997286160605188)) (node (lf 11142328850567594852390) (lf 426008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400389) (lf 8855446067257749012544) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 129749620613212) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 864780749122306076) (lf 111063291478076) (lf 1677910023)) (node (lf 35737953558581) (lf 8264979100320919928860) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 778252) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 81367618715660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103364831715482) (lf 138549404860468) (lf 1062952873400696888) (lf 103364831715482)) (node (lf 9298023808194401632412) (lf 783720896652492844) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047274567) (lf 122609505796132) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 945870276460675084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 15838576676) (lf 2617319431)) (node (lf 57727112224777) (lf 100065222246416) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 1135009369000722484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 129757338239032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 3277173) (lf 129753513033766) (lf 1187857)) (node (lf 63225878437907) (lf 1008911876090232856) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426781003847) (lf 138553498501216) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 666607515399782408) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338296188949) (lf 1008898686447255592) (lf 134153572876356) (lf 31338296188949)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976446263456) (lf 118753631862796) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 909407) (lf 115454224138252) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 1008913531397734458) (lf 1098997064119550008) (lf 1269911)) (node (lf 11806492703664705568800) (lf 8855256905078282829868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621353597059760168) (lf 860285396771553322) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3326229) (lf 9932406804) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3227987) (lf 6174474276) (lf 13745036271621)) (node (lf 102815948431499) (lf 10469212184) (lf 102815948431499) (lf 102815948431499)) (node (lf 1513271053890756686) (lf 1008926169741606964) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 107758515617860) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 3539327) (lf 118758665027626) (lf 1204243)) (node (lf 33538661834789) (lf 7084306414808068325404) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 1004384089891045384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 9127264264) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107144219) (lf 1135001675037114412) (lf 127557308317776) (lf 6107144219)) (node (lf 35738222026797) (lf 837761893560385576) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876131) (lf 882810540257738772) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 12616957964) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346521) (lf 15033720928) (lf 7969939299124273365052) (lf 4362346521)) (node (lf 1459221259480481796) (lf 123156845821996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 12819333180) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 111060607123476) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 9002947938064399990804) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 1080987068958376032) (lf 9003056054142271029322) (lf 88255274414894044227608610)) (node (lf 12175256455500754599946) (lf 102266258800686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 15570821224) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624270987) (lf 3490145) (lf 1098989367538040868) (lf 13624270987)) (node (lf 59926403915789) (lf 95661001654296) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 8265105217603160948794) (lf 14698602707) (lf 14698602707)) (node (lf 16846315699) (lf 1004418179583852624) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496389) (lf 548888) (lf 13153894456) (lf 15944596496389)) (node (lf 93694038668630720082395158) (lf 10469408796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126021967331868826) (lf 1062954524547579912) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889492573) (lf 8560136001704948105224) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129237020685) (lf 107214597963828) (lf 1062947375842525234) (lf 51129237020685)) (node (lf 106115557187741) (lf 9298023796645367906344) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 778276) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 129749620293644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 846770192460890148) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 774698304234946576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129756332376260) (lf 864791188308672564) (lf 129756332376260) (lf 129756332376260)) (node (lf 7449731119) (lf 97862910967858) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3260781) (lf 129749620588580) (lf 3154255887)) (node (lf 131403384971431) (lf 123151745187864) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564237461) (lf 119860592590926) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 74769206706184) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 1134996726765027356) (lf 12617220156) (lf 5838921751)) (node (lf 35737953558553) (lf 7600923335263932383260) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 103360468844556) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 972858889278226444) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778273) (lf 963870386754863158) (lf 945866977925742648) (lf 778273)) (node (lf 516155) (lf 819749693805723692) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 6376095780) (lf 16577798375) (lf 16577798375)) (node (lf 3260685) (lf 115454895603724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 909824986230177828) (lf 10134560903)) (node (lf 15570641062) (lf 117657408552976) (lf 15570641062) (lf 15570641062)) (node (lf 131405532717255) (lf 1008911876090232884) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312605488510992464) (lf 936852082962071612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035172900632860393480) (lf 3449251) (lf 972868784883171366) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 14362001432) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 9298122896727891165262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577798361) (lf 74770549080072) (lf 16577798361) (lf 16577798361))) (node (node (lf 31338296188937) (lf 837764099630121004) (lf 13288308806) (lf 31338296188937)) (node (lf 138001394393259) (lf 774711498374479912) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 134155384815628) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 129749620129804) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 12886237248) (lf 7674728343549600366652) (lf 1237135)) (node (lf 140750441922720) (lf 7600896322462261133356) (lf 140750441922720) (lf 140750441922720)) (node (lf 132506789404841) (lf 891817740988891178) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490073) (lf 936830091722522644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061028098481635332) (lf 3424599) (lf 936852081955274788) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 774711497837576216) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101206735) (lf 1135030259721961524) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011597586640) (lf 936857586962661446) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5570207763) (lf 107212047810576) (lf 134151828045866) (lf 5570207763)) (node (lf 64324987412517) (lf 9297915703657241051164) (lf 64324987412517) (lf 64324987412517)) (node (lf 189121973370904) (lf 12818907144) (lf 189121973370904) (lf 189121973370904)) (node (lf 8255135803) (lf 114358336749576) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127819) (lf 107214061076526) (lf 14093615186) (lf 6107127819)) (node (lf 33539064504349) (lf 981877083783725096) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 909808494965243924) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 13959299084) (lf 8657969249) (lf 8657969249))) (node (node (lf 6510092321) (lf 16107044931) (lf 1044938474623041596) (lf 6510092321)) (node (lf 1613957) (lf 8265105209906579554348) (lf 1613957) (lf 1613957)) (node (lf 16040943787) (lf 14966882372) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 9932865556) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 936830091722686484) (lf 90117)) (node (lf 15100813457) (lf 981897981551394894) (lf 7748542346939895201862) (lf 15100813457)) (node (lf 12027736550504384708614) (lf 819750793317351470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 13959299135) (lf 1941613) (lf 1941613))) (node (node (lf 756683911430455428) (lf 3490139) (lf 909835981346619428) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 1008898681950502936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16175079633) (lf 131953610063926) (lf 16175079633) (lf 16175079633)) (node (lf 7852679219) (lf 936859779543466058) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 981891930814890000) (lf 11945836594) (lf 10403094675)) (node (lf 64325255864357) (lf 8264916049926136627228) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843417) (lf 860290892048072712) (lf 1843417) (lf 1843417)) (node (lf 16846315739) (lf 129751499767816) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 11677319203) (lf 129756868477016) (lf 14698127515)) (node (lf 35738221977645) (lf 7600878305864728363048) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990819) (lf 1004418175557320724) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 15838576652) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1062930883168403476) (lf 1204363)) (node (lf 30239724216359) (lf 864770297587499024) (lf 8560262142076933308496) (lf 30239724216359)) (node (lf 15772278987) (lf 113261375242286) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091565) (lf 16376127604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15944059559947) (lf 3228003) (lf 1098992666072973348) (lf 15944059559947)) (node (lf 129754989961386) (lf 927837185984806936) (lf 129754989961386) (lf 129754989961386)) (node (lf 16309182611) (lf 123158187999296) (lf 16309182611) (lf 16309182611)) (node (lf 1675407238955417652) (lf 1004421478253002834) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 10182836931262867980292) (lf 85765396914204) (lf 14496235576) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 1080949679992504348) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 122605478772748) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 8560226073697495678984) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280076) (lf 1597492) (lf 9002857882564526833714) (lf 85837127663781805736280076)) (node (lf 106115557073053) (lf 131952670539816) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 107764957872164) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 972886377069330444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 13288128548) (lf 4630814725)) (node (lf 22542605918217) (lf 819734300642934800) (lf 22542605918217) (lf 22542605918217)) (node (lf 15839396036) (lf 1135007169977434164) (lf 15839396036) (lf 15839396036)) (node (lf 16040943823) (lf 107764957872184) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3457393) (lf 107763280150566) (lf 11745239183)) (node (lf 1071961176664227982) (lf 1008906378532012056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154915823764) (lf 123159664394326) (lf 134154915823764) (lf 134154915823764)) (node (lf 2023667) (lf 945830694041518088) (lf 2023667) (lf 2023667))) (node (node (lf 14429905047) (lf 107213658423336) (lf 111063828348996) (lf 14429905047)) (node (lf 35737953443865) (lf 113260167282716) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095537232) (lf 122609103093772) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1139548161054703804) (lf 97859890610188) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 778255) (lf 1008913531129298998) (lf 1062963868517138488) (lf 778255)) (node (lf 1564855) (lf 1008900880973856812) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 14966636582) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 1062968266563715084) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 1098976173398310948) (lf 11208417415)) (node (lf 1400875) (lf 8265105194513416765456) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 15033172020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107217) (lf 1004411581708681284) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114909770817673) (lf 3416479) (lf 8560226090190170095654) (lf 114909770817673)) (node (lf 1089971177395601554) (lf 981897974504865816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804250415255) (lf 9298167937122211463254) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153056760913527000) (lf 1062924286098178056) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 84628054252200188107210772) (lf 13087637548) (lf 118760812511306) (lf 84628054252200188107210772)) (node (lf 7010609527555859234970) (lf 8043555127638289121320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1004396185324437524) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 91265639432204) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 1008911880586788928) (lf 7969903270327254335548) (lf 8191210140627507527822)) (node (lf 1614019) (lf 7600923344060025405484) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 1062972119015325738) (lf 16175145129) (lf 16175145129)) (node (lf 3490077) (lf 91269397528596) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 7969840197942238478356) (lf 155659)) (node (lf 352291) (lf 1008923977362178134) (lf 936859779342139466) (lf 352291)) (node (lf 1035945575865442498) (lf 963865983540690990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429734148749317144620) (lf 14094426194) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1138699) (lf 3293533) (lf 1098987168514752548) (lf 1138699)) (node (lf 24741897609229) (lf 819749693805658136) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 7600923351756606799930) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577896691) (lf 972888576562495562) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 94568939094040) (lf 115460666966066) (lf 14161207443)) (node (lf 64325524299797) (lf 7084333436405832597532) (lf 64325524299797) (lf 64325524299797)) (node (lf 104575551798932480008470554) (lf 909832137216704520) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846119099) (lf 846751500763332616) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 1008913530592428078) (lf 16375513180) (lf 14698111115)) (node (lf 68723839311917) (lf 7084387486198430908456) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 81370236551188) (lf 7852597349) (lf 7852597349)) (node (lf 2105537) (lf 1062947375842476044) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597587) (lf 3391803) (lf 936839987327189028) (lf 1597587)) (node (lf 96218610196615) (lf 85771570872336) (lf 1098993765584699474) (lf 96218610196615)) (node (lf 15772246155) (lf 131953073193006) (lf 15772246155) (lf 15772246155)) (node (lf 15906676909) (lf 122607492333618) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652990688889487364) (lf 3178857) (lf 1062964968028782628) (lf 9887652990688889487364)) (node (lf 1433647) (lf 100059182432280) (lf 1433647) (lf 1433647)) (node (lf 14564352197) (lf 8265105220901695832128) (lf 14564352197) (lf 14564352197)) (node (lf 16980549875) (lf 1099000918718709842) (lf 16980549875) (lf 16980549875))) (node (node (lf 85771907383428) (lf 819744752848519196) (lf 16375513144) (lf 85771907383428)) (node (lf 1107989974220161174) (lf 7084387479601361141788) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1567320846287716380) (lf 93464864047116) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792886373586534460) (lf 1062924286098636808) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 846764701413228692) (lf 123158389325876) (lf 936852081955274808) (lf 846764701413228692)) (node (lf 864795044787617948) (lf 8855446054063609479208) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 111057050353700) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 972888576092618764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 107762072748165) (lf 3342661) (lf 14496235556) (lf 107762072748165)) (node (lf 57727112241161) (lf 1008885487811067920) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556295) (lf 963872580610506804) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 122609505796152) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3391859) (lf 118758396592166) (lf 11745222791)) (node (lf 30240126951443) (lf 1135009369000722456) (lf 30240126951443) (lf 30240126951443)) (node (lf 1761367) (lf 131956025983066) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1098953083653816328) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346069) (lf 11274838056) (lf 13154091076) (lf 48929945346069)) (node (lf 67623924949035) (lf 131951865233436) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471083827036192) (lf 115455096930316) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007735) (lf 108856349065228) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 12483584058) (lf 1098993765584617528) (lf 1319055)) (node (lf 11806492703664705601592) (lf 7600878308063751618604) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 1099000915765919782) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 134148203970572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3244369) (lf 114354578456612) (lf 1122313)) (node (lf 102816082665643) (lf 85765396856856) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412305) (lf 1080977167783411764) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347153) (lf 945863680263340100) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114359947894926) (lf 3383707) (lf 107763548586026) (lf 114359947894926)) (node (lf 31339638579237) (lf 1080987063388209176) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 105012487356424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753999036632) (lf 7969741112153366380552) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1269787) (lf 1008900885470511148) (lf 115462680232016) (lf 1269787)) (node (lf 9224227823600260169882) (lf 95668786282536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1004400583371014164) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 1098971775351734284) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 14362894422) (lf 8560226102284798001212) (lf 4362346525)) (node (lf 1613893) (lf 113261241024556) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1564728) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 103364025614356) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 7969930269934786052116) (lf 1138821)) (node (lf 1466531) (lf 1080983770423492698) (lf 972888576361168970) (lf 1466531)) (node (lf 8486466157489704943750) (lf 7084369475098456277038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057873069) (lf 1564764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885902347) (lf 3408225) (lf 111056849027108) (lf 2885902347)) (node (lf 59926403964941) (lf 1008900880973791256) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470404365078690807826) (lf 123157785346106) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 1099000918181838922) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 105564055535640) (lf 129754318340146) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 819740897712701468) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407790235) (lf 1004418174752014344) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019293) (lf 1062924286098341896) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237069845) (lf 100059182432291) (lf 846774590507515954) (lf 51129237069845)) (node (lf 68723570810909) (lf 8043645199630836695080) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 1099000914557960212) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 115454224302092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1062940778772611108) (lf 1409359877)) (node (lf 127005875364007) (lf 7600815242275805528080) (lf 9003074085033454960744) (lf 127005875364007)) (node (lf 15906513099) (lf 8265123225404600696878) (lf 15906513099) (lf 15906513099)) (node (lf 7584211023) (lf 936846585403932722) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3342697) (lf 1062968266563715108) (lf 1171471)) (node (lf 11142328850567594852366) (lf 113254932578328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 9298167925027583557696) (lf 14161584277) (lf 14161584277)) (node (lf 2072821) (lf 1099005865245966440) (lf 2072821) (lf 2072821))) (node (node (lf 3691192343) (lf 13087506460) (lf 114361826410556) (lf 3691192343)) (node (lf 31339772813353) (lf 8855274910680699322396) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 97862910623756) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 909808493555515404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103364630364308) (lf 138551552344116) (lf 1098981670956531768) (lf 103364630364308)) (node (lf 1135011022429847708) (lf 6715398563727063498796) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274535) (lf 115454224359460) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 972891874627551244) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 16375513124) (lf 4764803079)) (node (lf 57728185999369) (lf 105562780467216) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300615) (lf 12885426228) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 134153237332024) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9346855575561) (lf 3309941) (lf 134151559610406) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 1080969471201902616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 138554572243056) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 7453151213295266594824) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 1134999476013858856) (lf 114362497499206) (lf 31337759285257)) (node (lf 103916399648939) (lf 8265105201110486532124) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564909216) (lf 6376095756) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 115457138689183988937637950) (lf 118753161674764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 1080971125435793466) (lf 129749620588600) (lf 1269903)) (node (lf 106115624304800) (lf 9297978762848117375020) (lf 106115624304800) (lf 106115624304800)) (node (lf 1621357445551800360) (lf 122606955462698) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3408153) (lf 81367618846740) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541129293829) (lf 3277139) (lf 127550328602660) (lf 22541129293829)) (node (lf 129205167038635) (lf 981870486713761816) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513262256791076880) (lf 1080983764853276724) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1085498367919587536) (lf 1044942872669577284) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 734172510832263184) (lf 11409260586) (lf 1543675923)) (node (lf 33538661834773) (lf 92369446043676) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777753) (lf 105012487553032) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 103363220307976) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959644179) (lf 1135014320024813612) (lf 129756331606096) (lf 3959644179)) (node (lf 35738222026781) (lf 864783491727261736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 882786897200971796) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 13153894412) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830169) (lf 15033983072) (lf 945859282015502396) (lf 6509830169)) (node (lf 1459221259480481796) (lf 131952938975276) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 12617244732) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 114359142055956) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 8560235087493820203028) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 7969939310119389642832) (lf 88255274378863047984037892)) (node (lf 12175328513094792527882) (lf 105564793733166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 15571083368) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 3514795) (lf 945870276460675108) (lf 11476885643)) (node (lf 59927477723149) (lf 819750793317302296) (lf 59927477723149) (lf 59927477723149)) (node (lf 16309215443) (lf 9298167921729048674362) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 114362027835472) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 1597464) (lf 13288128568) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 927827290380206108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331803290) (lf 1062972116733624328) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366109) (lf 891787499184635912) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 102265520603188) (lf 1098976173398360114) (lf 51131384569877)) (node (lf 139101174472891) (lf 113260972589096) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 1826852) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 134148203675660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 11945787428) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 94567664025616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13960298692) (lf 12214255668) (lf 13960298692) (lf 13960298692)) (node (lf 16175194347) (lf 1044940128856637490) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3342701) (lf 134148203970596) (lf 5301739535)) (node (lf 131403384971407) (lf 131948911951896) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443449493) (lf 123159127523406) (lf 16443449493) (lf 16443449493)) (node (lf 7986896983) (lf 9126903816) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 127555966140476) (lf 12282159251)) (node (lf 31339772715033) (lf 8043645193033766928412) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 107764957872140) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 81370034634764) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221207) (lf 963877534855512118) (lf 111056849027128) (lf 221207)) (node (lf 516151) (lf 837764092583641132) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 14966030372) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 1044950569250865164) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 936846584397053988) (lf 11208302727)) (node (lf 127554691580040) (lf 119856431841296) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532684431) (lf 1135012667535654964) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242064) (lf 105015977672764) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728588) (lf 3187075) (lf 91265639579686) (lf 10035389081661512728588)) (node (lf 133602945163411) (lf 14630469656) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748167) (lf 8265123242996786741326) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248985321) (lf 846751500763168776) (lf 17248985321) (lf 17248985321))) (node (node (lf 48932092911641) (lf 864785697394393132) (lf 129755660517446) (lf 48932092911641)) (node (lf 138001394393243) (lf 6715389554328785485864) (lf 138001394393243) (lf 138001394393243)) (node (lf 876645) (lf 105013292859412) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 134148203511820) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 12885450816) (lf 7969876248729490063420) (lf 1564823)) (node (lf 565315) (lf 8264979109117012951084) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 936853737262678058) (lf 15638257833) (lf 15638257833)) (node (lf 3522841) (lf 945837291111481364) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454791) (lf 3211609) (lf 972880879511109668) (lf 92918464454791)) (node (lf 129204361715851) (lf 92362466721816) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174948559) (lf 105565330604086) (lf 16174948559) (lf 16174948559)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 878301992559493136) (lf 6936777505910978658346) (lf 3422773267)) (node (lf 64324987412501) (lf 774704901304713244) (lf 64324987412501) (lf 64324987412501)) (node (lf 189122443157528) (lf 14966390792) (lf 189122443157528) (lf 189122443157528)) (node (lf 16980599027) (lf 115457848393736) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 878301994572759086) (lf 129756465823826) (lf 6107389979)) (node (lf 68723570860085) (lf 1008898681950601256) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 1004413777510744084) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 14093533196) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813393) (lf 16107724912) (lf 1044942872669552708) (lf 10805813393)) (node (lf 1630279) (lf 8265123224305089069100) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 13289119814) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 127553281785876) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 81370034929684) (lf 155653)) (node (lf 15101075617) (lf 1008919579315667022) (lf 936857580318883910) (lf 15101075617)) (node (lf 127008023109831) (lf 837765192095268910) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 13960208464) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 92368171745412) (lf 3178845) (lf 945864778902454308) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 1134999473395925016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206673) (lf 138550679928886) (lf 15101206673) (lf 15101206673)) (node (lf 7986896947) (lf 1004417079669555274) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 1008913528579162128) (lf 103366038880306) (lf 12013707411)) (node (lf 64325255864341) (lf 8855211860285916020764) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 882810539452432392) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 134149546344456) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 11678277678) (lf 134154915053656) (lf 12550627475)) (node (lf 35738221977629) (lf 8264961092519480180776) (lf 35738221977629) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 972882532805312532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 16375513100) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3522871) (lf 11140382756) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 9663873040) (lf 1044949469739319376) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 117659421818926) (lf 13893197963) (lf 13893197963)) (node (lf 16175177901) (lf 16375513183) (lf 16175177901) (lf 16175177901))) (node (node (lf 15944059559941) (lf 3260771) (lf 972892974139195428) (lf 15944059559941)) (node (lf 15839109290) (lf 1008901980485435416) (lf 15839109290) (lf 15839109290)) (node (lf 133605092909203) (lf 131954281152576) (lf 133605092909203) (lf 133605092909203)) (node (lf 1675403390463279156) (lf 115455097012306) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10182836931263069331460) (lf 89620667072540) (lf 753720) (lf 10182836931263069331460)) (node (lf 135801968320663) (lf 1134992876326256668) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 6375637004) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 972852292477452296) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 117653516083252) (lf 909824987438334002) (lf 85837127663781805736230924)) (node (lf 139101174472877) (lf 138549740404776) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 107758515421220) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 108857825738764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 13556596772) (lf 10000343173)) (node (lf 57727112241189) (lf 864770297587728400) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 864793387331960884) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 122608700391480) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3482023) (lf 108862791794726) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 1135007169977434136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070428668052) (lf 131955757547606) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023655) (lf 972852292208394248) (lf 2023655) (lf 2023655))) (node (node (lf 963870385950048390) (lf 864783498371137576) (lf 114362363281476) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 117658213859356) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 106389051217826615441096736) (lf 114355585286156) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153060609204256956) (lf 3758391308) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 86441664369572614215221262) (lf 1135007172595253302) (lf 1098992666072973368) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 1080958476085526572) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1004411579695415334) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 1098997064119549964) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 103358120001572) (lf 13355901063)) (node (lf 32438747504683) (lf 8265123208911926280208) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 16107044916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 909834889686761540) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87970662170760) (lf 3473789) (lf 97867943788586) (lf 87970662170760)) (node (lf 1089973376418857106) (lf 1135024762163740696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 8855446081551400173658) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134952) (lf 1098953083654012936) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 84628054252196339615170568) (lf 963864889196724268) (lf 13556744266) (lf 84628054252196339615170568)) (node (lf 9224227824150620029098) (lf 8264916056523206393896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 12819005460) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 1098969576328445964) (lf 2056383) (lf 2056383))) (node (node (lf 1318945) (lf 1135012670153392192) (lf 7748569363040101335100) (lf 1318945)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 1099000916034355242) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522845) (lf 93468420816916) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 7453376399873705295892) (lf 286739)) (node (lf 417827) (lf 1135024766928781398) (lf 945866978596896842) (lf 417827)) (node (lf 963883583311200390) (lf 981880382318608430) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788191944845590572) (lf 14966997074) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1812045835) (lf 3342685) (lf 936859778536783908) (lf 1812045835)) (node (lf 59926403964965) (lf 864785690750451736) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 8265006138411358617658) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1004421477716131914) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 107213926793240) (lf 118759201898546) (lf 12013756563)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 1004413776705437704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 882780298319167496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 1080959575597105187) (lf 129757942218856) (lf 14698373275)) (node (lf 68723839311901) (lf 102265856147496) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1062930883168428052) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 1098976173398310924) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 945847186716147748) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 8264843985735028801552) (lf 9003056058540317540434) (lf 127005338443943)) (node (lf 129207314800843) (lf 138550143057966) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484269) (lf 860290894866645042) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997286160605194) (lf 3211625) (lf 1098993765584617508) (lf 9887652997286160605194)) (node (lf 25841409253391) (lf 102258474123288) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449555) (lf 8265123235300205346880) (lf 16443449555) (lf 16443449555)) (node (lf 2007283) (lf 1062972122102333528) (lf 2007283) (lf 2007283))) (node (node (lf 1237015) (lf 878301993364799516) (lf 107764756545596) (lf 1237015)) (node (lf 1107989974220062870) (lf 102265050841116) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 122606955347980) (lf 1826911) (lf 1826911)) (node (lf 139105067245805) (lf 81366276538380) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87971467575444) (lf 131952334995508) (lf 972880879511109688) (lf 87971467575444)) (node (lf 1135012671898730668) (lf 9298167911833444024360) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7449944167) (lf 122609103093796) (lf 7449944167) (lf 7449944167)) (node (lf 3260681) (lf 111056849027084) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3162439) (lf 753700) (lf 1105927)) (node (lf 31338833158153) (lf 1080943082922737680) (lf 31338833158153) (lf 31338833158153)) (node (lf 43435743043599) (lf 981886979388424244) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 122609640030264) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3178869) (lf 11140825126) (lf 13892706439)) (node (lf 32439284424723) (lf 12885426200) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587207) (lf 138553095848026) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 666607514057605128) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 13087604776) (lf 127556503011396) (lf 31337759301641)) (node (lf 94905178124558541550665770) (lf 138548935098396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622460577) (lf 122609640030220) (lf 123709622460577) (lf 123709622460577)) (node (lf 1007711) (lf 111055640756236) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 13087752250) (lf 118753430536248) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 8043600165833586163756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 12819185706) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277077) (lf 1099005860212703244) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3293521) (lf 115454224302116) (lf 13745036271623)) (node (lf 96218878664843) (lf 819740897712504856) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843434513) (lf 1135020364117164084) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 1004418178778546244) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 936836693155233928) (lf 3408255) (lf 111062083518506) (lf 936836693155233928)) (node (lf 31339638579221) (lf 1135030259721961496) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 122604673400840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753864818904) (lf 8707610875103090622472) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1946378259) (lf 1008913530458210348) (lf 118761215164496) (lf 1946378259)) (node (lf 1548349) (lf 9297942731852075089960) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 105013293023252) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 11945787404) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 14631067738) (lf 8707800054874742849596) (lf 6509830173)) (node (lf 178127595151426) (lf 117659287601196) (lf 178127595151426) (lf 178127595151426)) (node (lf 7181262891) (lf 778296) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 107762072190996) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 936830092528189460) (lf 1204357)) (node (lf 29140078370853) (lf 1135026963804553306) (lf 1044946171204436042) (lf 29140078370853)) (node (lf 1663051) (lf 7600878309163263246382) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 778332) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033517067) (lf 3440993) (lf 1044946171204288548) (lf 5033517067)) (node (lf 33538124849165) (lf 1080958476085461016) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470512451469747699730) (lf 131953878499386) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 945870283775557712) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 286744) (lf 134152364916786) (lf 1220629)) (node (lf 30239992635415) (lf 837755296490618908) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 972882532000006152) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019261) (lf 1098953083654176776) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237069837) (lf 100066497314868) (lf 909824986230226994) (lf 51129237069837)) (node (lf 68723570745373) (lf 8265006128515753967656) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 122606955348004) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 118753161838604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 1098969576328445988) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 8264898028930557345808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906463941) (lf 8855446057362144362542) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 945860937054306354) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973579) (lf 3178861) (lf 1098997064119549988) (lf 1140973579)) (node (lf 11142328850567594819598) (lf 117653515960344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400341) (lf 9298239982621621616704) (lf 16443400341) (lf 16443400341)) (node (lf 2007269) (lf 1099008066416705644) (lf 2007269) (lf 2007269))) (node (node (lf 5838675991) (lf 981891931620196380) (lf 115461338054716) (lf 5838675991)) (node (lf 31339772813337) (lf 9297996768450533867548) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 12818251788) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 936830091722391564) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103364831715476) (lf 864791194952532022) (lf 972885277557686328) (lf 103364831715476)) (node (lf 1135012671898615964) (lf 95669054717996) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 6912794663) (lf 115461539381284) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 114355383959564) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 97860293378084) (lf 4765048839)) (node (lf 128104447402121) (lf 8265006115321614434320) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967751) (lf 963875879145439284) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184976) (lf 134155384815672) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44531361898509) (lf 3342709) (lf 6936777503711955402790) (lf 44531361898509)) (node (lf 92487031319405306755432466) (lf 1135012667535654936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426780905495) (lf 8043744299713359953998) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 8707529810309797806088) (lf 16577896681) (lf 16577896681))) (node (node (lf 48929945329673) (lf 94568939159596) (lf 115462009143366) (lf 48929945329673)) (node (lf 138001394393267) (lf 8855446047466539712540) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564843680) (lf 127550328922124) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105595) (lf 6174310412) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 1135009371618508858) (lf 134148203970616) (lf 1564827)) (node (lf 140750441922748) (lf 7084387488397454164012) (lf 140750441922748) (lf 140750441922748)) (node (lf 1621357445551783976) (lf 882810541734133802) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3424537) (lf 891794094777729044) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 129749620293668) (lf 22541666230281)) (node (lf 129204227498123) (lf 1008892084880637976) (lf 129204227498123) (lf 129204227498123)) (node (lf 1513271052884099088) (lf 1135026961187029044) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153054011731837136) (lf 1062957271447494724) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1812111379) (lf 878287698908119056) (lf 127554758180906) (lf 1812111379)) (node (lf 64325524299827) (lf 8043537106642709839900) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287348761) (lf 860280996443275272) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 107761266884616) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127827) (lf 95661001654307) (lf 134154378182736) (lf 6107127827)) (node (lf 68723839311931) (lf 11274715176) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 1004410478975811604) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 13288128524) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346513) (lf 16107044899) (lf 972880879779774524) (lf 4362346513)) (node (lf 1459221259480481796) (lf 138550008840236) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 13154902084) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 115458653700116) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 972858889547218964) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1135039060579942512) (lf 945870277131780176) (lf 88255274414891845003001860)) (node (lf 12175328519691862294538) (lf 7600923345159537033262) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 15838576703) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 3539297) (lf 972891874627551268) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 837765192095219736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 113262583201856) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 114355585384528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182728842672787832836) (lf 123156241842200) (lf 13556596792) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 963856087936040988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1098983321566609416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 7748542312855034740744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 426019) (lf 7674692309255023198258) (lf 51131384569869)) (node (lf 103916399599773) (lf 117659019165736) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906709733) (lf 105015306240036) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 936852081955274764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 458788) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8264916043329066860560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129756332376260) (lf 963870381587218484) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175194343) (lf 1098983324385181746) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3285391) (lf 6936741474914936373286) (lf 5301985295)) (node (lf 855780147877691534) (lf 138546787024920) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443285653) (lf 131955220676686) (lf 16443285653) (lf 16443285653)) (node (lf 7986896951) (lf 74770548883464) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 774711505823563816) (lf 129754989428796) (lf 14429642899)) (node (lf 35737953542185) (lf 8265006121918684200988) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 107758515421196) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 1044916484389896204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221199) (lf 981884785264377910) (lf 1062960569982206008) (lf 221199)) (node (lf 516143) (lf 864785690750517292) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 129757338239012) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 1062964968028782604) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 945853783786012708) (lf 13355786375)) (node (lf 127554691580040) (lf 123154966773776) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297862) (lf 13825065012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323209296) (lf 103360469106748) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728584) (lf 3219847) (lf 1062940778772758566) (lf 10035389081661512728584)) (node (lf 133603213598867) (lf 15033171992) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748119) (lf 8855419053356566134862) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985305) (lf 882780298319003656) (lf 17248985305) (lf 17248985305))) (node (node (lf 48932092846089) (lf 11543085091) (lf 134153707094086) (lf 48932092846089)) (node (lf 102816351084699) (lf 7084324435803647606824) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 81370236092436) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 11140382732) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 13087801408) (lf 882808887232200764) (lf 1826967)) (node (lf 581699) (lf 8855274919476792344620) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 936842187357421610) (lf 16175145189) (lf 16175145189)) (node (lf 3375389) (lf 972858889278357524) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92918464454789) (lf 3277145) (lf 103360267517988) (lf 92918464454789)) (node (lf 6862972516324592599178) (lf 864783491727163416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448465) (lf 113261912113206) (lf 14027448465) (lf 14027448465)) (node (lf 7986913395) (lf 1098987173548294214) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570256915) (lf 837759150552727568) (lf 846770192461004842) (lf 5570256915)) (node (lf 33538930286629) (lf 94568469331996) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272279) (lf 860285394489851912) (lf 15101272279) (lf 15101272279)) (node (lf 16980599019) (lf 118756383326216) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 878304193596047406) (lf 134154512400466) (lf 10537361555)) (node (lf 33539064438813) (lf 1080956277062271016) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 936853735786283028) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 14496235532) (lf 8657838145) (lf 8657838145))) (node (node (lf 12953329821) (lf 16912449571) (lf 8707908145663846449220) (lf 12953329821)) (node (lf 56630687948871) (lf 9298140892434703007788) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 14966898758) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 129752305074196) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 1062930883168108564) (lf 90119)) (node (lf 303139) (lf 1135020368882270286) (lf 972886377337913414) (lf 303139)) (node (lf 118211393151111) (lf 864786790262145070) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930661) (lf 13959422032) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 92368641532038) (lf 3244381) (lf 972886377069330468) (lf 92368641532038)) (node (lf 1417261) (lf 783720896249823256) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 8043708257722201391158) (lf 16174948497) (lf 16174948497)) (node (lf 7718199347) (lf 945866978798223434) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 1135014318145765392) (lf 107764085456946) (lf 14161191059)) (node (lf 33538661720085) (lf 9297933718055750565916) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 1004410478170505224) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 801715504221143048) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 11677491246) (lf 15570108508) (lf 14698111123)) (node (lf 68723839311925) (lf 8855256902879259574312) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 972858889748545556) (lf 1876069) (lf 1876069)) (node (lf 2105585) (lf 909824986230177804) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597579) (lf 3277113) (lf 846767993437601828) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1008885487810838544) (lf 1098992666073071696) (lf 88859811120682653817520134)) (node (lf 15772377291) (lf 119858445107246) (lf 15772377291) (lf 15772377291)) (node (lf 16980484325) (lf 16376389748) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3309923) (lf 115454895603748) (lf 24740957921293)) (node (lf 129754989961386) (lf 1080959575597105176) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605361344659) (lf 138551351017536) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936101522781798452) (lf 1062972121699680338) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312403) (lf 85766403686428) (lf 15570108472) (lf 10537312403)) (node (lf 855784546461073558) (lf 7084369465202851627036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1567320846489067610) (lf 14965571596) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658288700) (lf 8560262102494514708488) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 117660831105076) (lf 882808885621522488) (lf 103914386186389)) (node (lf 139101174472861) (lf 8265069178910537269288) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 122608700391460) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 1098987168514752524) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13959299108) (lf 13221568645)) (node (lf 31338833174537) (lf 9664102416) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 12482723892) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 122608834625592) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3506545) (lf 114360350015526) (lf 11745222795)) (node (lf 1466419) (lf 864793387331960856) (lf 1466419) (lf 1466419)) (node (lf 134154513055892) (lf 138552827412566) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023639) (lf 74772964802568) (lf 2023639) (lf 2023639))) (node (node (lf 13745439023113) (lf 11274616867) (lf 115461874925636) (lf 13745439023113)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 122609505796108) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056879) (lf 103358119837708) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 1135014320695902262) (lf 115454895603768) (lf 1319067)) (node (lf 1581121) (lf 1135001672419278892) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1004418176765280294) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 127550328897548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 108856349229092) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 756690501989793816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 16912449588) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 909834883244310596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936836693155233928) (lf 3539325) (lf 11408965674) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 1008926169741606936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 9298167939321234718810) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134936) (lf 91268592222216) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 84628054252200188107210760) (lf 981879287706239020) (lf 129755928952906) (lf 84628054252200188107210760)) (node (lf 9224227824150620029082) (lf 9297933724652820332584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 14966489108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 11408850956) (lf 2023663) (lf 2023663))) (node (node (lf 2214830105) (lf 13825761358) (lf 7969930291925018607676) (lf 2214830105)) (node (lf 1663171) (lf 8855301941074556616748) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 12819251250) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 97866467393556) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 8560181044298291658772) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1008926176385433690) (lf 8560235117180634153034) (lf 1368227)) (node (lf 1035941177349128326) (lf 1008901980485484590) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091627) (lf 14497079384) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 3318163) (lf 945866977925742628) (lf 2885787659)) (node (lf 33538124898317) (lf 11543085080) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026183699) (lf 8855301948771138011194) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662547) (lf 111057050501194) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 10939170840) (lf 11946131506) (lf 14161240211)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1004417075240370184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 972852292208754696) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1080959575597277230) (lf 134155988795496) (lf 1286173)) (node (lf 33538661785629) (lf 105564391079976) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258149) (lf 1062972117538930708) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 103358120001548) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3522875) (lf 972868784883023908) (lf 1089541)) (node (lf 100616656707719) (lf 756683905725431824) (lf 9003074076237361938520) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 8265069182209072152622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167084) (lf 882810542271004722) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997285959254020) (lf 3260777) (lf 118753430536228) (lf 9887652997285959254020)) (node (lf 61026049810471) (lf 105557411659800) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564352149) (lf 9298140903429819285568) (lf 14564352149) (lf 14564352149)) (node (lf 16980549875) (lf 1099000919121363032) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910035) (lf 837759151358033948) (lf 108864268189756) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 7600896313666168111132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1564684) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 9932275724) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 846764701413228692) (lf 131954482479156) (lf 1044938474622779448) (lf 846764701413228692)) (node (lf 1135012671898730652) (lf 9298239969427482083368) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986815079) (lf 114355585286180) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 1098989367538040844) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 15570108452) (lf 1543577607)) (node (lf 57728185999397) (lf 1134986279256490000) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 1008908577555300404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 127556167467064) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3195253) (lf 127554489745446) (lf 13892968591)) (node (lf 63225878470707) (lf 981890277923356696) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587159) (lf 131956428636256) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 81372987424776) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346057) (lf 963862690173468712) (lf 129755526299716) (lf 48929945346057)) (node (lf 94905178124558541550665754) (lf 8043708243428550230044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564909264) (lf 118753161895948) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 974959) (lf 114354578292748) (lf 974959) (lf 974959))) (node (node (lf 1826977) (lf 927848738104918074) (lf 1062968266563715128) (lf 1826977)) (node (lf 11806492703664705601568) (lf 8264961094718503436332) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960349040680) (lf 11409285162) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293461) (lf 765693303332306964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293831) (lf 3162451) (lf 118753161838628) (lf 22541129293831)) (node (lf 129204361732267) (lf 864776894657298456) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192721) (lf 1135024762163740724) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014928) (lf 107764958068804) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114359947894920) (lf 3506559) (lf 114360618450986) (lf 114359947894920)) (node (lf 64325255864371) (lf 756690502795198492) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 860268901815189512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 97865662087176) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 1080958479508570156) (lf 13959397456) (lf 3959660571)) (node (lf 35738222026805) (lf 819747494782468136) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 122605479067668) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 458764) (lf 1958079) (lf 1958079))) (node (node (lf 2214797329) (lf 14631329882) (lf 9002947960054632546364) (lf 2214797329)) (node (lf 178125514752004) (lf 119858310889516) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040960235) (lf 1826872) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 108861583835156) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 8560226080294565445652) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1135026965952036954) (lf 1098989367538188362) (lf 88253503491431971867082756)) (node (lf 12175328519692063694914) (lf 7084387489496965791790) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127639725) (lf 1826908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 3473761) (lf 1062960569982205988) (lf 11476787339)) (node (lf 59927477723173) (lf 1135001672419213336) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470512453668770955282) (lf 138550948364346) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 945870277333106768) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496403) (lf 1335320) (lf 12616958008) (lf 15944596496403)) (node (lf 65424633258023) (lf 864776894657495068) (lf 65424633258023) (lf 65424633258023)) (node (lf 999919527894007962) (lf 105012488011784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889558109) (lf 846751502910849032) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 33537050976269) (lf 100060054863924) (lf 936846584397103154) (lf 33537050976269)) (node (lf 106115557187757) (lf 8855301938875533361192) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 1564708) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 6174474252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 11408850980) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 8855193839290336739344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906513093) (lf 837769590141796404) (lf 15906513093) (lf 15906513093)) (node (lf 7449927727) (lf 972882534818578482) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973575) (lf 3244397) (lf 127550328897572) (lf 1140973575)) (node (lf 96218744414351) (lf 119852807651352) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449541) (lf 117661569302606) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 666607512983797768) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175955) (lf 1008913529384468508) (lf 118759872987196) (lf 3691175955)) (node (lf 35737953558569) (lf 105563585773596) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 14965735436) (lf 1843423) (lf 1843423)) (node (lf 141304224653501) (lf 945837291111350284) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270359) (lf 13087719478) (lf 108857825738808) (lf 270359)) (node (lf 532543) (lf 8264925065921484406828) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 122609640030244) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 1098992666072973324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 846774590507466788) (lf 9597689991)) (node (lf 11342758024) (lf 113259361976336) (lf 11342758024) (lf 11342758024)) (node (lf 114912858267791) (lf 981890277923356724) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323242088) (lf 909830485197799484) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 44531361882121) (lf 3252619) (lf 846767993437749286) (lf 44531361882121)) (node (lf 102816619585683) (lf 13825064984) (lf 102816619585683) (lf 102816619585683)) (node (lf 103366625961301253300994070) (lf 8265105228598277226574) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896665) (lf 9127100424) (lf 16577896665) (lf 16577896665))) (node (node (lf 48932092846101) (lf 819749701120606252) (lf 118760544075846) (lf 48932092846101)) (node (lf 103916399583387) (lf 9298167905236374257692) (lf 103916399583387) (lf 103916399583387)) (node (lf 9445746397715736690848) (lf 129757338238988) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2105591) (lf 127550328438796) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 12885426211) (lf 1099005860212703288) (lf 1826971)) (node (lf 1153027620231151776) (lf 102266124582956) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145191) (lf 882798991828877354) (lf 16175145191) (lf 16175145191)) (node (lf 3473689) (lf 909808493555646484) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9740061023700435124228) (lf 3342675) (lf 134148203675684) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1134992876326060056) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756624) (lf 1080987063388209204) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731804368) (lf 1099000917779185732) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422724115) (lf 774708755769425936) (lf 129753781469226) (lf 3422724115)) (node (lf 29140480991253) (lf 8264898035527627112476) (lf 29140480991253) (lf 29140480991253)) (node (lf 189122443157590) (lf 1004396184519131144) (lf 189122443157590) (lf 189122443157590)) (node (lf 8255332411) (lf 111059801817096) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959644171) (lf 95662008336430) (lf 118761349382226) (lf 3959644171)) (node (lf 33539064504365) (lf 963862685005807656) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 1004411578487455764) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 13556596748) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830161) (lf 16107462768) (lf 9002983988851651575868) (lf 6509830161)) (node (lf 1876165) (lf 8265069181109560524844) (lf 1876165) (lf 1876165)) (node (lf 16040943819) (lf 13154115652) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 118757188632596) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 8707836061681529323540) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 702640708586242064) (lf 9002956978249003581520) (lf 88255274414894044026257412)) (node (lf 99740291233317385788735498) (lf 8043645202929371578414) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057823917) (lf 15839256684) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 3162467) (lf 114355383959588) (lf 13624500363)) (node (lf 130304812884139) (lf 864786790262095896) (lf 130304812884139) (lf 130304812884139)) (node (lf 16309248211) (lf 117660629778496) (lf 16309248211) (lf 16309248211)) (node (lf 2007157) (lf 1062963868517261392) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331474) (lf 756694358065217564) (lf 13959299128) (lf 10182836931263069331474)) (node (lf 93696104730988573316399126) (lf 981870486713958428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057755) (lf 1099000913752653832) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 909801897694150664) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 1335348) (lf 7969840214434912895026) (lf 85835946946058649289785356)) (node (lf 139100906021037) (lf 119858042454056) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443580645) (lf 122607492284452) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 972880879511109644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 12616957988) (lf 2483200005)) (node (lf 1384489) (lf 95667175669776) (lf 1384489) (lf 1384489)) (node (lf 15839396042) (lf 981884780365135924) (lf 15839396042) (lf 15839396042)) (node (lf 16175194319) (lf 1099000916571226162) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3375473) (lf 11140530214) (lf 9731956875)) (node (lf 1071961176664260774) (lf 12214255640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134154915823812) (lf 138552290541646) (lf 134154915823812) (lf 134154915823812)) (node (lf 7986798647) (lf 846751500762972168) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 92362466721827) (lf 134153036005436) (lf 12282159239)) (node (lf 35737953542169) (lf 8855301932278463594524) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 122608700391436) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975676) (lf 91262015537164) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 778267) (lf 981891933365026870) (lf 1098989367538040888) (lf 778267)) (node (lf 1581247) (lf 11543150636) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 134155384815652) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 1098993765584617484) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 972875381952888868) (lf 11208351879)) (node (lf 127554691580040) (lf 131951059927056) (lf 127554691580040) (lf 127554691580040)) (node (lf 8191291231262545068174) (lf 14362001460) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188991568) (lf 891820491177246788) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389081661512712200) (lf 3375485) (lf 846767995585265702) (lf 10035389081661512712200)) (node (lf 837769598262853778) (lf 16107044888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415303) (lf 8265123247394833252438) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443580633) (lf 936823494652755976) (lf 16443580633) (lf 16443580633))) (node (node (lf 84626873552489231146975240) (lf 11544059948) (lf 114362765934666) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 94569274638376) (lf 138001260109995) (lf 138001260109995)) (node (lf 827459) (lf 122605478903828) (lf 827459) (lf 827459)) (node (lf 2056439) (lf 91263223513100) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 963875884313002048) (lf 7674737350748855124028) (lf 1564815)) (node (lf 614467) (lf 9297996777246626889772) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 1004421475568648234) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391773) (lf 81370034765844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 756683911430455428) (lf 3359067) (lf 1044938474622779428) (lf 756683911430455428)) (node (lf 8633913991695816810658) (lf 11274616856) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 123709085573265) (lf 117659958689846) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255348851) (lf 1099000917913403462) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 909820588183715882) (lf 5570453523)) (node (lf 64325524332597) (lf 7600833263271384809500) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777879) (lf 1004400582565707784) (lf 1777879) (lf 1777879)) (node (lf 16980599003) (lf 9127559176) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 864786790262095907) (lf 14496268376) (lf 10537361547)) (node (lf 68723570860077) (lf 1134999473396023336) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 936830092729516052) (lf 1925283) (lf 1925283)) (node (lf 2105597) (lf 753676) (lf 2105597) (lf 2105597))) (node (node (lf 15100813469) (lf 16912449603) (lf 9003056050843736145988) (lf 15100813469)) (node (lf 12027736550504854511682) (lf 8855446056262632734764) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 13557555274) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 134150351650836) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p37182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8411c53718a5e1df42a3536f9ff244e40cb8f7ea33706248cd534fa6de4d3c53f833917014d3e1a1934ea6df2b3463d833b171d4db61e280c324fd4dae0b781a0a6d307b444e81a10fcb20fc3f2536183f24d829b3c70106c9152e297854aa6cb18f431d858480ff011403f53638eae1d7c39d53618a5e1df42a392df079d4d7e1f385ff0b090d9e1e08366902317ac047856704ce22a44188810a6bb0064010807ea6b74d549ab5359803a01fa9abc05b04754d562e285c10ee10b4e10682d2a6a70a6c7a053518e020d9a96ac78125a94d3e55f833715994d362d880530ba201e49a5c8b10f5f223c3d75349808a02129a3c32d027e02129a2c3e50b76103a939c20f0b7a08da40bd273102d4d0e05c82b4a68307ec1d0933c86d30f041b4533f87821c041b4533d830206c299dc5ff013e0a0a99cc1fb01d50b0e1e282c2a66f0efc0fe83d2a66b16342e85333857e4cc632486450b093e56105808f04d1202614988089e633e540ae81551e613e567ca81531e710f663c883d8a65f49b43d9532d9de2035c7b7532b9fd23bc4994c15522454c9e3af87550dd54c963b98726a6430f04346869106d5499e1ef85ed24ce4c82991c03d07e94c86105809504d10fd62c983f49013164c2f583db0416023c01e826910120fd2424c88f10914c7e07c803f061a4a5494681208f9f223c3e7531d919a1a92926c3db03324a74965880b90961f4641887d0900315cc2ba870c8f8b171c92646bd8b3a16f4978413788de07dc3bc852f0c6a0ef405c83471122225c47588c50fce205c47487c511864c6415a80db01ba196c32e82630b66014404780310bd61624134880f1016223c46b87a1114620040078567044e04dc35e81c50ea605ac3778368a6371e4410283d6a63318d41de80b90565230647088e311814c5e06180ea874f0e9c98ac78507ad4c4e3bb83cca62314bc3bc846f0a914c3e10083d6a61b023c959530ba4da1fc2984c68301ee0484169930781de1f2a982d2f10efe1dc240fc09504cd03be46d881e81d303bc0e580e8a60703140735301822212a218dc3bb06354bfe3d48842a5b70edc96d43f1806e0fc216dc02d24aa0b6c19552fd90664bee4758816a5f307340ef80e6a5ef224c97ac8e30fbd4bce9398862a5e31bf437d8584a5df411c86382431df14bb62fb864c8473083c11c524d841e4932975c3bf0f160f62974c3bf07b11d0637f8740a5cf18d432e44618a7a033c23052e58e06127c28c52e3818603a2970c52f03f24b6c2a492df9076226644d8898a5bb0eec19b92db83f20f4296cc6f902f60d3a96bc3c10e124b5631d87708aa714dc2a952d38a720f043858770a5a31acc39f52cf8d36044417152cd818606d610080e4836706cc0e381b4a55f159c957860ca5970bec07b8122a593163c10e52c78b6a015420152c584364b0e03b92c18fe61ea646e87a8a57f190433a46ed8e021dc2374c6ed0eae1ba295ec7810e754aee45b87f4a5731bfc39d52b784a2086a95ac71b0c194ace01880d701554ac63ca8840a55f22d446d889ea55b1c6c35352ab840e00ec14c821ea55317a430552a786ae078a951c3f10c1a211445bc8d7116d202695188088f3f1e7c46886a6a54b1b4c0a1832a90af215c951c8db10814a8600d801301014a7e42b88db0fe14a762cb804107e94a6e33386610ee14a6634c870b05c94a5e07c8122a52b1664186821ea5271b4c0a184eca52307b40e285470fce23ac448528f82464a363fb87cd917a1f32945c85711b61eca944c6d50db61dc2943c19901614a1623d92838c7e19d2940c1cb03920b0c3b3832ca4ff190416140898dfe1462043c0890022021a2abc5370aad49f636c86e10ee119e693b812a8ce719cc3ac8678a4f717a430652798b0a19343468770a4ef040c08081e2a4eb207c46d88cc88c3192c23042c1878a0b023a2c53d0c9611923a1c7430eaa1d128d9c2132365201e29e84608f4b1e944034853911e214a939c8eb117d49c6466884d91b6215a3cac795109949be42688db115549b646d880890e71e7c439526b8b621002456c5d10f331e6445652698ba2158c35048218f3e2082427c799109d499e20d92658f46203a931c85711b622d242fc7730cb91ffe46e87fe857b0f1415e47a38f46217a3fec8db0ff9498646b880aa4bf16cc2e8525d81be496e44b9259918a1f1292bc13d028200b292ac13f027600b21ebc3bf07ad494e37f81830a31494605c80dca49f19d42ce8676a49b019c11d524b8a7211ec2108460a4930e640fe83d691bf20a447588de879f0edc1e75247820a0b8a922c07b00fa00b206cc0a701b1490e7b3829921ed49067a09051052640da91ec2991f0946ce082869105c5468e0e481d10361467610780210aee08f2840c1cb03a606c210dc2070435415e107857505b208f217ac2f520ab415c82a42e9a47a420417482fd20b542068ce82eb20f1415e82b908105d6468a8cdc75d0eaa09c41b442f585ea0bfc17482fd20c541de92082ff05fa414a82bc2ef0606415a82ad1b305eb41dc17a830920a941de83b82f12335490681e8309225546ce832919305f246ca91fd13d0ca644ea91ed19720d60bc48d5523b80be018c0f143ef87b60fba91cd239247600c401a8f2ca47748e4766803b1d6d48e60198039007e3ae291bc291052e40da91ac1f90799) (ReplayFast.packedGroup 6 0x36aa00c705030a0b741b553ff81864ff613582c0a7f74f549dd865aa7f3063428d47e58fca239a9fbc17b0df20d42287c17b0a1d4fd614282a4a7e7030c99c53f180b608e29f7c4210a2d4ac69588400a7474e8c2a453ed8b7a08e29f5c1ff0aa94fa60c1851aa7cf074c07353e582e2148c379850ea7c7108428d53e18b2a0a6495593dfa57618329e4c1ed27914f7621280a0a7b7108423053d98842197e0c6870b0a35196632f87470cb14f5e0f68548a7ab07ac9e9c77b079d4f463e3883aa79f030c16053cd8efa0f3a9e5c41508814f2698892f703454f1e06193aea78b1df41e793c3a5be15229e0c0bb089d4efe461865ca77b1bfc28d53bb907a23229dcc203090a15529dbd3b30a951f663ec883aa76b15249d9c899118d4ec643187bea75f190416053ad8c960b029d5c63905694ea62428556a74f21cc42353a58a8e4e8e39493a19196224a9cfd31126b7496c06e53538496413a1ecc3bf07b1037e03a80a701bd4d1e0fe92e8a687015c02c81e2a667003c3f6525d88de4974988531f838a229a3e4c7c911914c4e31f8462a61b165c9c0530981760372970d0410b2e414a96ec7750a4a151a96ac8c30cb54b4632082be905f20bc44e52cb84c60d42964c1110d360b9295ac7270b221ca209bc3c1026d2046105881085b70f0c16d52918a5e4a42951c3db254549a62c59268a55b0f0c9a35295878a4cca943c20f26b54a061069308a4d700e494352678b224ab2928c591256949361db92e0a46b1bf496a48f1812a499a477c29726a523b61de93428d7b083c35e48eb876e4c4a474c207263d0fd61ed83f487e30f6c1f848e38082493240fc5ed103d2386149930c91bb073494048db87ba49aa46cc03f2529235e10392c891a31df496e48c580824b2a44dc77f25a1085e103821687a30edc1e842b3877a0aca134c20b04d1099e1058266883f0f7c20f488f83ea49422a4c52f0a910ffe1ee83fe88070f74201431d87760c72113c209044d08961048224856b0ef415a441b87be106a18fc3bb063d0c661dd8318869b0ee41a642b1877a0ac210ec207043908661038218843f081c10f42d5841a0b52441c3b724690f361db83cc87970edc1e543c9876e0f2241fc04107dd0fb61ed83ec892b0f8424a440187ba1002248c3e10921124e1f084928a1714c4285450f8a62143a227c535089d142629885088fd720fc3f5483d907e20f2417c83f105d209641f88248fb720fc3ed47c9907e1f220e2c89b03891f8e44d87e290cb226c43248319136220a3e3c89b0f8d1f6644d87d88ff720c43fd47bd90621ef23d8c8310f61003e447800e9117223c445486d911e21b23ddc88f0f7521d64478874918723144614815918a205243cc8d910f11a2647186889197238c470488191c62202415c8e31055229647588a48f4323ac3d0487f91d621fa431c8eb10c520a64758828917b22f44684889917a222243ec8bd10f9209e45e8826910f235c443486b91ae21aa42dc8d710b51ede46b87b690f7237443d486991ba21a244fc8db113d1e4e46d879290df236c437475391e21d4a454c8ed0ea5229e4778752914b23a43a9468991961a222b3c8a50acd228e4518566914322842b3489f913e159a3f7c8a90acd1fb64538566838b1fb40e247eb8fde07123f3c7eb03891e863f381c4801f1e84007479d8f3a003a3cdc79b001d1e5e3cb800e8f271e4c00747df83da14bc2a4889311c61f7c0b781a111c21bd4393889111d620a417d834ea73b10bc9cdc45308850d3e1dc834e86a30ee41a8450d8a62143226cc53309b1135e29984d688a314d4228441987be106220ec3df0839105e1ef8416892f0f8424b45478a5e151a2a1c52f0a8515162978544a6e307e49b8536787824d9a044c53901110f6610283d8a6af083c9ab535f84224d7a9a8c3c126a14c460fb9310a5b71df496d531784024c5a980c69b26014a761ed929ca5571654955539983fe154a94cc21325314b661dc92d8a58f0f7496352e58a724b9293fc3c524fd0afe1e282be858b0f1416244658a7a119213ec21104f90a06108828084ff084413f45158a721452217c3e7085d491e109924688bf14f422f445d8a7a1172231c53d08c50ca61e18328865b0f0c196432f87860cba1b5c3c106d50d961e0836486c70f041b1423b841e08ea11bc20f046d08f6107823c8507084414142df84260b7a171c21305c512a61f484a8846b083c11a441187ca1042278c53b09e113be29d84ee89db14ec276432787860c9a195c3c3065549261e0924885cf084c17342e184260b82172c21305c90a16108828488270f94209440f87ca103a205c3e5081510361f2840c89d314ec27444eb8a7613aa1eac3bf07a90f4e1df83d2a49718fc925451d8a72147228cc5390a31145e29c85168a3714e428d45518a6e15422a7c5370a9d155629b8554a6ef0f949bb533b84224cea1d3c1fd074d4a4e29d9292a59f084c96752a587864a929cbc6410ced4e5607b82d3260e048a9c9c163272322543eac8d90fa903660f480a701b206f40cf538fa0a61c6c82647e98fd207129c6c04107e54e2e091938990160fca411c8d910454e1e3208670a70b01d47785383830206aa9c0c6a526ff0fcc9bec84911a54dee3e788d2a6f317142de86e4a6ef019c2e38412a6eb032c063802c87e70f6c1f953738aee)) (q (ReplayFast.packedGroup 6 0x2adc28f8abcaae330ec558833918a555be10f956d8d4a55ae45e87f6aad30f041df860d015e1c3c0c783aeaacf1a0c35255658e720eb2ab1d563066e0cec557556394f60ce45b955618eba1dac372555f87860f1402d8234aabb18d432d531389024c4aaadc38711d555661dc86f5114906ae0e581d30355555eaab8c5306ea311aaabc37b070e3222aaac77b280707d4a015553aaa6555465d846d14b95556237846914ad554e52f8cbd08d6333aaa8cb1918ce0e04623554f808655361f69415043512962ba840f0949552e108820f057d129625284f0aa931e1c2f18670a8b31a64a2c47298dea1ca2aa3d003238a0c348355497805a4dd4a4b5545807e085aaa1c2c1058609bc1168584aa831d5c2774557840612243c68556a8b702f4a2d553f8eae1d9c338553d83f606c2960c07925820872a9dc051006e01e497f83eeaa7306343858518aa6f1dfc35986e6904b1dd441255358f121b9aa99c0bf018200b2a98c78927314f469e883d0a91f13fca47552f82de54b637a834eaa571b4419755298eea147c2a455278f12154aa38c1f708d651c2a92c6c102720c72a91c20125d5548629281a2aa3f1fec3f7551d849a413aa8dc59b07e55466778912704a240f2a8bc46916953ce67b7829920792ff60cd819d1e712c065808bfd0a422c1a580c51f0a4a2c02a8ad04b23060a647be55138c121caaa88c14309e14e460f9939094ef147c53b550f8de64e8aa86c1f302cd48f6829923d232105f60be81aa821f043c08581e2aa17011c0425509893213a2a83c1b1267a05fc14155058026006c04255038a461072a80c1f1070e1ddc19f83cca9ff0f040c081e2a9fb06041b454fb8306109c28d54f987f2110aa7bc7550e0a1c249278584a8cf415ca3354f5a846530401653e38502190c9f154f38c96033c231537d8b2e0fcc9be86a0a9e30a2c6cb53dd82fe03249ee54efa07e3dc414590e8a9db109421d54eb835249daa74d4bb05e94f3613283710df205ec9e694e786a253964158834a90352041f954e38bea0a0299fd2fd056520561d0933e902707e49e6450f8df2143a14ec26506e20a74409881525f620e41598747079d53861d4862d0551537e0c09350a9bb07d498c877b29b74bec41983d0a9b31be440c5463914a518aa6bc0bb03d211aca6ad44129a7496c06d54d1893213b2a63d4c7030e0b7aa67c051044d52be32594aea98f4b3ca6382e0a99b17f414154cb8236079c0d054c98de61ca2a63c6990a3153160228080a9870e7499e54c182fa049c0d654bf8592440aa5ec2c925b11d4e09c8752a977041416f54b9828613ba412c54727421c9a3a9c53307721b04164831b104a1d4aa5bc4a9098d4e8e3ba93a2a96b4dd416154aba95612643af8518a9670fa41f38516a9630b2488254af819e0b0a40cc265263220641a854ad842a40f2a55c4990a2e13b42149256a953118499d93aca94f10a4a52c18b0a35528e022808129430074095549f8842527aa0ed41d02bd4ec69d880dca93f1d543ac851b293b074c403549ba5d21d5c3ac9492a9331f940d14819905620623f3c7d50fcd1f7e29287dea92f09b41605495877220a43d0834f025a0b1c19548a18f322282a48c229057e0af43b39490a92708a4161949183b20cb2a47c499252552362e380670821522e0b9834ea8770e5ca1d548984d64eb606793aca90f1ef4425548584d20144a41c00f101d52062e8947f8f32210aa3ec045268600b29fcd3a10a8d4f8e2ff8806a78b1bfc9f14f2383f24f12774c28104fa17fc9fc44d789ea04d42a584d710f2225276fcf231dbe0914774547b8f2208142aa54799102224aa3bc07501b951d61e781a328e71f8c41d54718176036aa1fd41507e550eea1f826b07ae071c0e5943aa61f1e3c987482182fa05fc922479d826204bc16988210f3950e60b79438a8df05f40bf802ca8db088412f5439870250e2a35c13302cd4c561009314a8d3060c0d8546786420b8aa32c2210659518e45f865aa67f060499f54538c6a02e4448889725f64964461931928a6036aa30c7bd1175517e13290e8a8bb1b2c3b8545b8c72113aa2cc6950ee1515e3c783d6a8ab18e415954538526196aa28c5d1289f1e643f9544d907622642a5543d830250f2a25c05d0101512624c85190ebe13b2a23c38d0eee0f3aa22c1e9288218de1c08636a88702e406d54418a4a1dd42a4543f84d61d543ac836903a64ff2973c8971186496444892fb017218d497388ed04960372a1ec26b28774ff43b08368a8731bd41a854378f1a1552a1ac5f504fd50ce3c693eaa8631ddca16542f8f1e19daa16c3cf0e5250ae4658834a853492c21080cd0192145c250802c8f6b02bc2e887990f69509e37f942583064f8a9dbd3b70cb54e462a5939102cd508e09481aca7f71dec9fd54218f064ee2a0fc2bd05861914141541d8faa1f0aa0dc59b2833010ca0bc3ed043a50563fd884aa827496c2a55411a5f61efaa07c07d01d150361e687d902cd502e92a832ca8131c2c28e53c983da11bc05393112792225c0de925901b5187e30f8584916b189433946378dea05bc1dc85250eea07b42978891112620a497a88cb06a20d3c0d081a30e521c9c95a808f0bd61a0c07b860b116a49b4077889f04ce0b4c35f86371149501e23793c4a80b1e349dc53c18c664f02a01c3cf27a2) (q (ReplayFast.packedGroup 6 0x21241f64d19917a22e268ac6030545344628384969a171e944254d058b7656a2680c56305a533d63c987ca99e71a04ab64cef8532086a675c5eb24a1236e048850708390b9e1738de72b1e3702173cdc12b6a236c1738dfa91b7236c6cb8dc1047e094468042e791b633bc6758cf31b2e163c10d87f10ff21fd43f9884d0f7622dc3cc8cfd19de33ac1738cf31b2e236c2c78d2f1c0a10c46ff8cf51c2533f62d886530b9d33d693d85e92a0533be70f8d2f03be0b9c21b843519d633cc6cb88db0b1e3704ada83c3078a467410781d519de557c02d8047047e08f410d85730fe21fe442687bb19ea02840168dcd011e561c67e8e791d0235f42f68107083a3a5420d4cfd811e3704ada8dfb19fa37fa67acceb19e637041e083c51c9e0a7c142808b015e384c0ce8df099df0b9c21b8ceb19e6365c46d858f07820f1467c82512b82086c3fc87bb2b9602ac677808b1cf933be6758cf31b2e236c2c78dc12b6a34a46ec8cf51bb6014c12880d725890b9e6758cf31b2e236c2c78dc12b6a0b9c128821b0ff21fcc424879919de397c681c5b10ba10b9e6798d9711b6163c6e083c107860f14685821b043e0b9c11f824f05e208d411b955f1a6a340c00d85731a0a0a141f98cf5109621142f5808f0f7a22dcab44d0b99e6365c46d858f0ff221241f987f90f76370469d8d051baa016c05580af01a239bc0cc94c51ae13406aaf8cf885cf365c46d858f05ce370410d821f047e368caaf8d1899fb17b4223841a99d733ac6cb4cf39b2e00ec6974cef9b2e00d41f948db85ce3862407c05b29891eb622388da8abf203c3dd958685cf37041e183c524e616f412a823f047a013471b82e719e636846ad8e9b02a636d46ce80790f5a1f3409042e79c6e37041e183c50b7a08f40269273047e09546808d1105ce166c2cc8ceb042e1fe42af87af1ae233bc6b68d91096e56b46c24ceb9b820a1c7278dcd051634ba2afcdc11c6e0f0c1e292731a220b9c2cc8deb0b2a166c2af82551a02081c2de823d003a013411f87f10ff2345467e8d051a321e4c21a8ceb0122342a68ac7af2b993446ac78d111ada0bdc7144d11860235a2173c3c31b820f1493982551c6e340411f82e70439340601f8e9b19dd0b9e1738e371b820f0c1e285bd047a007493982550ff21f3c4248d111a0233bc68e803f07e6341467e84b71a2a345e0ab812099fb03dc07c8ea919f934466e08e371bd60f0c1e285bd047a01346e88d6485cf38dc1e18dc1078a49cc11f8d111d36345c173821c9a2f0c0c1868d6c85cf34443fc884907e237ac3fb88bd05ce344471b8dc107860f142de823d009a37446b842e78d3e1d743b586e7078637041e285bd047a00741e084f30d4a19ec1738e349a2338dc6e083c3078a49cc11f82551a0233bc181803f043a1fc43fc87f710de1f3c42488bd253a341472984ab1a22345c34080f9252e1a9c29184969c6f0f0c6e083c524e608fc12a8e371b2e1664ab195b11a0a3404aa68303282d56c66cb80352ac638dc2cc8dc107860f14939823f1bd60c0c10e87f910920fc46fa55658e364aeaab1c4b91c6e394e3ae876b0d3e1b9a71ec75d0ed61b9a71bce37097a388a71bcdf51b820f0c1e29273047e0954aa68d970b3638dc6808d1d236633f417594169c6f365c2cd83c31b820f1493982552a9a16f411e804d047e0fcc42587b10ff601e410e958f1c7a37ac25d815d05d638da71ece5305d638f2aa6c043006e33ca6b4c2eb2b1e35a2754c3c10786567417386911d513676176958f1b3936d607b80f91b3a56746da4e658d021a926eac08f01223754ae48e64a5830c0c10e4eb385520a8473ec5f50509393e1e083c3078a09fcad8827c9c871ebc7174e41908e1a0c71dc8bd0d492dbeab18b6e9c63010cae7821c9c5f014c03c4dd1807e054c12692c09b47563c6e88da31c5e0bac7214e2d917a1a826e8cd9707820efc02195d11ba20bc41758e2d1c6238ec72083ad050e553271dc7391c8138c671680432b6a39f475985b1290138b611f955f1c9e094467c4dd1ab1e56d471e8e311c76374411f82512abe33f26e8cdd10086573c10d4dd187820efc14395951ba20a24ab28e2caba3563c17c8de6ab9f1fcc3cc957aab9b054c03c558f87820f0c1e282e105be15d400e823c9c630f041e18e312b1e39f2ae5c08f015557261e083c52b8f17fc04f82849c6b1a0c3408e37095638d2450c8a10ba15716a2785ceab77163c12783012b75570e2f6841a9d3700d40198d5a9d2b111c74d85071d2935f674d81991af9570606b8e04ab7f21cc42855bd8b1e56eea2888d6ab7314d405e81c4ab6f003c3fc47658eca07542588518ab6b0f0c1e295b38b8e019c11e55b18ae6006c11e52bb8b2a087c95d927aaa070244a8180aeab5f51cc0d055ad82ba01e2ad5c0912b410ffe2d883feab53136cad3c05d0821569604a85ed0839568e04880aeab431fe43dd80aeab3f1e7c3fb559d87820f0cacdc1110d360b9aaccc2172b2f5614055559587820f14a1a531d8d0603dcaca82d301de4c72acac33b2b2704849bd86a4ab23121c075558f8d220b82ac6c37318a1562e9289589a8c202baac3c08f015d56163db87f4ab0755b410e558190920fcaabfcb17162a0dd4592557d807e0484946821caaf716c499a557989b655de2dd8410aaeb1a1c07f8494aae7) (ReplayFast.packedGroup 6 0x1df4a268882ad0b140c245568384024ba2b40c5b3290159ee029967aacff08a41964b618f7602aa058cb6514f213d45b040ad8162000c056567b806e59eab3ec05d268959ee03b92ffa5fe0fc2b3cc0c30579195644b88c30ca959de3ac87670dc959d61c88ca6ace72efc5f0838717e92f7e15c864c97ab2f541c3836f17bd2f565ea837b17d159c60e381d301c959be341930cacdb017420742d58d0603dc16a45cf8b9e0fca22ac4552c6559ae091800b015d59a60fd80e4accf03dcb035665857209faa40c58d2901598e2819526a63b0c1498e5497aa96525aaa1d3312a8553de3b094f681bf07a406f48118526204216dc58105b54a8e2c992a2aabf162c3524cfd807633f2350c5910d41361617c8d849c0b00ec702550f8a3e543aaa7c59b2a9d38c62c68e30a8cf018ca3355138ee6544aa90c1ed2a411f7e1bd87dea50f557c943528185f64a02b1ac5b72c69534e0fb94d29a77166c69d4cef807633bab02c03f2c091bb61e086ec9d03081c7405661807a0fcaa1ec39d2879501e0fb9406ac9f0a4cb27565f8f1e4ba2117c13f045d54463699510ac2311f4b0852b7806a4ada6eac24b1ba9368e0218da2aa5f0e04a97544783d6511ab2ec1ff28d151060f69440a6470f6c991481f8416207a46cc20711b1220e3be8882ac4711e4b11565b8a0654c2989c0c52625494e29c9252acb3071c0e980eaacaf084c1089655875a594e1da818106d559462c683f0ac9f023c2f58266ac9b165c1f9564ba83e09f2b24c4250192117aa5cc6d32971591e2db85b90ee1591624c9640ac87332452d846b197159060c18518ac7f07fc2a8563d808e0202772c301060a3b92b1dc065081958e60e881c90359129600e813d094958de2fb842eac6b17bc2ce8584ac6716fc207563180c2078a117c22f06595476129951cac5f07ec06081e2ac5b03dc6fe4cf985ce090c67c562ba8b20b92b14c53d018a078aa88d511028612b42775627910e21c2b12c6430b09588e2109621a93e15540e381cb0a36587e3b08806a9a702e423794d3262149363be924cac3b18243b9865aac3702ec236863308a11e4610287910aa534ee0218d3aac331d643b0873aac2f1dfc371561588fa0314b09c20101d558460fd9302ac1f07b40d0560d83da068ab05c89d107a4b6ab04c03f061a574a6f2ce9309a63792b03c68305a557ce29b853919922d1c2928ccc9b3f0c3417d8d9e9a2303e4688541390de1252947c68f0951383602d80809b7736ecaf94dfd807e4a3c10e4cfd853233f26ddcdbb096e37e26ddce0d1b7637f2706c4bb1acd36ee6f7824f1c1a16342e58d27282600e407c83f310961f446dd811d0682048a6ddcd27033236ea706c4ad1c195816180821c9bfb01042c683f310861e646fe85d09cfb141c73e88daac07111c2838cb8ac03046c63155ff899a141c66055fd90a61fe2afdc3a10e7d4a3694695f49a2f03e468b4dfd8b6216ac6fe55f9aad60872afbc6b3076957d601f8120a703010c9c055f38ed2172c3ad86ea9bfb37f429d853d081557c602d950aabdf010c1f94d2d9a5a134c6a1525d83ee4972af6c33f2bd7058c3ec83cc9d233a442838ea69bc70a641458de2abd3041409555e7a8a2086aaeac4472ba94ade2c792b6abcb17d414155dda90e0fca247c793091e227aa09d5dd15cf1d6c57347ed88d602ec0fb87a3a8260372006c50707be236c42e87a310e61fb40068496abc717d431755e18b1e00ec10f55ddabba359aaefc5071ad1577625d875b0ed21baaaedc691020a0b926ffc6911bfd57661499587290e0fd2aebccc308d23312aeac0550b6a1002ae9c68115d24a5a5a7c5390a7a111c2838b4e8f371e6c42d8df0aba317a42838416ab9f1e7c4234ceb852633aa6e8cdd11095134e29c853d09a3027c2ff842e889b1a44172444b89a61344226844b263d5736423883ea85750ac39255c986a60eb2a9dc53b0a724c02576c2432a752ba69bd86a695cf1da43724a7794ee2bb4573852515d12bb6290852315d9515605e9454ab834c042634caba5d232aaadcd5690a9156c643d8842a67f02f431c933eab531dec31981f508da563e9df83d0ab031de423793112ad34ecc32e55638f6e1e6a9dfd3bf107155360fc877d0de6147c1c3955b2a3750ac393551780b60212a81c107095122be45e88aea8eb5604458530187d24c02a1fc30d043950b602e840c8e571dd439554178eee1bcca1653e7890650ca9dcc20f04b14676a8b8b4294ef29cc53b8a749f2b1e1c37546ed8f021bb22e7d47f0b9d3b0612485d09d53071c9f34e9b8f124ee274ac05504493a0614c88d89cfb159424b4e05852a381273cc1231cdf1f343dc4e5f8246125c43787ca9ca702a420c846b0a5138b6716885c8d431c6c3504e4f8ece19ba71bc309052a087a71ac6ff0a2938a62ba823a9c0b0c1c0cb928f043d33f62c48cfd289e086a23ac44508e902ae04880aa9bff0d4c1724df1812237c26fdc5b100a610026f8c5e90835376e2f582931f293766380873c9bab16cca674dd18fa204826e0c09d013e0da26dac6d32a21368e01d80351d813686138818906c536769d383f29b23010ca8d4d858b321a0c10e82d31afb03bc3f84d71a88e1e844194d6d83d651d26b4c0ff0d0e125a6add5b9114d34eea1f821e9a6b17ac3064d2986ea2ef268ed3351162)))) (q (q (ReplayFast.packedGroup 6 0x4efc9ea575f991a0df45f253b7a76e0e241b98bd6a76f2bf41b88b2c97bb1de40f993b696675db4baf4b0597ba2c141b88b32af7f07e40f88adcaf7b07e40f8891cac1f05c4290960eaf5f328cbd78ca4af773df48c0904b21e25ee62c794c8af6f1dec1e857b5a292553c82557b38ef6196abd8cc8308d231f22a1c54327661962bd7c46919395eb63bc93b697b707e43be854b25be204a598cbdb16620dc458157ab8ef6195abd4c77b0cae5e9e9dd93d297bb0e241b98bdc97b70e241b98bdaa9930a2ca644a75aeda07c40f58a7496af2d5c1ba838d16612d5e64d837316ad131608884c4aef71bcc0b885230a1920bea20882f28711dbe3b7876d0bf20a14bbd809703c55e961d282a8af4711ac64e57a18102096abcfc62528e55e7610882a0af37015411348df91be50e2bccc1c90aa55c561bc837b1681069608d81a48d6f1adcb8a9364af2f120c52e57958a3e2cea610cc21180e0dec60b579383f2152abc8c46f15bd5e3e31485848e47232c391578d875e0a8abc5c40700d15a260f3811b2d115e262f492ae820f041c25f578786f62cb2bc2d2e903920cb2bb4c2a500365da2bc1d723065d5e06a278218ae7b5cf456e577f86f232229fcc52527f11f6e3ed88c8aefb09c40504a37831228da1e6c77b07995dee04d9768aef3084c0869244aeef2cf464683811965104e2df8412aeeb1a441715773818a117abb8c0c100d11abe3b0876709461aba962c03525895dbe24e84ecaedb07e40f681f314dd5dae6338c630a3e3182bb4c5f905095d9e2df840aad0f0724b435765968214846574c7f826a04cc63f56f1adee5bc2bb1c36f070a0e1c59a572783925c9abb0c2a505520e74142575f95a2079c59e574d8d225d32b98c12b098d51ce10882a4834b0e14b98947303495d76153836705095d6e1c28b4caea31d843b385810d3a128c0164b11870a0e1c58857438ede1d843b687592ea15a3e3b7876d05720aecb4752a78ede1db4ba196ed254d5d66030840eaeaf121407457558bf20a02ba9c09b03c55d469aa823ca45f48bc18190b2ae9f12fc083812aae9b526c262574b871e0e5462d572383925c8a46fc8df0e515d26241947aae8f04b419746af8d5e1a72ba2c17103894a462908171252154860e4832aa5ef149497b9520ae8717e413f574180b20512b9fc39b19295cf62348ad6ae771914324876707d2526c998820f065d5ce64b1895f0b095cde2db85e4ae6b007c20757338ec21d64331873aae6307ac1c283ccae5f083c12b572d83ee11ac2a5572b8aea15ec3265729839213b221cc3e707c6188421c413f86560ca409f8238aa271dd408d85252a255c9e0ec80ecae4b03a40759659298206b40229532ae47076407557178ec21d9c16c9717065d5c8624380e8ae3f0e145f0571d893613b2b8dc18325c95c66310873a81130744044571783a20daab89c1fb2e255c563b087590d5e1ceab89c0c508fa03aab88c49f08421452b87c46701d15c362f7862eae17083c1098328ae131d843ac873eaa27079c2a3889511261f5497a951302c558963239624ae0f1d9cb7d570586722f4aaf5c33f03e257aab7dc4ff2df55a2e09981f3066a5a2ab81c6ad0dcd5c0601c9562adff1ecc05756fd84525afaaf5c11b070a57aab7dc49b2df313b42748141081d5b16b628be0adef0fa41f284e8a937084c1f4869b0b092fb627a8bec91bb526c11488dcadeb2fc42348bea921b242c486858492db25ac4b68584ade708441079678ade3495c277555b867a556ab77c61d10555836b068544addb025c140482b890e19ca3f2c6f302e21c9c3f281a08fd320ac3f456eb844209621a6c6f506994fe69fc8728add30a0404b80e4adcf03e46fe56e5871a2c0a35bc6b72c31558eab180aeadc70d4c13f56e183fa4baab6fc143065d5b7608d83932882149444a88930faa4bd40b081bb2c1d13661a982e0827304e426c5369a6d2152251ac1f303de28d297bd2f70a8d583697b960c8e57232c39556db80ba117ab6cc1c70a3158a60fd9628adaf14941c69370adab11a4b69c1f32d915a4e0e8832e8f531ea43cb53c387065a4a441c77d2786220ab68c7790a95150e3bc8542ad1f5a3c0f156cf8b6256f2b66cca50672320ab65d27702895b263bc86550a951f9e3f38162ad8f04340f156c5867e0ce45dc56c38e362fd2b60c68124cd5afe0a1832cad7b010c10e56bb808e3832b5cc01d01015ade97481fd07653a562da8e94ad4b07ac475c38d11d522064408834ab0b080c24280eaa99300ecae59585043552660b8949929914a7eb52851a836f4a7c20e4169893254e20b2c169036e0592a89c1bb03414e8629294412742544a3efc7750fbd31ae20780cb057929366358a4d08d631da112c5b500aa5a5c11256b5994a320c19c8ade946f06149224a33946e28ccb59c46914695ac6031823a970f2e5c5c3833116f950360f8940cad5f29fc08d8af2ad5b07cca8756ab8e1e1a9ab54cadf09ea3312b53c06704715a3e0e9968f05795a960c6818307655a8e03284e108215a86a828280ad3f016c02c832ead3b0cfc5ae569b977e5a665f0833f151d5a5e4028853258d5a5601b92a2ad2707e4a2656918f2a100a9d4c20327515a3e1ab809b283d5a361ab8282ad17046c9c9d3930a955a260b181bb033d5a1e0ec80e4a6e34dc496f8882a89b) (q (ReplayFast.packedGroup 6 0x6154347868b03b613b2c56c187005962ae3ac86e6ac3f14cc2978cc28a3b07440ec961f0a3962a62108806b1271bfc28e549d8a2a145c3b0949ca8130634a0456218a026254c5084672c421404c4958a78e061c1c2c258a58c7e201ac50c5330a6a62842108cb70a0214d429798a1084232eac51c0c508c56286c4a85310a5e1404664589f8a6214bc664589d808e512ac4dc19910ba233e444852890f71e242a748758be6161242bc03d3112215c1f945ed90f6233a20fc87511a5025629a8531012a17b420f58998a6614bc64c8bf906fe338ac4bc3052abd57f63c1854ea583093c96043ffabfa0ffac4ac5310a663302c49c5350a6632dac48d5b109ed622629a85313111581e07b83112c0d623e29885330d021242b13c5310a661a04c46962709216236298852f31194e9e29885330d024e9c1fa588d8e36149a9d3d3a709210ffe29a853307fd622e1279604b113024420c5887833214a2c42c5310a6603e424958838832213444258818a6a61fe2978cbab0fb1e249f54093a4da024c13481730f2561ee34382d2b0f31e141ea58778bd21072c3ac525071a501ac39c7790a9161c6237846d18d1220e0fc8882b0df0f0c36487708c3f1ae43b3831d04420b0a309c6130c3d61b63209804b0cf019cc33586b8bba175c2c2523ba47608f2c34cab100ea291ac33c5c7081d4c2e985821eb0cb298403a8ae0b0c71b3c27754cd86b25332c2cc64124fe616415f5861a8b20b82ab7c5992add617e579807514e1617600d80c7047649fac2dc6970d261dc2c2cc0c7050521ae2de823a908b21ac4225857890619dac2ac68d0d161dc2c29c1e9072a029c0d157118e065c42c28c70106d5613e0fa984d87160f3ac25c12702524dd2c24c787257d4eae05e93aab08f0e34b0758458d8a1b0c2c258438c6a23b2c20c6232a915e3e30b978eb07f18cc236865aa7a307d49e8583d83ea01d49e8d3d101b960e63bc9838b0771dfc39d583983ee11bc2a5583783f606b2273c4e700ca1042867c6c709dd1d4e19887529a5334a4867824f04924092c1ac5f3085d60ce2e18770b037555cc0d58318c6618d4611582fa24a60b6894871b225560aea4682c30c965d9ac14c47929e5609eaa5802d26ea016c161582598ca291cc11c46d18b960860fa97deb03f0f9c1f18440a51f132494784c0b03b07d41e7581b994e0dbc64b581980c21172b9ac5792e69605eb399675acea314c1c58c66aceb0e0cb3a581592be258c016581397aa4c0abacc5752eb160462b485730c5d5556041805700ba118aa0ac46d2aa934a68939415207901862088061100d2eee5ea8bbb1a522f1ac07c3a90c5a1d0ac06c5f10c5d602e3b087550ce1602691f9132b00f1d843aa86749c3717742eb92f08bbf17642ef92f09b7736ec70d58058bc6600e3c38676824b166c07c957c823f0494002811eb00316ec2f255b7ab6e085abbbc199033a3faa5c5caf117320e045c54b5796ae5ddabffc7790eea32d257bcbad0a462bdabfeccd119460e345a450f59f020a2c87a56098b325822a33c10928cd4f360fc93cc97bf17e45ef571d8d965c72b7ec6c92df959962fc9664894b1b2c2524cef8b2a33bab5fc6d32d7d5a9e2e396a6a9f71c1ca7d54df8742537a247c3e1091d112e29a844aa95752cca55479d82661e72a14d4b328515f0ebe196d0a19f433c120904eaff709045af55b98cc256e2bfccccf199614845a55415848a42fa921d12922323dbc81e859324865054955524387e6364401e8f448aab080c2aa5241802a00740424f69a4825d7c921828b1f053d1e2db85a10bc925b62c2890d12da13d44b2429ba46e0a6c7a3828d1ed10a6e14c829aafef005c00f8084afeb11a44fb57f380ba58cabf8c5b70c995fbe8259181048a432abf6d33b08751f66ab586a882cf059c3ec83c8afd7016cbeb57e983a21462bf3c527110e2112bf2c1990246002c054566f807a59ba981d30322755f8e8239171048a431a981d03f048a430223fc20308fe4c0abd9c0c301c95eae2e08236adeb5eacbdb53b58ef24ed432d52c3af665eda32ac7790caa15225efc5c117bd40ce81990ddadea2fca819cbe1249a2fc2776c58f00a64b0a771ceed20ea40cc7714eeda1ba40cc1208eeca1bb3c4c12190dca06709341239032aebf49041469242a0735d7c8c6429b85260a6c81c575f9e0609448284b3196625d7abd5d3bb2f555f865c78b5f07122bcabefd7b327a55f76b9e8adeaf674eecbd955c3812a570a5f3cb0517cd4cce02a9332929f084415149099212253c27a8950afb7093477357d98b324642bebc5c104714b8697085990b364542beac6531e055f4634186a6a6a74d4c78097d11dad4d4ebea935320495f561288243219d5f4e780824f1dad5f4612882451dcd5f3e34086a6af9b42fc778824320795f2e77e90cb0486412abe4d173051a43bab06c1ed2c1956e62db90e38b3a179286cd14d1a76413a850d6790c993c3e787906f04864362815c7792b713b7e76f90a10496094481550a1a142090c8714fdd9fba054c83752c3806a4b0c10e445988b24bb29efc29927bd5666047828b2b315f1e2ca821caf8b00fc95d575faebe2cf29dbd04705323de2599cb332f8943de9db8b3717c20df46444b33a46e43dc144905094eb29d459957c5a1d244f4146903eaf871de4ab457c18ef6) (ReplayFast.packedGroup 6 0x55feabf958c826f04dc23792e6a5ef1dd497b575f89aa2622ba4c78b07a92746825912307ce458c1f491770b0200ac4d182eb221a0b941a389d10a0e45fab98c2f926194bfe97f8078a9af1d7c3aa86e6a967141cad254778b6a5e6a685cd0b1d292876372875f0e7928364e38db51419286e301975e87770eec1de897a94330f9c1f49892942f11ec1f283e732a1283e28188de89ab1354505d52313b926be50789af1275281e0f79476940704d44e9c4f5272127461f383e9139a50244f749c387ca0fa40998135138636d450544d592022774b7084d4939f13fcb7b44d589aa27724d7ca171435237e01583e300320fa4cae48bf8c821894aa444d592665cc4c0f995709aa5d24312802b0042009c00c8a01302a27a44f980a729ad13560f4973107ce0f8c21d8467303e180ccab856f0afa18bca1d88df053e22fc1ec89af139e135245fc3e707d252cc28a81d30ec20b0226ac1e907ca0fa45028a1b13a214d405d86330ee60ee40b7865b118e22fc43281c52ab2586c09686b909aa654a46fd31b32ca237a4e7d963139e281c50183812a1d237e0f482a104c6237a4d7ca1d135e274c3ef8a18b2cb0f9c1f494b30a2a071c3aa83d691bf659446f9963143a26bc3ef89d2b2c718cccb148df939e281c1c088deb2cb286c4d58a0f072644e2cb1d3b50a4a285e2908a16ae63607ccb1873900560f8c00c83e92e61658ec0f862107ce0f8c21d99572636122acb0c6f52745657e31997ac8c6f51043ef8636a1cb43947b6828b2075283ecaf85230a4a283acafc9370a3e24d2b7bc6c72ded657609584c0b2b71b1c28096f68e530e04394595987ce0fa471a59578c960f941f380cf08c965561f283e70c7e1192ca9c4f11415654631f845cb29f060ca594745819e1d12ca6c6c90656072497557338ce65ccc33857638ad215d42eb98d6aaff0e34abf558daafe5d8cac6539ba7361102ca5c47b30cd652659b8ca7105e3222b52d4e52d4958cea5796330585651e14f83b4b28b168cc955943875e0aa29c1c39d27055df60c4977cb2832bcc3ef8b8cb27f11a45cd593d83da14849b453a38a4a07b49d1593b8efe1acc3725939b02211f4b3659378b861b1cad359358bfa0d64142593380ba542ac98c511098d23ae31f97f28e571494475838d0e5620d2c97c5ef0be21dc28fbc30305fa47dac96c62b0c321612c95d3310b0a17d416059298d9254da5d5c5ef0bea4f3a46fc7750a4a237a13dc27b0c8a4f3a5d4cba908d62eaac93c11125256496180941aaedf1b1cbb759238ece1d6437546b18d561ac42c2592182ae29dac8fc3a3266d64763c5941c95ab080c0754ac795aa0dec563591b884618026ecc7851bb1646636384ecac431e1cb1052658bea4992c8bc29f29c564563ab87670ced4996af2827f012e0b0a40fd5c324ca207a9c5c0412715644e96492a4b2234b3c88444138c7e104ac87c0c3058514360b8850cb21b07b42908548a7134e2408f48ef91de414414a8f82b2172d7c51d8075151d5b7e36996deb213445417b8ffe8abf157c6ed590784e61c241b54ec18b663b02ad6c051048e56b2c82c4532c75640e2299866b2031774c225873847649cc02f82c0ae8b0114a8b571580b6095404255a98d0255ba721ce430ff1498e2228dfa8c1b08a4161444f817607ac1db85352f6e56a441d97451072230c41d88650f8e1dec0fa983f0c6602ec2c4844f01b617a405380a30c1a498cc3b53d586e64f52a4cc3392585068e0b78381034551e629194988a1b07b4290987328f21432a35c33928d555feabf97632e2a2caac7fc2951a7563f61d283d6a8bb14eca2e58fb818656460fd9590b1f311b4bef545783fa515aac9c68101f2564ac7bc1870942145a71bc5991c6d397e07c8e05060e157472f58f5877604cc3f558f38eee05c42918d6ca82b02eca0a53b181764ec4b0d54e786e64f540b794e68e971d2c1a758f18f1e0f52c77c3a530f163b6c3394b8b1d70bec82958e98f1e5a0ac73d7ab24e619daba9c27d012e5d4ac72c24104863bc2bedd7db217d507636486ea81bf0d0403a81ef0236507406f55698c6a1de4c1c846f2ad1514e3bc983908de514ac71c5730af60b9409f587b81fe61ea6bec0ff1afa61eac70c5e30ce5637e2ed85e10b095b2eb6581e2b1bb521c0545835887660d422152338b2616342cb9232abbb00f4aee80acb1b752e4b5396bead8f0f0c09d96c731b31b2419558d7a6ca19c25b0cb610ff1635601180130255634e3c38674b1a307c40fa8a26b19f0cdcc66c223217d5ddebbb8f2f03363dc2c65c20b011e1e4a963c4cd258d4cce1049332b19314ec29e98b6b18f111c2668cb6b18b0954af855f98b3257e4be758c38d66585ac60c0f9317f1a0424b544f830e044a95bc58f04a24adca278d02b17b1e3c33858bb83924ba2c5cc6c709d162b635a86ad0b0958869b28676a93b5274b1098acb16f16ec20558ad88ce21eca4e561f831662b2a2bc3a328ad527ec5388750a355276c40961f293a119ca4f43d384020f4ab0fd61f313d62561018550ac3f1e24a4e56019692580456e549db12a627cb0f846708421264a4e561fb12a587a216d8a70b0a10b428d589588ce625427e854eb12b588cc4a58b58d1a1a3cb2058b3831a1c2c1b341a5867e0692c58c5bb2b4d62be97483ae90eb0f9c2d188748d17))) (q (ReplayFast.packedGroup 6 0x1ad4aa14021b12a020200cd6f711be274428189f3003201ac013877908ce237c01587dd12021354c1c81f71312224497386352ad202e497d894d0b9651b415a401980560534010801901023bc2015ca0b08ce1f72013c91b13f618e41f180210aee08f41f285e30032009c4ee95232f41009e0138a0513d20f8c4db8133134624140a688df005628041c387772a025034af5883b00d624cc44c96691202140cb9689f2805707c450289e90a6a0f8c4db813313f618e44c480bd1346160401582e30fce24cca6f83e906de2732013ca0513d214d41f289fb0c72262405e87e907c626dc09989a30b0200ac17180270afa074c0e592eb13ba07c440d8a013082188c3f3876112660ea4bae481b83e2237c1c387772bd657b44998115035902f605980bd32aa27a23f4c90713e614bc013802b00420064c0a89a307c626dc2c082e3026607cc40d8a010fce24cca6f83e906ee27323f3d75f029a237c08d87e702d605c450c89ee87d3268c1f189b72ebe160401582e307d2537c92989cd13de05ec3f494bc9037241c4f980270056008400c98151346053446f839132da544c4ee96e1126518e61f289fb1346053446f802b0042009c00c84d530da119c31c9815278624ea31cc9fb117e0f9221cc787270d0f964fd8929129a10e401083e30aee08ec49b814d07ca26dc480931326da27a44c480bd0c72088c15a881b25f6208c419952511a227accad89f2926f00842bb823b003213544db89890446021477349298032008406880830872053477847dd829a237c244443987c610e44fd87872d062774010857704764db44a689b7319e2622244c77d2c150f8e4fd848907c64d740a68ef1087324044a6807512350f8e244892907c60f949898021003202143ee83bb26e61904a0280c3029a237c0158021004e0064c0a89e913e65efcb3493ff12662734b6b837314024dc4a26852108711f7600c8021010a1f721f1c489120a008400c8085126e05341f183e9129a448488c8ef1207a44ac01b82150d024c3249bc6df00320084042814d2a322532244c9290d9224dc4fd85e312861224c9d996d140112264f984892ded250e480814d11be07d44a1877d25b620ec44c8a130a95250eb7b893b890627ca49bc9fb004200644b189350102121c2f188b4926b178c130492993ba1e2c26a892926e624b6c5d83ba925324a42f189fa925309844ee80210032548c0404905829a237c89148fb84aa179247cc465091505360a6891a87cf4efc1e7414d829a548c1f389dc8adf411c7189144840b6394bed414d804215bc2bb8019010205341029373129a0d0c19d89dd11f217949a948f98f0e4ba40e483bb136d08160a684d506860cfc4a1414d840a1604015814d09aa0ce44db822911f5053610283e507d225f447c8db5029a2734480898913d624140f780b90a6604d43d087bf120e27cc50980dc920f237c49649038b6a03e49994159911e5044476414d9312240c110814d02b20f941f488f91b6a08144be89cd120227ac05c8533120e27ec48281c5103a4eac50b89e8920f02e431a82b5103a0714482c17b02de653a481c8f9040a160401588fb85ca607a47cc8fb136d23d61db81711ae11f762439726840b08141f3c33f134508164ee878b040a0f521ddc6c9065908164ee878b2492660c1f483e7281200ac00c836d02560814494952311ea1f741828a0f126a24ec37988df135e0eea3eec93512761bcc46f8a0f135e24dc41283031fa10eee4128936840b0fa41f3940907ca13544ee99830f1649241cb83bb1b6a282400c802b02560db40f382050236548c481817111f228344c88973120e0ef405c80a70f421f740cf4903920625a40538f2e91f3079c46f81710a46532c3ee92f5112623e44828a0f1385241646f8905125b140c4e848f98eea151a102c3e907ce50241f28db513ba660c3c584d5136626a44bc89a7026a4ba4cb388df040a08044d588f90eea02e494843bb86da24b41dd88fb866a268a1ddc1e70776271c4df899912f6148c4e7853102e226eca6581350fba548c3d080b911f524b649483351259660e4ee9981873661e297fc03725fd356e1de8d5ab2ff1d7c39f47a98f5201e232dc46f0cb5656608d960eac17582cbc9539383e64e4a509c90108d611bc4f48a05942e27ea21cd95908ce11a421c8a12931721bc46697ce920b24dc4c5890502e228143d0497d87720ef44be597d8f0a5a0acbdc1fb2f6563f610298fc91eb079c0f788f4b2f3439c81e828d2251514e0fb9452b2ef439c81e828b1edd65d60fb935a8c1b030c30652df8eea613c96f972cb2db0e2c46f93610a3e1494ca7c9ef329e24ca504c5330a622822bafc3b7077a5d7ab7bc3e307ce10ea502c0bb017228129b5c38126d528361f283e9026a04cc5064d5b8c72356a391c7231125237e27996f711bd63e631998f891bf65b427988df09e654c44f95973a07a65c6aa79118b2df56c41f7498b876e0ef426a898ab2af1dec32e4a05940a655c4c5465588d218cc32a55afab5e6072cb6c9eb09ea246acb5c6c90dcd65a60f581710341659e1db83bd09aa25e2cb2c24d2835658ea72952e9adb029c6b6595d90160fbaca9d04b21e20a2c7be589383ae1dc26cec0430b363674aef56bd8b365af2c0fc6c906515e6e3fe9476ab1b06041b1551f840e16542f4951f043d) (q (ReplayFast.packedGroup 6 0xf5e31996d487930e549d042db8d9a0b6a1a5c2511dd90636b87818c855f0814812903d048e3b5a0c6c18d0422121c156c94d21dd0a7617b910e831b5e7c4b4416b82d6063414e87810c421d043a180250afe06cc156842f08f612f422142ad853a05ac31083c8853b205c157818d055a0d2cbce89c307ae256c4ab829d12d6204c41988292a7a060c4b394bd12a90a7614e82ac8697196c156c18d02d60e9c156434982f65362156c211055a0abc49583d7102e25e41de8213041e084447b896f12b602e431a81f50ef64f4c87490c11be620cc1a4834b0f4226fc452812d136e255a1ebc817055e25e4108945e855f5e741578968879306340b581b30e860c5625e8440855f205c4bc826504220abc14a8f66855f084481b429b818a201a144cf6705123d020c6c18d05365e744a18920831b084c108816b26ce0a6c497818d0f06266c492836f31fa24c214dd79d0536084c108816b26ce0abc18a88f711e6250a18ac18d053b50840b5429b831a4c6c1eb8213042205ac9b3979d12725e7414e831507ae0a6c0b8853112f207a405c83bd0e2a1e840e289c3106620744168957303a0f2496c8747062223b238ac213041e1c544ab96df12ca04d448547158266242a14ec7dd062a0f5c0c6979d02d6253c14d89670c421c5214dc1e912f202e410880a705360a724a7c16b042608449b389399286256240bc213042205ac9b389ca8fbb270c18a83d702d606343ee8603102e24e4508893d8dfe226a49cc9790c6a4fec233890d8f06264240bc7dd0c0625e418a83d703d202e40b5818d0f060ef42988171102e18d49e993fb1076119c0e2854f0a0231fc48b481787ae05ac316894312dd1f760b587430d6605aa38ac7830e810c56bce83148d73270c4da4315842608440b5936713920c544ad43d7855e0f5c1b9837d0fb90f5e109821102d64d9c15789c92f3a268a157d31b03190ab6151862d02d506360c6816b0c5a253c0c6c18d042608440b5936712f2083c38a8959124225ac0b781ed102e24ac860834b055e0ab448689570d720f5c4ad490d8592255240bc213042205ac9b3899a8d7314bc4bc83bd0426083c3be8813107620cc0e286b911491c56109821102d64d9c4cd8942831b0634bce8921042243a47b3819d21e5196e98a816a831b0a1c109821102d64d9c4cd818c862f18d43bc9319102e196a18ac37d1285063610890e882d705ac4a1831682d705ac18b82872e92084c108838b072a2664ac6893082d70c5cba48213042227940b5837107122754ac6893882d70c5c4bc974913ca084c108871504ca27540c68363139a060450a816b138a24e429881eb13620cc418a883b07911c56109820f042242f487d90fd0622270c4e243cb8a46532a18ac979077a084c10782110662464c86b90fd062a0ab40e24317921a5e744b88777079625e41de8213041e4ee42e5890b03e2607c2f1895712de0ce431a97b7222e5bd485f8ded220620cc38a8317114924ae1099104923f527472c490dae921f721e5d74907961f76bce895a87975e7449e87dd2e92160c2b8857f041e15e44b8895912561ddc8608df3207e09041e5883b1066247c0f8890c92a75ef44f181f3122524ae4d3895a923f25e41de8213041e084486090e9220a088c15782ad0692255caac81c50d731ae4ba347dd8fba254c4e689c5042608441b18181127225e4111974913ca083c860838513611f76109821106c60604ba487dd123e24c41c38924923f25e4ba4821304220d8c0c087dd123e27344958223031a0e344f08523041e4332495c9b5071a24aa48fc945071a247a3eed74912f226f43ee8223127b5e7449e49bd842608441b1818106ca1bbc4e6818d136a255c4de892b03d6148c4e747dd841e409c10990d5042242f41b1818106ca1bbc0c683472e925e743ee49cf9a2a50c23eec95b127a259c49083370a4607acc7987dd282e00ec17c85992616376a4e6c213041e08441b283630ebe5a4a1ebc213041e0ca4193875703920f5a4e3c1fd28d1266e4cd89c712b20e3c49749c786ee0de4490499b92aa266c1be89249387084c107981e937f0d2c18a8317263d26eec2883aa936f1ae419749b38eee613a4d7c9e3122613d44ef48ff81764f4247ed05b20d60bb47ec48f391fe23f41b988f29357149479149a983f211a49da49a786ea25624d1c9a312420dcc4ac49a386e20e24497499992b627941bf89c89323140c2a749899ebe3d141218ebc930b07d4c7c497d86ea60724bdc343307925e64c28963841e0844b7992d1003e083c00b808112c625ce2b8820f0af2095c2f249698b0615c42bf85792e71258e9a9825b129125367bc828b208d250e10894ee82cb046c03a81648e971dcc304872486371d2c18d43e58a06130a0c6c18d07c924ee32282c4926f07fc0d649338b7a09549ab492989b6523248dc4ff219d241e55d86091579241636b86dd0ee12406331866b30a9237e6688b490a463322468c5b30b1e09142e848bf8b361634827481b8ece1d6437147e98d8a17223f3c1cb03a606b23eec7772a360f2a385c0190e0a1c24c3546398b6a4cca311c2f92add1606bbb936e8afb18fcc0145779f3a47a40cc900889ab1e1c33843e983da07ac0f48a5487cb084c108870b06d50f8e0cb8e5e829b054c0ab8efc817b1decac7402b84565dc2013c0190d5a) (ReplayFast.packedGroup 6 0x46cc6fc8de90b360baca0c4d679c2237bc29b81cf03ae14e40d699211acd03b60f085370ed214f4a3e825501da178c24595372cd23ab2a3ec7692a6e1d6c0e792e90a6e14e4bb58def1c1338241a0833d1599382653f833f171d03b60e7876d03c21d6c29b853d01da51f433a8e08a8fb07840e780ed0b7a083ca3e875b0ed25c0aa3ec5370a7a4fe4704546f808a04aaa36c7630eb65c62a34cd1f0e36346aa2fc5bd0bc951366688de315c14e2e0cc938aa8630fb442388bd10961f4417d8683118a1a9c0c7870f1d5929ce0cc8a72a70306b47564af58a3e2bd2957c04132ba048a757c5f50e720a7c3174ead8a6e14e446f95f30a42147c5a64ea3807655ba5e0cbc11786147c5e34e8da5c2366ca0c8df89bbf13346614dc98a82318a6c4d877001662fa6b0c59905f25f42572c0432e610a363ad87630e7614dc29d828d1b1e12cc25c8ea71d5a13346e48ae4851b0f74103875b0ec61cec29c85951b1212e42558d931ac2360c38d85b50d0233346c185071af6134c1468d629b131d6c3b1873b0a6e14ec6c48d931d5e12cc5728eab099a37266e4851f1985372629d8539198136261ee85390e362b946e48d890b6a12cc7518681199a3a342698ddf051b0a342f592ae95cb14dc29d938119c6378c57253818a6e334427a8ae0a4cf1a0c9334e09aaa63822748c2090d060f742da85910e365e226f1c4f5198d365694e80411ba134b642695a49a4f178c24548a98b2e4e02146c28d1152134c6f18dbd05263652454ce91053250c2146cd571a4e353414685071a591a2634488a8a86336b42838db69d1b3a342838ea2a8531c6cae95421826a4e4aa08ceab061a36daa05c1f92fbd367e6cf8e3f05ee36faa04c6b326c54ffe6a2905a82731b0409c50fd830650a41fc90fca7f3184430e8584a7af18543138e5ea79b32dc27a8ad6a7870c140a9959298e3165c38d95cf07e91b2e365813d09d52786590852318e1092e41c88c30ee618d423798752aba092c32e49cb93c2272a9dfc0a729a91ae619a833f0d71244e3d995869223244c1988910a7431b1c37343cb82e20f2a9cfc21326eb44248ba82f9208d4dce7a08f6d05f23e129b7c213121f44ac81e82f9220508169b78949003e083c00b808313860814487903ca6e33fe414e904ca6df007c10780170102095a3dac1f701b5092e30386090c6a07dc05c883b10661f1c97d80dd01b64c6415a80310496023c2d987b492d33da44b453699ffe3f9c17c8fd0a6cf4bd4c2953658a064d763c684830a9d4d5e0c19836a66716743175331885210ea032c0652c614c7e3bc93d6a63734540d6531583f64c4e73481aca617027c2ff8280a60b033401652f78a3e2e7a044c49901125342978d6a708c2619a960c46f03ee4e7a953c46d2d651b2e27494b90d960b8a94ac5990606093caaf956b04310486000800902414a4607c849680d315e42de85bb00d200b293cd6770ce149ae10395b6a4af13f42a981c929a115f62f1857ca4ab12840165249875206ca922d69728ed23ee2de820f141117562fe85848ba716f447d45598baa15642e951938b7e60ca87ec4210875006600c9620a1f70064c9550e980326512358c0190d61435e00c992ca1ab0064bc750bd80325d8a82dc0192969409e00c99009ecf0064c6f4f5f803262b2776c019293d10b600c842c9dcf0064c534e9f8032635a74ec0192c3d3a5e00c98269d070064c254e69803251ba2efc0190bbd386e00c8e1a9cbf0064c224e598032502a71bc01930d5184e00c861292db00644b646b780321ada51bc019146d208600c88209c670064bbc4e3180325892703c0192e4937ce00c96349bbb0064a4b4daf803254ca6bfc0192a8535c600c94f49a8b00649984d19803253da68ac01928f933e600c936498ff006494a46bd80321af250cc0192609285e00c92f0942b006493c4a1380324952508c01924ad283e00c9244805b0064016458580321612506c37b29790c6e41b8833104620a418d4a0bacb202824e9c1350efa274a504c019251217f4c5648bba4d61c6c3dc87bd117a22ec353856524a1281601e98dd07e52806c75903a93f708fc10797f726a527ce34089ef99d6346435049ed807e188e341862293d70e7409549e993ce5fd44f849c1887612ac28a4995866e26e2487c90f12220d044ca490f86760ccc48749b9922226e427a89c082cf07c40b3418d831a08fcbfb49e58a3260d24f1c7610ced27864bc89d913e24f344f649df83aa624a4eec213064f083c193492183da2482479c56d11e527560f692f692fb1ddc4be402b80f600aa4e8c63532ad273e1e3957e939b00f41f749c9871a63ca345c53b0d1527162c792c08e8f5a3c3a347158d861c524dfd65702d50b6e2c182da93231e244c849bd89fe5dba4dbc77d2f2526d667c8d96936300ec71b49a78b2e59824d1c78f257d266e2c7988a933307e4c68497183ea5eda4b7c77d2ffd25aea4e8d7e92cf52747034965a93a39a24add49d1d392566a4e8e3292af52746ee494fa93a36ba4a6d49d1a89250ea4e8e9e927352747414931a93a3a5a497c019055625e49ba492b80725f92492c1ed26d124863ba93f891ef160cba848f38aea5d323f2c5230fc9205e0f696dc8f3b08343ce47dd807656620d2c1f103491d1e2fc92a68e8315d4b8347158aea5bea32dc3932a25))))) (q (q (q (ReplayFast.packedGroup 6 0x35de07696ca9adf03b4ba94d6b81da5b1a6b1c0ed2c55357e076985a9ab703b4c2a4d5981da48ea6abc0ed30dd3536076962e9a8f03b4b2346ed81da1bb26a1c0ed28b134fe07694ea9a6f03b4a7f410f81da043a68ac0ed1a29348e07693429a3f03b491a4d1b81da4d52689c0ed250d28660768a189a1f03b49444d0d81da4a6a684c0ed25ad341e076927c942b03b450a467981da19e267fc0ed24ed1dc6076877083c703b40f14cfbaa3a5f4a67bc1fb1c0d33c62b195bc99db397c3734cdb88c24f8a619c0ed0bf228225d3c0ed041e1cb4399861526aa1612457c58b0d4a22bc2e84191807600e47e940f581ea06440914b4f8a825f9c1f64ae78bea0a7c13f930b0cbd03b60768e1694e7158420d4a1f8aca106a4f7d4872539278601e930c93ab016c12a93ec93170e3444148e1ab2e578241fc46f174d1f66955876d8076565a3b4c2a5177d1d8e2ba856d0bc91d6e0b8993c8a7b327c27a8acc8a73296427a8a248a6f1a0c188966724ea625a296c6110ce9134e14c954e851b168c75741e1861e0b820ebc0112941073e62b8c590a3e316a0a4c4b70dd503b60768dbb15ce03b60f08537039e075c29c853d01da052425b84b9051a1da42698435086e06b407387630a5a1d6c53b946d2aa63a146a3850714e514b63b181d701da052425c81cf09a606b421b84350ed20a34c648d091a1a33b42968d0e8ec703b40a484b909a610dc21a87691af627546c0475b83ae03b40a484b9039e134c0d68437086a1da4c6481531c8e392469b8e4b0a5b06645a744d3851a03b40a484b90a5a134c3ad8d1a89a71da40768149096e12e4146852d0eda1a043b1883f0d42234c3dd898b0fb235ec26984311ac6348c4708d8093171da4340828d1a1a134c67b89ef19d91f660a98e4909a610c46e98d3711c2392a3b6ce551d1a364a3b1c52d051a03b40a484b9096e51a43ad871b1caa054c6c9475b9b1e054c728452d81da052425b875b0ec61cec0e784b90a6e075c29c852c8ed303b40a484b9051a12ac25b87630eb6360c7268d1302a61da43b6873b15c11db60768149097212ac6c18e4d051a344c0a981cf03c2075c21b81ad1a9a039c74c819901ae287a3b4c0ed029212e42558d831c9a0a346898153039e14dc0eb85390e1e14b60d68a76851b03b40a484ab051a14b46db428d81da05241fc9715095612e425b98c9051a391c73f8d771cf63714182803f0ed20904afc428d82920fe4b8a828d13161f643b489e10ed91f6601f80ed029212ac25b8e4d28223aac6e38ea70b32090438d87d90439262e14680ed029212ac25c81cf03ae14f43018435086e1db40d68d4d1d123a640cc844716850a36076814907f25c5425584b9096e360c4c5828c93c320fc0768149096e1d6c3b186030e76278472a8de5060217ac9f08d5893c358240c78eac907f03b40a484b70eb61d8c301873b0a72141c666452d81da052425b875b0ec61db4301873b0a591db63b481490eda10d441f8dad0ed220fc4ea8149086e36c24eac5070292073c21b81e10a6e14e429e80eb2c85262e0a48437086a03b425c98c90a7214f46bb8d812c0635ea41fc149086e10d407684b9096e632441f8d6f1aee364c6918d811af60c0c2cc84470a0e0244be79271083120fe0eb80ed029212e40e781ad086e10d425b98c9107e0664b048e7f1d262d3c750483f9ab2350c3408599061a262c688476d8ed203b40a484b9096e3ad46c78dbd2c1206646ab47698e1e14b60a481d701da12e40e7938083bb21344378e7c829303b40a484bb095e07747228e6d1cee1a043b48da70b320c0c35288d50ff634fc01d821d047e14b23b4c0ed029212ec0ee8e771c8a1da41818da68ed3077468380ed029212ec73b84af1cda1a047228da7006a166412695828a772784292851f163d07766cd8def01da052425d859b03ba50641818e2683bb37bc11f8241049a03b40a484bb03ba0c0c67d852d81da052425d80452a2e370a0eecd1f2e8a372a0a4cda91cc6131ca9d8df9107e33c46cf8cff19e201040ee87692a760cac49981491c7e372c188852d07e6166c6df452d81ee14ec29c88410ffa03bca3b82d3047e19ec92084a8829307743b4953b065624cc076853b0a72165c94e8847117a052407884a90cf61a920a4d29d108e22f442587d10b2e0104279876d03c214dc29685390a7a3654091814902a206640c9819b0d4a1aa4161867f0cfa1c5c38d89d528f230cc6ad8cda99e354ec6b78d931ad6165c1778e412bde357a41fcdf91cc6131ca9d8cf1107e35bc6c98d6b0d060bbc986483faa7620fc67fce551c56165ca18483faa7620fc18282ed1c7d20fea9d85370a7614e441f80f101ee12a467f8e3f0cf6054c2cb929d2712211c0c788bd2d5629da41fc83f1ba13a360a98d1e9ba333fc71f81531b2920fe41f8d758d0635d241fcd1f02a6374441f4d758b2e4a7471d884699e335d4020803719e135d66ba80331a0d398e36f80ec9b5363246d480ed3192398c723859b00860fcc42587fb1d1a5814a0c8d77060612ec73f4e8d81da632472381dd0a761da429c823f048209346e28d090dbe24cc02d832b269257026e1cd9b1b8609047464e11899a4b1cadf95749bd32b6c56e851f15c1359e15482a504e60eba076c75b01da1da437395370ed207741968def1b86366c1208d67097a) (q (ReplayFast.packedGroup 6 0x42fc86490c521a643342cc8303099a1a042a086a50bda13da23bc4b3097211dc891911b224a159c8904477897212cc068823f1d123a14428880510061ff4429886d117a1fc473e92c72baa45e482491610a821664181843508ee1aa410c860922f53a16821915522ba166418186810d4a23543fd821d00763dd2428c23f28ee0c44742903b2216133496391150b320c0c34088509d13412c8c291770b320c0c34086a511aa1fec10e803b1ef93a161098e7f820a33dc0954e7da30a4574963917c90ab08fc9aa8b611d363f447f48fff0606178c726485190aa21443fd887326852d8625b84bd09623fdc7f18fef1ff23fd42b3c541099a4b1c428887d09ed06de938800d00f6034412a823f2cfa011c21b843101c2038c24281b7097a3f447978ffd1fe200ec14c8b6119dd06de2b381b71fa23ffc7978ffd1fe20c0c3ecc2991d1106de11f85a1097212cc73e85db29ae14546938e7f1c7a33fc742802d011606dc8bd915b22ce57fc8c441b78fb2462c8b4917d1f0a141c2f481b719dd1f6618187d89d0b08442bf858328e63da44b64e7fa08640942da8e7e8fb31f647bb8f751eba3dfc2da8e848fb30a643ec4d278d8e5be2006c00d2cfa49c411f92811a4e4d522b3cfe90966159a9aad047223e454c7f984b9097a12cc8b6917522d6166418184cd0d021a9446688d510de1fec9a1c495000a0872006d28124e20954b3e800d096e12e42558ff31fc63fbc7f48fd11ff23ffc21b84310b6a0c0c7fe8e851fe10036023808100b2081412a87890a9e10dc1dd854f086200742d085db12364c6c2f3857b263a12f42588fe31fde3f447fc8f2f1ffa3fc47fa82e30b6a165400686871fcd4c762a981c727320074a6b851b0952075c1f24567a23642fc89482090b6a159a98dcf5f19d9159e895856722494b5e2f481b6a4fb49f494dc46713214a2688d9121318e4472943cc9d08da3292940c46724e249fe4c8927d8bc6554a938d271010d39f68ab90cb0b6a39f2296c63b0a5949dea7182812eaa15ccc6985e4a4eb4b9421752719206542c02b9613003e33dc02c805b03ae0eec9a78fe8a4bf49fc7a382c2973b2e745d084f514fd48eec4a8086a46b572cc6587b2a38b4714b3e950b00b2433c481808722da240cb3e9235198e330c5a285251e46548c64f5235a46a13d45708a710a4a45ba91acb4922a613348b584b31fe645bc0cc8f78a38b542c00f8903232f33dc043427d850e507c13e82aca32754e42685009861a4022801cd4305c540061b689cf2f5e0ba4629419183223e427eec5fb085d3f4e518846b17353ad6bd18a529d5f298465f846b19a1064683591c5232e06443114e6f8122066401c80af1cde047a74cc31125013a4e773851a9207240c0434e8d803e006c1438f69050209f42b983c1186533d61e0870b0ee1159e88e85672241240e2188047086e542c02d801d003e006c026967d0b42034424385e51e8e15cc2ba85ab0b72416c74684b7097212ac95682e31d320a047b489031cfe3a4cc84803b0c460c347f3490399ea45648bc91891efe4594866918b1ff20f744814cf599ea3ffc8be91691f0a3ab607c8199007207743e5812299eb3ab48ad8f8321a2459c7fe917b07ba082404880f9007233d46e34ead8b221c6c35488cd11a6213443787cf0f763ab47bb8f2f1ef61a046884ead92563fc47fa85e911b53aae01c95d29cfb460c8bb9163219645fc73e91849d1b542c00f804700b600742438f4720b616842f2857300b2038c218843700ae006c74c82811ed23a3425e86b32a463a9c1d68d3707693a9e0d98ea18b022bf274cc0e300360aa4152828507820d5c6914e8d80ae56140689523003e016c00e905b0ae6006c1408f690b7215d4b3e805912363a343aa877f255a3a8474c82e306ca0eb417a4ea1a0a64144826904b0e3630046f18a969d333a4c74c8e890fb2023c8764e99a1a25fec8944e939eba5fec7b74e8d8b721b9a744c0910fb13a16103871b0ace17a49f08f7a9cff414c8229051204a41348248e7d8412159a6c4d2c91147197c98045678b2217a41ef85070d02228c2b3885b10e63622481c6810b22024401c85e9120539ee6d7802d095239de74e8429014139b6736830105d64002736d00305ee465a731d09f03323d3a72acf4520e206647e94e518852145a726cc6518ba11a46314e4b8a4a147c5a34e27830a00b2041c5a11c92011c713843108fa119406680829c9318fcb9b45cd8ac61732723c5510a9e0724aa0448189024a0a722cdaf01cd0d96b2983649c7f032405f848a9c5707ec69b4e27b146555270bcba314622e84c51993e9c0f17fc1088e5e9bf3169487d4def8cd237962ce98009ba70d4c9644dd1925e0b126e5c06300be078a6e3c03903324a5a6e2c58b24bd231617d966690172314405964c9b87011433c4dbf8e020e6c39f4dbda54a56ca6ddc63f08f6201c23096ec9b6f16f449986671a32161436687709b63026c0f14dad8d921b926d4c29f2dc5369e2cc82f7007e559c98e88d50ff658126cfc1e31cd219e26cdc59d0d7a60326cac4870c4a110a2eac3bf329a355c6a185d481db03b46c9cd9302ba05547e94d939db2055c76640ed9fba3b82032c0ed00c923ee07688fa9b1f03b48c94d8381da4c6a480c0ed120128260768a08920b03b44824d8181da61826bdc0ed325d) (ReplayFast.packedGroup 6 0x2e0488039033239bc05781570f721eec3e687f90246551407b905e8007000c25b805501e2054401c800b215a429c84790ab033236a20a8cf771f7a3efc7dc87691ea103c600184b700aa03c47bb815103261fc446695451eb25b047ad41938a0e03e43fe886f317e577c6888f651f4e3e3433d947706a607820a8c3e11f963d547e48fa51ec61a0401f85b52a3d03c607c83e1008e00e407882170ff21f3c3dd81230332459404881b724d6034408ec04d010103c601c80f12126426484b81991b9103c601c80f907c2024475690bb2172422481886810b2217a431c405586020c1484c90bb215a422c81a8f5b07be02440cc80f900aa0824b804003822a130c001830105da04748538f51210a40b4847905d033200e41ee8055041202441a98691015e0b943d980f10f25047607c811d1ea63d347aa8f3f1e963d0c266850706a61a4424982e110ee0c3c3d29476823b03e401c81512122424c814908320b2055c0cc83530d22047417087cb061e5e6a0a8c03901f20f84048886d211240c4830805504120d4c348879705c21ffc187947680070454261869f000600fc10b87f90f9e0c4c1f080f91a2e048c0a890cb0332481c73e921282a300fc10b87f90f9e03e4afa81510246345c3f8886f109a3ddc7e08fc31f46353c95d85072ba2064c38c87130896124a189c03f042e1fd445b87f10ffa081c0058f771f7a3ee47d08f611a92352c1ef92bb0b2a17a42da8e9528ee1c64389860b113e18d418883130d11002e01f82170ff21eec3e7966b033245e2001c003214a429c7a8855b211d000e07c84d91eee3d4c7aa8f591e96141c26685e90926002c43887cb10b6345c001841c89b31a1c26c90892106156c8434687a05240bc818855b82ae39ba26cc03909b23dd43f7855b1c8d136602a8209007203e41f085650cf61a1c7238d170f961ff43c9947701220c3c26c90589c8f391c84890af10c2236a3f7c5b5041200e43f78f75212217a48594f7581f2345c26694130f951fbe01c83e1113e1fbc3e58d171c8f00e43e887bd0ff659ac10b8e469e9f3f147d58fc11f861da47a94e8d89fe398e08481449c8f06648574dc98b2250a248bc3bb00b20202474c2870c3237247238851847e10dc0c898c5001a0454b3e8e8510a223a42588f5d156123a626185db122e3d7a428c437096e12ac7ae8e8d10a2398c0cc922711d24872746cf4f1f6e23a47d84e85886a10dc0ab8e8d096e12ac7ae8e851e9e3edc7d8803f2b513a1621a84371d0a21427aec301060a428a428c039086e3d74b3580af0f9a02443fb821710a13d763dc87bb0f9a1fe4091821701f2426a746cfb32442482484e8039033202441808e89ab42085a742c0391cc6045c0cc920b21c248141ef8e7d812201549354e479b9210dc93f8dc9086e0644c629723132217b26e4d50b00b20644c6283bb086e015c0438c55ac264d3a401c65f075e3aca3b4c71b2f8914ae7428bea891f0c34c8443e38b4217943c3852d26350646c62848f047e14ac1f18911156a448ca85805724be007400d8903001a0454023843f2476200c2b985750b7210bc956876909620b8c8928dc903212ad6a8598c500ae497c00d8903095610fc4018573085e1da6a9c95c70ed10f8eb3e848f047e542c02c891b318a015c92f801d0036240c00685a1086a176411f911b156a17d41408285322e189432f85e50aea12a481e803f224a44747b791172242141c1f14ab5a07a00fc88f911d1ede391c87384472b0e4a2cae145d9850e538ccbb452bacfa123c11f950b00b2246c481800d0a5610d481e830d225612dc25891232512447a295c48f047e6314a85801d12060034023903d05ee10fc40185750b724ab41719102891f315455a8431001a123c21a85a11cfa14ac26882a51d1114ae08a8505084e5c6c9ab81830a56081449b85850bb2554a744c4d132ee2efc186903c9d0b11ac5f84e7da07a391c1868b189c8f44940cc8f6e98ab2ad4218848f001a0454a85801f232e2bcc72a830d16e914ae83591c11f22470c5b081990e361fe4445852a956b123c0068ab518aa40f26d4c0910bd2562a62ad11d18aa10dc88f4c55861a00fc89291290e363ce495d4ab5891e6314006967d2236447485f8ab50fe240f45b0c599007e50fa55ac7952ba9123ec62800d022a1684023848f086210d489584b709622ad442985db16c230f415286ad0db61acc36a927f12be5a0c98d807b2e46596498a842b0bf600b419683b502260da41704c3d842217fc7af4b618862447a55ac4b1086a6314a85801b00ae497c4018573085e3a34a9c95c7054a2d7a401d50b003e006c21a84310b4217943c386752c6e33e49729659010d123e006967d100644ac258911f086e447481e8f6f091e244679c9128891f024401f848f2392474c07c886d83320774b7f448f812200fc10385950bd233bc3f887f9109a1eecc3b80af033246dc86d91c700aa16d42474803acfa446c895911d224a12dc25891231006448242ad0050966471a401c44708ce200a429c2871ed2464c99d4851886e10d4846400b909a21bcc3b800b0925200ec6385411c8e32ea35ccc55156a0ce461e45ed8bc6548c1dd96b52f5e393419f973c8acf1ae448844778bea36a20dbc03b0155003693882552cfa011c00681b7047e4d545b08855097212cc23b90cb204a))) (q (ReplayFast.packedGroup 6 0x186c3988f778da21dc27bac75f06aa0caa1b2c3ad05b20d927b2c3c5057e0b0402f8f529ec7017c11d49018036240273ed0751cfa401a7b0c77f1aad3d6632082ab12f20f143c38e5f0ee13d4e68d823a8d974b3c3654f4f8be23d2e3828584920300444804a45a8ba1b3c2c24a4398ce2b8419a8c849443291451083391485288e0f98a229e871a74087849b02893cfe3c698569e63357c2634ec58d6259da75ec7090b092c865908ed502ae3ca274ccf311d6e055c7624e978efe4ae274acf311d793a466c7840e8da31b4436685849d0b3b9c74e851a90373d7c40d45fb8bf61dc273ec2f7233139be3c493a89cb707744204e59a4ca0afa723c5f50b09381e01181449b9316c44574db79a7e06a40d388509b53026caf2435786ae078a29ec53d1945353e39887370ee1352634c870c98f731ec19a8acc9a33283c6d780a0991f2cfc1be8c8e95d32ba40914c69942258ea62ac16b146e0da261ece5f0dc930ce68c95e4964305740a9901e956b054c53b4a0184420b9c0f18a131ab1240e5ba83911749240600e8e96834b1df40d248e989fe52320d7c1cb035d228e451974b166d228e1c58389169921de7ae8fd8908b0174c3396328f9b16742fa87cc88e71504239884507dd21b6180957c90a305140f147ffa04e34323f7c59d0bea19a412a8db72a0a0a0a2adc61b0f022404396855a8f9b1da431747cb86ce1ee63af87a58eaa1b923b4c3c5057216f4343472185ba161238cd00923dd1a2631786879cbe286231cc5b10b9d1386270840c8b9f16342e745ed9a3608f22adcd1b0b09123e7ca86e90b46397a1adc10500590c4e243861d0c2238dc00c427b8e361c8489f4191891e28020a8c0572db5044e0fd8021830206b2006c0470b42003408a98c50322000c0108151062601eca91855b096e12c4359811303664c540fd81ad075a0d6c4df41139d36176c69386d50d5a1acca91807b022a0ed40b58f5f0bda182c1948113005a0514215827b087e061c07186871ade18e2343ce0f02ae43dc53b8e5a82270454011868703a607640894687876a0454b2586399ed23a9a305c44d05c204ec1dd45ed8bb605ac7af83c1146e1c2461983688ab70084189952300f6178c0a880030322003408a85cb008e156c2f682e9177e3da447783dd0422121498a863917b6055c5598abb0c1629aa31ccc69164231dc305c6332f8117b61748c528ab7119c4c882e91c990c4e010927d2cfa011c0408059123608142ed85e302a208fc0018191001a04542d0855b062610c4245968507b254c43c4931b0af64c7435983b51d4d16d67738fdc8ab7631400192a1008e020402b81511ed2592c1e0967d00b2246c10280210bb6178c2d083dd0862122cb428789263615ec619931c86270c4c295c301208d13662bd82e0893f4a34aa244938a5628ea225d045209a41247568f4087c746248b38f831d5a45ea1eed3b722e50c4e8b9904722de3de4677819901e303c43fc42e986020c14829427d813a078a0f0ce9d0a3106de8238f79052a44ca0a8c1b70c2a05441028437004263142d0804724fe176c7af8e5f1ece285ca9b889b09564a8404088510d3a015c156835304f906de0a88435086e008411f800303226314006967d0b4206dc31785f524fe0ab4823916f22be3de41808e851cdd06de2f1802082a3548c21b802100060644c62800d022a5c8cb2c83bb0bc6054430a9837036e0782104c1cd03be03aa0f0c5a10bb63d7c72f8f670efe285c373889b09560eac34e83c106a642846a141b78422084c4dd816a82a316840a8857f0bc618ba0a8d6590b4233dc74d81b7076a178cc06862f0af617d41b482e120020ba40a841b7ae4617b20a8c2ad0aee2bea010c191010e548ca8598c500b20542001c021010e000c23380212a16016402b8191318a584c0a8c3bb269d008601084ab0006119c47498c502a2596421f82a509a254e428c95c70ec2643a0a8d27d000500860018467036e0084001846711d2011ca39843f02a201ec15284d1013e49520a8c8e928e6000c233804703226314a8583e32a0a015c2dc8e5918a9008600681150986000c0c898c5008e008402b8150836f49fc043419384e618020c3cee70a290546001846711d2631421f82a5187a13442db95390586571a010c467023a021401085ed0101047602c972301010156451959a80171d5c3b38674800723a41438191318a003408a85a1008e0a941549473000610c42688e07013e396402a800b096e12ac7ae9539156a571c08e905b0ec21a746a2411d830e513c97281d91afd01561a994c6801723a4152800309a251ccc62800d022a011c00584b1187a54e42db95c70586416c0ec944e8017000c21885a111d20a942688047318a51cc2ff82a906da003408a84c3093e12849af85b720b6571c1cf8f6724764712001c8e905520a941438191318a0034b3e8047087e240c11f8003096212ac6e9800b06020c1417690628017002c7a7815700aa3f2c7aa8da71f11015602a803f042e1fe43e795f501ee3e347c595651f0d01567ac8f3f1e963d6c7a68e911e85002e0058055033203c43fc88d32a8a416484c9267212d03c601c87cf0f7659aa02ad093242e369c8d2400b80720f7c048800b00aa085c3fc87bb036e034407880f7221d03c6103811d001d015601c90af20c21a1c85d81571d31) (q (ReplayFast.packedGroup 6 0x1e1c0c6862509010a3e1c38b66831b155c0c6828f090e18849354557890e15f49b686410f0e6124c3686770aae418a92ad8670b765afc205457da4aa15f268dc0e301c2078a2bec4871a36499c11098e9051e15f45478bb517c22fac5fa8bbf27564bf4a804d1ba4ce121c11082e7041e1e1cc73867313c6645400c8d1b0dca1a4409f526bb1c22d7a933c18d051e495412c8b5e948b29143b850bd8f0e42f292ac5e324a9064608a819092430e044905255851e06345af524f8c825eaa7e2ce5f1f8a1cb43b851db86aa0b826e5cdcb0471469693a8584a2c341ec69d91da9c5740fc69d912c831b121c0c680e8862741dc88b82e91fd5063611f818d0626155c3c38675257e5fac0c686c92e460cb2583c309177d155e33480e90f0e1b241e18d7b0cc219a42eb85dd2a0a5fdc71b91a51a865794b4f93c704725e0a189c18d0d921e1c1e183131a3e2c1c338863d0aae59da583c6210627121c18949df8306277a4fdc3b51c560eb21b2c4f329722fb2189c0e90f0e19dc147818d0ce64e5c4f19523047e5414bfb97eb29c62efc189971706ca604a2abc9fb0d6106363c39683031a0a3c5f0418d890e08fc8318d29051e0cdc2ab818d22461b7c36c85dd0bae37acbe68d1f2fee1a1c33096188aaf13cc2ab818d051e2fb43639536831b50141478337249e06341e39267160e458492a5267878e0ed488b524f831a0a3c19b83c724ce46bc1d69116a0c71e1c10798e7278e1904c248bab272e493c8d29062a4cf0a3c279878717da1b1c3738f951a12167c35685d72e710cde1a18337151506360c6848719ed497e37f8770a4ab5b946004fa780b61fa24efc1d513be06047d351c7a5f64eaa8d7cbf5071a2bf2583c387070a2c1a83fd42b079d3c662da8d569db746bc76d907f049a3c6276dc24f04a63b6a8d7d1af20ca09447854bed951e2fb45f85161977a2f1cb6b8afa937726ec1da51558d2233e2775c42b0b0923ae01d88e090d32d7453c833916b51fbe12682411dd5199e11082370c3b0b9c68d45cfac7204a4905411382260eb223ac7550ec219ba147d72122c20a3c8e3930f2ce90a3e8aa862122aa471c14485f51b9a05ac143861d051e199c33087ef234a4992147c287238e0a248aa85f524aa121cb2c864f2276278c147912f08ea44b421a94052272146c46f44758b6240fc7b8803b0b9e093c4df428fa38e0a1c14491550bea4954243828f0c9e03444758f3f227644cc81f8475225a10d49789139260648ea23acd91048a210c860886908ea619a92ad8fb2dda564246fc8df1c962d342908ccca4772e945d0852515e548860b581b10366011473452139d3a145a905c1d10142284a04ec023013a2142904cba507162e3a903c3c3142600b40f1810d065d471ea9191c6a40b2bcc53f8ba516ea196c5d051c7a38e5c828e6c7752749039e0fd92f92e4e3aa407390299a9a40a28e3d1550c420a3c14397f72a0a0ed41d681fb03020f046918d70a38b1e1cc8a86ea80331e1cc8a80190b461b928e1c2e32ca92e165418b9506722e12428cd2310a133ee67d9518a36f1904bf54d9da232447489291032242367481e50f99f0a414c14590f8a34b397c67a5199a08e431c120911ea32f41048a882f9220d464e1e081e2a2ef3dcc820828b21d545863109155890e4554339515d82d61ac439e4e4f8eae393a122c0430b6609120a4c1490dc9091612285cea18b00cc9e14b418606506a59ac4ff081509fe2fe827e9657431459a8b2b06fe2d02859c3c30b0a1b446a1813e9e533ca412690b2a2ab121c147828701d23da42ee98492a0a49da885cb8f17b62e82870cb8f09122e82869d117207a0a5c8944e1f96ea2eb65c78331170113865d68bdb1731019603284e103c534be6978e1f0532365a864d8ed2dbd2cd61b8838b166943161c4839506fa3242848c7810e791d1e8c1829720950a3eb9087471056178c03d816b04b2121cc02986d2e4659dcba198d90b461a4400c4289a9de0a2414a828f206d40d62258fd09b9b0a1caca8dcc937f445c7b78295207920ae477903f1ee20a6489e4747ae421d1c41595230bc60a1c03e848713c6601431e85ef2dde18841d683b5137e40d4ac847479056548c14384872e4660143a381fb212120ae2f1882aa17340f4a0d9118a157618c11e4dcd9b9a53c469750a58b5616cc2d8840f218942860208fd0a0333db414c91129ebb1654bec487790ee3d741819018a12f350c71b4e998da20caa74ace991d2942463109946a11b17c4386508b81365a32843c09f0881418e14198590b7a6172063c3c505860afc68380c72999418626884409e63356c798505f83fa597a82ed03104ad416604d8282a06b1614a008dae9d7b16747de470586d61c1475e50318b7a3562092c153024940b615c8256a05302fc6b8501fb21e40263b398aaa00f1c143848f66a00b649c95250018b76618a7a5c3c10ee234247a5485590aa3f8e8e681551e213f26382836a9f631d7c7d8435786ae35ba7e2ce5f0dc53f0e29297949f7b35ec3174fb7a6f21b94364823c9f2317f47c84fb18c021b427d5c10920053e9e6bd870c9f4b06140f1810906d53e8e2bf85710c5d381e00d8e069f434a94a464f9186b209fa7c6c425100d3e2e3c3927883bf07340ef80e493c71d544f14f89b2264a4a7c3c641055625e41e2860f0f02) (ReplayFast.packedGroup 6 0x360a404c35f10123da45f6519d850e46728c0cfdd2c6e355a020d3a9008200f4797515782363fe2490cb7f12422bba344c689010e5fdc9209401008e10ea174c2e91fa229361818ffe94932934c388a4908d2292a865cf5f2ced407eb4e8a789b5f07ec9c14d4da48235340434b7796ee2dec53d89d316e52b56c9980828a5714ac7f9468997564e04344843b096e12e4c9980872ee6011cbfb92411b5e2b54704d11f207a44ac7f4830d1c9935369a48d4d28dd2eae94a8e091d32314a4eed42d2b4e191c14d49b9a2224362484cd6122051a2604398950d1123d66ab8f5291a309ac1d74689887e021c21d80472cb20824a3c86890876021cc99808328d22344b919933219e242404188f5132b648c3f448d1a2da458c86591812096455caea926f11a124264bc89dd132a2424c6689b891eb18647af86e88d1310ec2d2993301064e0447a86890ece630cb8648f582d63e8c39c86e88d1310ecc9980832702021c10485a5203e2eac3f49723219e596434485f10bea23d430a9498a93f1acc374549981a252641da828917da5fbcbdd549983f660dc6c1953d020a59525d5c20f17565fac7e2862ea03f10ecc998083010e51a4c91990e926724cc80f54979432353c0b5547dad6a2a042348b84a8f30804a36cd23010951a6af8843a898b0414262476f88be1174a7981cb03b21dba496c78b1259516695482e4a89f3fcc1869174a7e34aa4226536987861b246bd4e41a5c239040c8c19126d12eae2b98bab27e150fe3bf8c3ca873433c5f651afa35e2f82a18c77f0e7d40760e584649eef0f0c7bb4fb5a3d23ed40cb90149f833f040cb901c8a271dc468d88010a261102434cfe90332449219bc33710d14e9602193a4a85744a47b7911f224e446c67e903ca85315cc2b585e4a843017442298db08192f26a918086866f0cdc5e4833b1519507e3b084ab07ee146434e8e3109a150663b8990f3269385e2338e1686c30a141e0877106c2346aa09c1810e4539064f68d3b07e6414c720903aa0334b848a4923d25e24a7442388bd2ace406481d445580ba1152a08c75f0eaa1b8aa02c49b0b0950066d79612a7f3118c9e3c7670ec21a7471848e19ed223828ced30b1ed12e0e2ff844086d354541b44a8195022e0c19c8b90935f4d3c95648e1a1b226bc7b990eb011e23824f7d19d169126be69d8f4120a640dc7e8803d13de572a475cf6f224e40f4475911c932b26bc4ee899512114f0e7b7912b223259bc88148eb812223aa7e2c77f1f893a8e10881112b3609c401649e19d463d0482989e120813a8e69d8f731d4645429e0c03b1e5d4a9e6e68d4f05112f7631a8bdc975315b43174a3390ea10ea41fca33175228cc953883ea76f38c423153ab9a8a0b0a9d4cf7300723fb289dcf81209e0a5489d53a5807a3d02957d03f283644b2078c0f121b123867b98fed208200e447040f1a55e34ec2c78f731fda452c0cc80f0a55f3d047e89041209a0664957480b901640ea9cbd0531e82238c81d538b88fa0a6a9c4d1211ede44748928ead1fd14d6600a9358a703000c04351119ff6413c17b91109ad321bc6b45379ab0e02bc9b6c09121d94d56892903d1ede44648938fe90b1e4be41a9910301ee0bdc9c54df992c637e22e6c58b0b9933d63c38cf4974f189c5d34537860a14da6bac2fb1ae943f627a9420941711ec87e402792c6009a47ac0bf141507ae0f588f4a1f7258c87d50e992c643a2105c1f104153eae0ed8faa98d35cd4634480b8082202a07ac03901e9416eaa5905aa5bb00f4aec48f38af623ca6bfc9631afd31fe4b18c7e848309046f551db8d32476a728c1ed25b9020e041800c8317062c7284dbf8f0a36fa9a1c18d27f14c7623693c0937b04f44de418d831a081230ec2210c394c3e0f495ae889f11b422748f58a6223d2105c6352931024e1058092935318cc4d44d6d871235b2395c1ed0e55157e149855ea6071634aee40f1a55e41047b980f1043d4abe69d92af01ee40ea145cfd11fca0a2c79752fda54a08cca4d52f9a22e40f47b791191fd20c1cc7f47478e8e44da978d041229e0a647b951499fa23ff414c8f2e86d3412c69d9148830b00b40c28368a58f3fb482082f7220d43c68a89041061a3fb2404d183229243c44048f7c93db4544883904113da3fb243bc8772a8d2a0e5418ad118b20d045ca4a83a58e0cfc19e8a82a58f2ae41a18b7a9d330d0c55849cf939e3a6295fc32b2e16284a74cd557194d0c9e1938e98a5772b3408d8b36a56f0a949548284a55b446469d903ca5530a941a982a8a12f1e1c1098661212d4a567048b74a51b1a0494a51b5a0de553c8da528984e20daa561d28115720cc4561528186720cfc620527faae20cc419f8abea4fb320456e8339194549e634386b11c791c8635886e686d305ac3908368a4ef04340f15235a4762e844418b8e815702aca3092a895e303fc91a424185ce09046cb4a6794ce2bbc19f8af0a4eb2bcc5d2838d171d49c63c386e4a4d74b3c263506399a22d2465196a520c5499e51b8722a0c72d24a1c8c928e4309cc39083668aaf155c78b4d95942213b25c5c07d141e284408784f08e47026c142418daf3e06322becb1918a60e346334487939e2e2a001c4870005155e8fc907d256e4782240c7750e461522001c0e9090206342ab80031b29155e45a818c8903)))) (q (q (ReplayFast.packedGroup 6 0x18ba19bc2330fd102c62c795e6810b0a9446882a88107541404380b1008a5fdc92080852a2e01646c18083097212ec1dd83370dc21b641ae8df51b2e09046f58bad28350d76239847d270250a4920946f01c2038c022808500b234dca5d97f71b06119c6918183034e10bc17a84410c061674adc85e5120215d428982851d66314c9538bb1178a2a241058bb8866f02c4920946f08e6021c07080e3008a021402c8d372a2e0eeca5d805d1236596cbfb8d83010612ec233806b2ac2348c0d38d2905ea0d72041c0b1008a021402c805d248251bca8b97f7010e11cc23393812cb6433c19b808328520f2435a86ad0d661b6c7af86d52e6e144c70782411739144e07080e300b234dc69189df0a250f269c0847308ce02c402295172482021402e946f2cb6016486783372852020c1dd808701c2038c69b8e3d1266348c14281a729d20a244d743379a522eac5ce90e08163021c2398467016264cc04180472a16545c02c95231a520eec19b84f3096e12141748b6f16e612245bd433788e602c402395172a1601641dd9933010634a404395232482119c03590cf0dd25dd4242833706bb2dbc5bb4337975a4e0a14ecc63156213d462f40b1810e11cc0589241053a12b435686b30dba548c19b847d0882214c1ae91811fba13448e1435da6ae54e41d782a91d410cdea91847308662eac81e8fe91ede446488e91252242396c6c8429d866e0d74935829c86bb0d740588bc905d21b8419b8473010e11f414e924308824604c98983b26ae0f221aec473010e0cdc058924109fe038c07080d1053a200c16f83c110a20d7417488e090070cdc14e8473010e11f406895230d920ba4c9d88e124860f249ab906087930f2415492a9075d0f261da882b06c32ef4544834316b10cde23980b109fe021c21984c71b1206449e180f1aa462eaa058c08708e64e04bfb924101e202c4a1484c90b3e1b6c36a86b31ebe548c2e998012e6e643c242847d0792200cbba974106c20a947b489af066e4e0a401cf77303e4a6440093f1068e20221e4d86303b63fc214ec0410322406472040b181e2490404384730992121423e829d285a548c05883c8853b11cc043847d099203c492080e12a460a74a8883c997565dd4a34429da4820104a1098672cda5dd469485ab07922dbc92140f1a482021c239938101e21674a1495b91bde174c2f2990f09921b6c35995230c5e10cc143829d251e4d5c401429da00254447d589af17564e0a078d24108e64e0426486b30d6a10cc26080f1251e141432f92c9053903c60788473010e132426084850d66490424c88eb2a22433cbba963911be4dc2475c0f108e6021c264847d2482010407098672cda16aca108d292eea0f268889481258d03c623980870992130424284330d661a7c920804108ce4e04475928f26ae197c58c92c918c6319463383c901e123ae23980870992130423e848508661acc24c952311d654449a7976b224923ae23980e101a24e04a109867327234a41438b6f11d5396e07c8e5aa3275dd4348810d821a04248c982e085d30ba481e8fe9061a44aa7f8d509088217ec21749b99fd244ac17d91028f931f24c1f429d853a0a1caf1980d253e0a2214ec041137203c4963858d07da2104425884d0f7a0a7414685811fe243bc7a095a320893fc679795a31fe143be18390ee853b4d2414e8f4125f2413214ed30305394d267f895a51fc94c0e17b8f6d25f306649bc429d853a3fe2058c6e901620a1c15293f127521ad4356844125f216ac9af52f99372010407892c72902093c1b4d3031fa102c6c9193271ec252e437492f9269202c41b453498d9220acafb83ad255a58e419552f9a2323dbc89492f928d257dc1d68353031e4b7696e90e6a3870a948e18f69066e4be2058cbbf01622a361a0833d15194ab67b48353105543be17b91048d1340fc2ecd54f225911ce2ec84731ef21a248b990473266020c8b8858f22a616c4877945119dd43be23985d93266020c02395172fc51a262ec84350d1117662ec84730d123de48a2808701a24c5c1e9934921de447c823859b2992466412789d522e138263bf86e49a9b1634abd803d28e917665d585d8969f0c0c69d45d9a23e11ce23980473266020c04382092cb22d3c2ec98a30ece1d640a44b4f840651b22ecc5d9010e5c8cb2c820908e6011ca3c80473266020c9c0951728f9176623980473266020c34484352856545c694447388e62d3c04382092cb25c8c6a693810dbe2f247048bab2a0a4e0481e912b1fd20c3492192ad0b3a1764c0094f29c1338241748e9b1c99382674d8e08a6ab1ce4c3c4d83877e51bc0fe8d83266d2d3e5e48b4ea6070bb481d4b4f9756021cb919659041203443449119117e4e941f9884b0f7a4c0c0688d4d169d4c0ea4c8f6e969f3fa488c91271ede44949aa819926760a1c98144739792021c5a7844501a22eac8919119224a4e942394b4f8886021c068868927026254bd78e4d2fba0cfc5a7547d9a520eeca3e4b4fa24644647b7803d207a166c6c8884b108e1ef44448b4f2933439ccbb95ca969f134428291250a822d3c294870f031e0674ca39116a8d324449d44369a0963fdc1808368a7534ab49c1d03d1fd20bdc881525f8f0a497a9a4d30b072e571a937d72b1ab517ee2fb85fa903717dc323881a938f0e8c4e34d83834e) (q (ReplayFast.packedGroup 6 0x4cac583814c9e4b28c45c78b9b130a2e8a789c5fd0e193c3e30e8dca8b87619c2e14e5baa9e469a17fc2ff1cb53c2e7e98ba09dc35f848854e7d84222822720d0771c823c2c89f4e3d8ee2351c326414da24605347fb4ddfa08e3be4126911e9b271b4419645c3ad7e102cb1d85c306592ee63258bb89a13035c5184bb9819e0b125adc5bd30e513e6cb784f8960f05740ab8ece936b1684a2f4989827e49ca354cf031dae0a6475d46a38bf217f4687455d8d521574351490383e25eda412c6c517711fbe9f6801d31c51d2e14b948c8a5b3fc45ad8fb08667000c5234297a5261f1427484eb0b8a5ac2121c2970d3e0ccc2968b5f17e22efc121932722462fb436386b30dd62fd43c58be12ce6553476d8f2917dd090e14b852d16be26d45f8895f0666167c12180030bae642c78886ad0d6633e45fa8d0f0a3e3b9c5f74243852e1b542cf852d16be2a3c5f883330bca16f42dd8f0f17da240ca8486b301da2fbc5fa851f1e22090c86d452d866614b43a591231f2a1b1c67d8b9c8e970ccc891852d264e0ccc14b869f0e962e745ba8ba117461b1c37598c30f162e945c786092a9a1cac5cf964515e51d2e67d852d86660a5c36d86d5224614b400185d7040a1d2c5ce8b751ebe26f4684844d171a4a94a5f8b808e97000c81e821515624e14523452da246167c2f285bd0a5a20943a587ef15be18243598ae08fdf16ec8338d93120612d43f78ddf20d9240e2dd84b531711fbe27a8cc50c121acc6f1474b85322622296c59f0bca16ec2de973722461b6c2968b9d16ea2e8c80096bf31723eac35984b5174a182473e460b8d8e3e52199c74b19f629e414b874b0c162eac3f780f1040a26d42cf85d706662ac45238ff100ea38f47928ee71c365daa305c74b1206182c53ccbbf06822a3a481cbab323a29e47f8460b852e1d2c07882050b3e1b541998ff1053a40140a192a52526636cb8e9001089a5cec67a85e48667167c5d5878b136a0ccc1a08215157e182c2eb8e3d1dce386c481460b8b3e26d4b9b87630bca209456f8d0f0b7a1824c0f8ae10e02182a53cd91d16b5240e82692e903fa29da3f7ca790fde093412789031e4d29e67708253048e42c481789038b3e517a412c9b50b3e1b6c36a97370bca1dc42de835d1dc51d2e14b869f14f2383c5838205175628c45af8b7514fe2e840fb8335170264742cf874b0bae38f470d8ba51206209271ec59f1a1e4554ca648258dde3b9c97b88248e97167c2e58b750d3e5cdc3b185e51746343c2de846f0dde607c3a5860b0e022e92583ca791c1e0a5c0018bab16ea29fc3c583d3066a2e04c8e86c90b3e5cdc3b185e50ee216f458348c188fa628a3a5c3910c121d2c4608658960f607c1aa860a94f30a5c5ba80f1040a2eac5ce8a7f0f161b1c19a86eb1702167c35689bd31b64a94b5f82331a8a11347a585e48a5b168ca1486b30c5d0cee31a97ac852f0cec89186e91c7a4024a6b82971eee0ceca6b983b14f23c4c2969019148e2ac46338075160d3c4ec858f151e225b0c7895019a95a14b6a6b983b173a2e9436386e70f0e14b45d14a79a9ae60ec19d8297000629e45df829d18ce319436386090dce474c3c5976b1e5359141da4a798006535cc1d833b052e29e45f686c70dce1e2c1da964517e22fbc5fa851f2c2240ca583cf151e221c6c7894a79867652b453c4a8b8b42600253ccb5f0006535cc1d8b9d17422e945d1860923a6147c91d9645173d14b6304912886771ba471e900929ae0a5c078820506762c1c3c38d0d0cd214b4813433b9516535cc1d833b16ea3ca477e824d216a42bc38d8c668677535cc1d8a8b20120cec14b922f14f208541a090b5215e1c6c5704a79a9ae402419d8a790f16355c7d8ca7f066a2e02545d4d7201238f4374829715163dde58385d71a1a2ee6361934295174024a6b829715162eac3c58d571fe12a2e80494d715161e2c3738d570d8e2e745adc34106662afa545d4d73076402419d8a79875a4ab491e830305df0bbc81d433b86c21e2c6ab833b14f20d041998a8a94f329e419a8b5a960f50a42ce862f0bca16e46a74a8981865bb214bcf7729ae1ba4a189019160e390454486e90f0e175c37386c30d8e4d0c14e8296951350a47d8433b95122d6419d8bb8a0335d245d54ff198762ac419d8b7485ff47dc83d82ff21693dde7bb8ff1177e000c374942929ae50c4999876305ea396c5f689bd05c6636c1b296bf2526495497e847d0b42110a7f8cf7700061ba4a1494d728623ec699990d29eef0f4c5d54f0b860640fa72dd06f235a0c248e84a8d90a60b921b0c361151a407a14bd06f235a0a5c8e74e41a0ee445a6f7c10509852c1ec858ed91e162c1c78a4c799c621172627cc4f06ea31e269bcd37194e0e4c59b4d83a6ae60d25d4c57b175134de1c3975a991f329c651851f194132366618cc70a3e33025f3d7dd023627ba5e4cc8d06f632ca5d6d5573036319a5bbc4cd24891c6638c907896df536ca2a4b05aefa00b21ebc4f507ad27b6234995e93bf53949fb49afa69e37aa499c9ed1c82064469d90a092431b2490349019dce1462475c7671f612386172972b1ac50c2e7f9830b22e923460168853821249da404cb05191e2f9a401d3430c7a1722289c789283911ce5b8892116f510be6338c47105e2c621e4c3a303650d762d18d7b0e5a) (ReplayFast.packedGroup 6 0x2adc1058c0ca75358248b548f1a1e623c48b2538185724fb25a2cb49168a13d453851359ee23fac89891391d5a44d28e7c7c50e8a473a9bccead22d54dc68d68e31100d466e8cd802c9e6b163c0cc96e68aef3cd42bb53499dfe035c7bf533d84563772996d86708c2481a995cddd04794c160d481a71a454c0e00a96b89a3b163468e52fda35a118a97cd14d2a9e413a94fc3c105bd3e3601691ad1f192c8e94f8b22a5bf16fcad34219ab3e0862702c58f1c094a9e3c18554a53f2c2458b8a6b04162c4a15ec2bd2b6549fe7e88d3b1fd931ae25f810709510af69d682bc819760ac06580cf08190af615e98670ad231aa93bc4fd296d43c6aa790f08edf571c3b7526ba26244e428391349e6b066c0ce8f34830b05acae3809f0309041e08384c8a4ab44cc8ba8309208d49165d29941174149066338c631632658462352358afa2eb4917c1ff2985482ea4396508e4706c499e872291a3084411682b90d0d0ade11082e704220adc115826d11a10bce17990ef207548266238c5306e62c62903d48d252656ca63fd0532a9e454215ed3ad30ce31fcbac82bca3b347648ed520584420b9a8fbd671306d4776823917104a23be28edd04d2a9e452a8ecd04d230e094477f4acbaaa22b2cbc38b4c95970e4c1bc8c96958f3294669838d16950dbe563836f070e2b2a8e8ccd319a211a465f51cfad4e08d4bd5805f08c9470e5188ba308de2e828d7c635114d46b60649304a3030dbc59651558eae65fa888ca4708de318a86dcb8f174a2dd41c38f249423028450850c18b32567c10f4c3b956230246328c53041630ea85aca170e7d42c6a5d92470d3253f2857cc591882303c55c820b18ed326e8ec954f20f12e065c08a7f17462e3c1058b6a989f41f4aa791dc9793313c5e4838706de326a83fc75720fd42865568abd06ea2aba627cc4f18b142460c1851691f310cc47c507f8ebe1d9c522507b8ebe1d9c3b58a44821b04341715077a9e61f145dc47199b1e1612185c30b0e3113565ac84d4a0cf419c5b9506f86ea2f6a833cbdb16f5418600d95e4a06749d491a502f83ee4efa7fbcb8f174a2e845188b5f25be2e6a7f8d129223240f42698f6e8e7b285c39e4db1812e36c274fc1051ac501969b280649147162c86245df914646ba122c0b927a104262ef92bc80cb0424122981f0f0e1b2437286910776076437581c903a20f0c00182051d3e4da42d1801919f216143f4847b00c93a7e3c386c90dca1a4400182050d6a3a7a122c10904be14b43279127223242fc122903c95872f6c5614c7baae249fc63d4f1396b21bb25aec72f12092d6600182050c7618f4762428fa4122d641478b5c98e310543a24be9900e31e4066841095e32a5cb828be89433329c5708339190926be3bb907e86bf0d7c7894613ad8a2a3a084c1090786607c36483bb0276090c33286610f0e5e142f18bab205d090e3c38003040a33d46b141098bc604241df89ae8213178c084934f143217742eb87870486000c10291230db2184c3348661292e35ec67a83ad1c6e0a1c14f8af08c27090c2f18109269e1e1c81784671fed04262f1852d0f0e4ba40fe81090cc217742eb85e30486448c36c94971fe1042650c86130bc604243c3912b205e199468391db220631c417c903ca05f000c941911f2f9a3c2a50cc5e3048663c49a78a190cc263c42ee85d70006081489191170db2525c67a8bac9433178c08486d931e24d3c30985dd0bae1e1c0018205222e40bc3328cf514322eb2817d1292256445c38e8ef10006447cc0392832122619478546138bae178c3c38003040a1b7c08485b90cc2356c3094c71a2524464778912b220600dc3418c712249409e89f913d0e3644e2123d0c1048e3bca802c1412009407e27f8f31296d4066a0d8f40a00b0334bc54ff7af9a43822becd370af93fc6be692049fa72134a594eb59d6a328a7d8c1d924153eae0e58e8303593dde38083aa89431284b204f4b96ba2f6c5b24a2783d2289a57ac52515e9090e12b8f4b09e618941214af1a23237ac77890bf223e3dbc87383db1abe350c01b8051265a448457891029e9713cc12b810982123c56a9f8f949da3607c9a74109a6ba0422504cf15061a3b42084c003040a16e485e8f4b02111a2e5bd8b7f15de20bc5b841098d161e1c08494d720123eaa084c68b0bba000c102810919f21a44c0f852c82131b547bb8e0f0bba000c10290bd0f0e282467a92d126363ec4c0f83bb0212638a7d8c52d0d153eae6ab852c9eef1a2c1578b9d2d7e14b2345c003040a42f42dc868b1e973eac3328f771e953eae2ee8003040a42f43c39849001619d4939813f22aa1b9a7a5c78700060814a6b86e71aae409c7a582369eef199411082e70bba000c10290bd0f0e1b5447d8d5b19ea28645ad8e370fde4ebc0e581d92cbe636422694c12f191a2e8918787055e2e7436386e72d7e2dd42ee8003040a3ddc332868b19ea0b845c094bf17193dde0018205217a1e1c33a863b26353d2e1378b5a9e4f006c95b494983b26462030c061316d16e612183d91e9612142dc990b06c23bc22dccf2704861e242dc85130dd21bac2d183d919f6252472f85f5269e65da2dccf27048616e43348f4a8b7356e42ce85e50b726044a9a872d1b9a343a7a5c87b04853ca69a789109e4f090c1ec8bab12212c1e364934e829b))) (q (ReplayFast.packedGroup 6 0x20c12a96bf303e270c10485e10bb601ec03e895388663a1492f93011c8e1a4425f48f788aa548c74d927c8433166410c4455810609542ed85e10412115481e823f32e1159e18982f52a7a57a222ac083047e000c1439977122234bcaf19119217e3dbc1088e470bea4f5c355868708fa3ddc89584550556446c68589a6887b000cbee97af06725ec400192812fb9082604182552e460eeca918e9b087a08242b3899e8413020c12a8e9b11ee59f421e84432e46246c104965919ee10ec2f085db000617cc7b392e5234a134401198d52cf24a3c26392ed0dc2357a21ec2090bb61b5436d89531ebe17ec6bd843c92a7548c2e58953152a110a47bc0830bc201ec03e82091796008c014936f292e38c447b84a306b6131aa4bcbcb314626f4c58536f8052178436a86db26de0a6c6ad85fb1ecd4dbe01486ad1c614bce15282a904e20eba5e8c3b5062620ac1c84bcb810617842ed807b00fa53b401682110afe160c5e582a51ed25ce25e5c08300fa01eca76802d018a03ac0f295230b962a563018a908acf159c9b74a9193b227dc0b5836d12f218d4bd44a8780062f2c19c8a95150e4bcc5484bcb97a22f2c5d992f393a24bcca2d5479aaee51e29fac0870b71495e2ce86868aa7126492b85530ebe5b6217dc03b04350b5617d82d4a7bf2fcc51d846f17e14e5ea0d939720994abe20284ee84a33d0475d82511f0148ceb4380e5018635ba8fad04d231245943ec8f7e9877000c61d50298186643c47b8bd496732ce455c81f118b12bfeaeb8cb69013202459889ed15fd402eb43967103f640a4b344fc1897211027cfc5fd05012ff67cf8bfd1f813e7e8058f9f033247d2089c113076936beb34997b017e36ba4efc9df0799482631a97de97cf000c5f345bf8bbe4aba22cc5bf08b1322e6528b4b199627246694b3983e607e455746cb8d96398a597c71b2f9d2bfe57f8c8b165e0dc459c4c8b86fa0e24645471fa77a6044749427b8e3e09ec8c8471da3121c748c5435f9a860d7c3b848bb85f622ea7eecfdd088148062d982269fbb4ae47ee873a9b5f36bc9fa51ff8b2a4f7c6774da9905636a414451f9a9322dd28f0cd8f0821460690494a1070a460282ed05d04c141f6107806700590d2e8f091f9069641f27bbc64d292d2f8e6688bdb194d2f6639d8f770e852bfe5f18aff06e62f625dec16b142e50c21c8c5df17860e449b08bbc89e341ec27851fda46648048ff859123f948062c4858b24015286bbf8b36a36346c4b8f8afca9332d7c1c78af2a3630e0c1c78b36a34f65e4cb95065a362469c7c784d320c939b6214844091fb39b447e5487a81254daa3ed48d058a2ee4bb35245a48a2dd21aec75f0eaa0d72511ca23174151e6a46825ca8eb3d748288589209d1c1ea9c933b05061c1c28a44d9a552136495b48bb8b2222eaa34c3b507561c04c1d4b03886e0a92580cb0116052d9e63085211631288e5cf852115e526664cc8a2294ab2664a3481ef14a92d965b3852516c9289e0f38a26a8db01d477c54699332288c568529f8eea152a5b1cb6316ca147c5b34fc39f865d9245fc8bf2082163c8a650f5a1ea413a24ec023093a3652365d4b90d9515be8b8856f22a5104e3c3841285e30bc47f35185845252ba405c191101543be2c683eca03340647b94a2383ee288a81fcfeb21de40fa801d29f200544368c2910d05f2412aa28d4512295202e40590411fda58b4883480ba836202c8295451a83641328bed1692316141c8be47199af61c629bcc1a702550afe9d78f63057d104e2098676872b0e548e6480ba836202c7e8532185d6441a8f9cf7922be3fcc9bc916e99af14bc299853519ad46868b89047049e447a86fd321075d389e50890ce9c231904beb4da18c3a08f2648d08119210c7e099831e970f0d8c6d08e26970b47d48d091f323c2384486f4a81a69245ba32aca75170a2a045c38af50ca943f63bc90fc9c0b38148f346178c2e1a1a8f8cb7116fe0dd45b951e3a3ea47c47cf91e31d5a402a8cdc7af001201e216bc2d723354eae2c797810ba1497e7d883ba8ab7183c2ad4dc5a9d20c4a124c2491b890cde324833697ab258c9d54a0b831a282a1bbc37717a937661df925e9b9b1ddcc26439b87363762697cdcd1a5d42f62bc90bc857717e415d435b84260d6a723c2111c8d26b61028003135927de102800313ed3d0e0ec8f42826f1de409b542bab721a1a2e7c1d90b9d1da610787689a3301f468c45d58f16175259ac5bb1669006600c86728ab7083c2ad4a01841e2802776c5a31dd945763bf915c960730045fd852316050a5614a9040a8430c4c92382f4985f18cc6174a1183a20764508541d8da2488a9a8c0a71edd3c5eb84970c86970d2c78b532f858639640e9935084cf023cac3932f04cd3a2601d8e88a7a3411ca0d9144852b44b414a8f729cd339a40d84c91a77e049a57dc28907232f1c57d852517850dde1c1837707223242093c129024e00b27dac5f3266515de2bb8fb4a4473ec4195521ba0a644fc14a8f8485770aecb7646cd8aea1b3409f492f925e3514160507b8eae41ea72dce5b20c942763ab9798a02704d4af54fb390a60b7a702d013243603e484e8fb31c0a488a9e1c6330c6a2a8a94cc9c131ee4a629dfc17f01414446403845f0c8e1042639d35304b6470a62bd11118c92ade6398c57187e) (q (ReplayFast.packedGroup 6 0xbac88a436f86de42825e5c1b317950c2e18591f29a37134421d4a738de6147c8e644df8b46019c2e3841109be103cada820f0dba35ec2c2868d0d2251743258dbc880321343ca8053088e29cc2004bc783b20cac7b14bbb8bc61b842ed90b506ad1c76ad990aa84f7409c13d871c94971e1c37346f782c21bdc68d48c5a09a3dfc14c91888def48148cb42d18dee0b44a45437f98ee000c5254377918a440a1b8c37706fe316c5e3837118a10dfe3878bbb06fe0e2c6224e7b812256221b1c18121620d8a15dc45d0576117a1abc6e10db23af20eac1d103aa0d5a081c10326f12e4612e85b894fb000c5c88a7c972f5d3c2644b95821e39ea582d9231f8927ae08289eb297509f6107885304fa2c14546427d841e214c190827d005911a6319846928152e465cb8b95172207cc4f654bd9c0e36c2a5ac78b32d523d6993992311e952ce2f194aca0ff41fc27454ad8c4a000c9fa43958a4a0e52a50c003040a38da3ffc003040a1ffa5adc86b20c22d6aa4cc105042639140d495e89ba3008c00982771ba140062798b9d20021baaa4bcc150b7a0aba475cfb111d60cb2a3ec14305790496126830102490d161878344a8c3166401a8303049a0872a0fc00d2012512c9f1c205008a4c0c97e52b384aa020a930c6c91c1147863dd92b29a6b058404347b780ba13fc4ee8080815f023c93087b7116e376c05783811a69291652291e0a79717d4b7453a38dea0e049d153bb982a65ca9b9d249097a603a9b7c7810cdd1cf60b5877f0bb6178439e40db81b61ed452a52dd9c36602a947d47d0e894a1e39d8ea10dfa1bec7b35281a11606b292fc47909a146968948f6f25ba44628cbc25901053bf68cb8a0526e53a863dc873a9c7b00ecad582fa9c1b00ec01a8eba9a172fac5f08a3b130a2fca617c23f2b72305611f8c03810633ea5fec5990606567c10e4bd1ab0e518469a4bcb85123a825dbcf971f960c0c7aa43179042020a132c265062d2ece2d1859d0dd12e2e0228aeb81062ba6706825895a30ecc82f83ac954709842dc4a9b83662ff457e4a91a59e54e4a634a878e865334c1d4953939e418c4419948924344947f48f6f2232440c471912a923b4a1c529490b8166492a47bc68301ee2ba2412c34307a11f6e0418efc8e83020c2dc46e58dca209433745b5810603a226cc3972489129e2fd8e3c84d317ac1344167867e059a1f3c3412a190826cb1944682c3020c12a8161001a11f4b9183bb0412020ca918e9b00fa17840b0800d2e2629d423e80c50bb601ec2e59723094e0f9c2bf85831522180c50d82a52e71129e00684f30dbe13fc25c98b12222118c21a961908ab0a945e84209810601f42f08161001a11f40628255295e01ec10896592e4608241f386df0db213fcc58911108c6592421a84d9283d0f9e1f398b108c64edc356900887cf26f4b8e8e311f19082610893e32616008c888937109fe5c720b0c7db010605844e1820907ce115415243e787ce548c0b084a71ed22f82253c0830412270c0b084558bc2176c041847d094d0f9e551816108aa082407180e108ce020c74d82550b96000c2da890b123a2bac47b83e715260a94154874106da184c552490b8b6a115474d8003067e31dc22a833f0b6a2a8c0b0820908ce020c74d82550b96242c5438921321e18c44a94a8788ce18d44a9c3e7178524862338bb707ce11f4617490b88aa0cfc2da8aa302c2082407180e108ce020c74d82550b960a94a3982a906da184c6078741aa4601ec03e826d124249f2309d7a713a116d622a85cb0106095474d820902c22a8c30987db1386038403d807d01c624842da833f0006319422a85cb0106095474d820902c22a8c30987db1386038403d807d01c624842da833f08ce1d04604990f2cf209b431883e7177d16d6233800315be1d0447b8aa107ce59e41368a8e894f01ec03e8441013e4d7c2688a0f0b6a129c0f0474188ce274431a8b8b118e0f9c1b6889905522fb44db4613841211f4363808304aa5afc551816108aa082423385e12a463a6c2e5967d24fa184c3a082a528e60aa4568836d12a62e2c54d833115311d06a9180032d6a119c47b83e712161d049e58a868c27548c363927d08ce0ce45e58c030c2625e45d98741b21e1d046a24bb3982a2ecc31983e68c272e2c47786129807000cb664bcb86720cfc233808300060a94a3982a906da2b4460196b5171727449dd881295a3038c07083c504da2e2a1f3c77b11de0f9a551ce9b2f7e2a8c74d952319452a8ea918ad082c3548c0b08aa315a307e40f98acc95473a6ca9181612f7e328a54ac29f2bc51c863bf93d70c2a1c824a9c0032d6905860b087db88aa0f5ea918c7a82c3058430184550412020c2f095230bb63a6c12a807b00fa172cb5f87db12a60cfc54a96bf0c0611f462f83d718b92a560018c6492a7000c56f981f2d7e270c301846711ee5b24279895291ef18c431a8633321e11f455147db88ce14f447b96c90fb618c431a990f153d23de0018ca48fb7119cb6986310c6a643c60d41618c06115410480e301c2119c04185e12a46176c74d825500f601f42e5806b000623dc1e189c3303e24841dd8d6b025a2a5427986df0dc24da47b3949b05b2350c318847d08662384263925f04da045478b836d179632c456886590fb605825e5c0032f5231dc19f8aea952b) (ReplayFast.packedGroup 6 0x10dc1e985c11c82026c1358287030b273c71541118b8217d499995e30b4a04448c3914b209a462c6c8804310961fec4e291248223578c2d281852fda0614af185a50bea4ccc04d817d0b82084413b80c311be4f6ca9c80e90b6a283c0af8845095e08fc08881910add073e8ba9047228a2d0488f4185886617d499985c1030a197c82c87b90a3506160be88de813717d40c282810036073cc08930b2bc6169421d847d081e50d432f809b00462ea4999817d0b82635410086f7232e08f40a194b684034c2c21d8485286a197c2fa82810136004c9e5820101a2651c2ef85672ed60d2a0efcc6326c2314a0c2c29f050e073c0be85f50422180c1e98185010616d4b438467086e077c13885cb0b3a517cb9b8e5f090a11f437082af07764b4c1018655044909c60e781850b6a119c14f83d302fa170460a87b92cee09c46ab8789206509c60be81cf053e06142da843704e20f4c9a74271982a0f4c1438225a4ea396a101cb89150a2e645d7820b16d9077e0e785f5030a020cb4381df2ce20a7c1e9817d0b82571c14280131b62080c1128c15090e305404182870c061ee428d827107765a9c46f855684e313cc6e28472844b020c27986030b3a517c2b382af08e5061614f81cf02fa17042fa8603030a0894142801b0046635413881df2d0e098412b85bd08fa08f437088e131b109c6189846707a605848cb89cf1f6e1e249204225830a0a7c2e085f504220f04138822502c2465c933807d01c2038c5078a0110a617143d28366844b0f042fa821104c2095c2ce85bd08fa3d3cbf88d06830b03a40b0940f2cb20a7c0be85c10bea0614c6a95e90f960a120c2c0e900f6503c2e080e902c2465c7db87892cee1ee4b2c829f042218ac11284352b8e37040c2836705ae171c75198a313c9089618980e9053610ec11284ab23e5073e31681ce8733176c13042d9a0ae161411882e2839f189c2fa85c1039e0584108943e839f50d4380930b0bea0a04aca817d0b8208440e7877f2862635416c859d1a0e1b646a38f7708fa116c15d42d9a86a170438094310bea5b8c140801b2b2a1dfc2f68dbf04220b6461e8ed10b4a248216cc7010e6e17b412e41cf8b82498498585f50422167436894350e020a0400d96ed2b2a073c2ba82d91eee4a9423e9110839f08446f98f6082fb05f431681cf268250d20e7c1cf02fa18b4aca81fb0b820e6439883a11ec248cc0b09676839f05f41d380c30c5a56540fd85f5039e0e641d08fb3269e4cec94084b9095e36721ccc17d0c5a07ec2fa9506839f030c316959503f617d410897b32a0e0c5c03d983709fe36da0bec5f5039e05f414f908b018659a406183c5306e34fc0fd82111a2a09dc97583ac82fb073c0fd85f52a0e030c1e281fb042259a41368083141e33fc0be41cf8bea504ca9e829f039e5bb4b3441cf8d1a063c27985c101a217d4301836d053e2a54b719917286a4c2cb5085870b4a022c5738399087608fc2338efd167251440e78bdb18ee4824607468d83f617d43918a950b4a1a34c8b848529da346a346cae72cb917062fa82110b460a346c98083118217043468e47045a499ca9e8d93051a058404186b30b46578c46085c10d1a391c1189327096e0f4c143823f0afa31ec72d4c4f842254e4ae3921291833b7c6c945c18b4617d46c98161051a084411082e70b8210d421b84b7097a12c49968cf71cde41fcbb9815f23fe38122e0c28d1b26020c1e986b300f61704800857c8b83364c04185f50422168c3568e47045a499c2e385c10c3a0a3435995e3047e2304143878902be326c219953d0a36237c62750bf80f640060fd92209b27364c399872d217e17d4108862d2b2a351c3584d93851a0f4c85f85a30bea0844af19757050e03a4b4381df08fa10dc72f86db1b2639f4871902d1429364e36d86df1cbe176c2de94972002364c9a791b4a17f168c85f86b32bc542fe3168c1504c20a341e980e908ce59c4bab953d20672eac81950b181862f5276fc161232d37e62f1942e9b6b38c414d4cfd85fa506a57fc5ef0c991c760b0871c82bf057c23381612e46246c38ed867232d1b4e0618d7e894b619c12c4225894a020c03d84672e46057c0b0822509fe1c7412c422588ce057c0618845044912962e184672e46057c36980830656084ca5c8db50d3612ac22190d704625afa0afc15f00061294726415f80065f74a9197af02be1f5441b8cfc82bf548c00189e92fba5ebc0f88aff026a119c035815f19ee2f9c7264cfd92064b6c66744a580065f7421ec33f2a465eba209d8d506b50896a7989630106104c50784a509965bf49f980c3055608fc0b09317087a449c88d8f6f044a42fc116903d19fa44a46fc90fb21d2435c88c862728360ed4a10441381065bf4a7993f312c601f411f816101a2008ca00843d224e3dbc81e97b921ce09b413b90f70756445a12dd0b10c8e201c0e5845d080a16ec2e3855108263b7c12d8b9d22d9104e323880703961544858845d080a10242dd85c70536104a639cadd2f222892209c41318e547fe2bb8b44a39b328c2378ca4a163191c22e8409053658f421d50ab948e029c58c4cdbb0122fca23bca171a0d116e22d846108ee336c9e3801b2af142860488cef25ae17a414c8e3d0a4647fa813cec1269656b27e2c25302ba4d327b1c23f01053af623d800c9b7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5243ff48f5829223d273bc14924ad39a60a492329c570524805435f82920d7a711c1491eed38660a4905c9c2705247d9471982921c626e5c1491b95185e0a48616848705241214e0f82923a7a5aec14916b917560a485d49c1705247874a8d82922a32702c1491cf91a8e0a486a290a705244294df582923ef21aec14906b917ee0a485fa9bd705249374de7829250626e1c149212d353e0a48d4e8acf05242b34851829221426e0c1491e6136de0a490309b3f05247484d9782923d4a2adc1490ab51a1e0a486869b2705246cf4d8f8292370a47dc14911f536260a48d8e920b05244824d81829236026bdc1491af535de0a48d769adf05246b74d638292358a6afc1491abd356e0a48d5a9ab305246ac4d478292351a6a1c1491a8534fe0a48d3e821f05240874d1582923452691c1491a45347e0a48d1e9a1f05246874d0d82923432683c1491a0d28560a48a148cf3052433c477182921dc20f1c14903c535962378bda8ce7534424c97e88017002c3394d2f80ea2b32339c00314a619cc2f18083171e51b4566400b8006081433985dd0f0e19d467c92833092178c0058eb5171e346c4c486910a06292a68dc083055d33fe0a482b911f52f5e67f8bf2965b2f5c0538b2c99ff029c5a54cf78b022ccc57e4ba782922e9a64dc14904aa4d641728d63236e1d8a63bc4210e8930ee0f8946a894f052437084a6981f35149e74beb84d60a8a5f4c6eb0bc24c6a18dc2c906352f7699e905a931714944c54baf89fe1b1ca684b99826a1df427a95ea972f20ac7534b8988421192358c1490b3a1b6c36a85db1af61ac47de4b6dab664a4c9bb42bba9e64c2c15d4b23a91a26f483e4ae78bba3c6254ac16101d1295e2238a5717d6029c5a14389a3622efc629838916312a2602495e894ab18fc030995094a30c342cc92ab27c21fdc2b2879e945337ccb3b4a2789fe62e23e5c3bd235d09ce4e785df06da0a8413582732fe11e6ea91926107591dae8b885b122a51d962ca858f23191d762cd9050878702e43da43bf93361fdc45e83010e361572173c599061a1f2a120c3df01221e6a0e6c43108c905266f581491c46289c3b5875d0dce12e46b28a2905ce365c120859916c21fc43fb80ef117a3994705959d2c0e379a0a4cd970292386436f8e0f144e07341e183bf097a1acc3b28d651c26549c93e830102ae55ca0a4c5cb144e1d743b5814894530c346cb4a27848234bc6cb954f1be926262de89889417083c67c86410d9a493a500cd470dd527ee0b0808093cb0804c1b4999a35a117a4a9cf8301ae45ca497d07b1b29245e0cc8f2a91c329ac57780751451234646f895291831a0c9ca48458886110423d84d0904b066c0cb8fca9013617c51542b580062fc45478bf317ba2ed2058c635056900062d88d03016222ac00096908fdf3f447b187cd096e3ffc2cc84ab1fea1a04797803b2b051f3625b82e88f9700fc5b0957d23361fe2243c301049a55f2012c025090d123ea59848e8f4b165485041d583a607523b4c1f110491c8e067928e87830f047d2449d802a1272368cf9f1dd11b3e3c192b88d1b1b3c957455389fa154a0c4c1892511195652a853f133117b60f68a268057000c01545d5a03e13220edc1db1e8504de0fb81368b8338c45f4456f8fde49ca2b3c59d2855155e0b0891689af5c2c9114487803639da239c2110f99116e10885d4881f258c49743c582d639a20b2c34102c90bce1b682f280c316ec0304333830627dca1394250842588c5058cd30ec24244c7b8ccf081e1dd4199848d09320f1452f8cc508ca07dc1fd84d715bd103e0c184670696554ca1284210ec263dcc5483c58396508c8d6434b88ce33da199c42127150c2e44892fb113a0ef43f582b5025a519216ec41527c90b5e37f862d04e31accc1d42038006080c15442258b8652e2101c02b054108064109670836b4e8c417860304c60a920c2c33114a105f66318c5d1c9a11ac1994111a1562efa04dcd470e4100ae015809b1cdd00ae04d8185013600ac2fa8a890b8203940fd8111050203a40098437172d044604d802b0b7200ac08885f5151206d407281c9040227ea088c11102fa00ac04d82010b7105f601594350b8204443809430822300ac04d8bb32bc500ae04d85c10bea18ac10180e92d0e11f421b84330056170ca5c83271b1212fa015c29f040603a41e996712a7a10cc21b847d08ce18b404d85c10c0600ac00884bf259e0bd40be826104ae16f411e826b022100ae1e996712a7a159c015817d82fa4d3c135865f164642bc55b8521224900ae1e9968704c2095c2de986717be08940158c3a844b041c9954203813606162e081610dd1026e74d809a82fb273c9a791168223273c920409b8222026c0b085c10bea0844313943e813704440be8201013505f6088862d030a080c04d92cd08ce05f427982110f9a305477042038136643c08892cd02fa1704101862d07565c22101c09b321e4b340c2846702fa13cc13595b926a63b82100c5f504c2095c2ce8768830b026c088862d02fa13cc301931701d229d40c282772952057c40483ab2265061604d81110b82189c2da821101d2283c31695e500f601f41e285f511a242c416e90288223026c0be85c102220a7c135820125c6061421a84b9095611840af830a830b4c5c1438e41030908060be8111053e) (q (ReplayFast.packedGroup 6 0x28f49ec842116621104301982089d306e42748d30882f259c20b8421091513a66c681991d61105e1e481c307d6025434f874d0e9214bc220865f0c0618b45ab841709d233a4658872511ce20f4a2344e9a93a1d449fd80950d3e52743a8874d0e9214bc659872525aa239220bd49d0ea214bc5168b5530422cf21e4c9671a62070c01e8095031e620423e847b040a105c2d184330792060c38f8287110a38021e4c095082e06e44b381b30e720db4301988108f611f434f949d0ea21d3429887490a5e33945328ce730421c9465688e50792230cb0e8bfa882f62040e183eb0a6214bc20b8440837313c40dc84e912ce0254a4e87510a6614bc25a84bb0cbe38d428a851721221d7c3aa81c703a2534466b8b5319c6326423e847b062a0e045318ce10c06608465544f1b13e06e64b38479012a12ec0dc84eb8a4e13c20dcc09509761e4425a85350a6214cc5718cd519524a4c0dc8339190d06e629a8531012a12ec3c88ca909d2259ca4e875103720c54241860325863372274c967012a14c429784b50976215c2a9888d08a613a4275875f03a21464664488d92ce025425a84bb10ae62042a9c5350a62221c2298cb90a4f154c3ab8526910f13a484e84ea90af215c278c9670a6a14cc27848578a6214cc2978cd70842337a346cdb9033636aa293c7550ce513de7b18cee8387215c29a85330a5e070c66184f188f232da1ffc183126d070e29384f71ae634c40e188871ce1070e27b8857012a14d4298852f03860ffc6648cbb13e262d40c18453080a3bb422043ff90ae149c48f41c390ae149c29a8531038607fc0d681831119070e27b8e610a4e58e46988095293a14d429881c30e9214bc6648cbb13e262d40c18e9f035a2b7452e81cb03fa328c4bd84f10b46167c73a8e731b4a0ffc67744f1885a38c42b9868d08ca13c4288890489ef215c29380950a6a14c4299852f0b4e13dc2188931199232ec66189f1316a060c2168e31035a101480e493189ee247e0ff81ad030622e629a8531111b11e465c4885b1124a2cad144f79a6213dc44281991c2913de2188d793112217443e80950a6614bc25b84f71b0d215e2938d3112ca25ac42b895b110f0664442c5350a6214bc5a18b492c462d1a42bc95b031e25ac443888510ad221e04a886f310a12c449848578a6214bc29445279bee12f404a42f98b1a0fca16ac5f11a1d025669880951c4a0b544a1895b129e0be4498988d111a222444587fb1172234c4d88ceb1ac2247c4ab8dd312b10be6b13895a85ab389416a85910a4e00f49d383f3108e2224c468ea50a4e389416a803d0b220fcc4238889311a212c3fd884124da36e495589b105f2397471c92c91ba60d1c6ed8de08a4f0b54712852710ae10c444381151271221e29388570862221c2598d78927336ac7478d79311a366474048878a4e0b5471289391d0e623c4388887311a3a3a49cc43110af389416a88570a4e399c16a80951c4a14d42998e710e36623444488b919d6375c49c925f0d9e108424c8cd89273627c21088cf8932335a42bce6b2c4e39c2293ce2505aa14d46f8885d1112623473885351be22174444988d10e6623c7528db90a6a37c443087fb1d0212cc6c54417884233220cdc0910a6a14c4c41819a85ab388404ad00b0a4e389416a84171a7a02546b9988910ba21cc257988f1cd5149e16a8e250b2e215c20b80951c4a348449c884110de623c2578d4a882f0b548058b4f1c4a105c5d98df70b2e215c6a88d53119e355433485271273364469248cf8a6614bc27b95b121dd105e814894c85ab025480590011c4a35047338d79134e2104437988f1d0e00f425784171d1502568059001169e3894298852f012a0b5446744178a6614bc6f642d59c4a2d3c800900b1272162c04a88572061066e298852f310d025629a85310a5e34f46a0929d1aa6210442380ef109a222404a8419082e14a4695808b0bce066c1418d39068e0d4c16a8d32927324e480f8d3d1a8235542ce8669253a354c293c841108e213444480950a4e34ac38795e2a03f14c4297901f119f399c94e8e8f119e211a80fd01f206314c42979889313639c2467c199119d24e64a689392053259480fc59710ad402e8008e25086e253449c895b0a6214bcc44885d10e62224805988712d5402e259988f1261400621989669feb165cb26930d1086158c4564dedb12259325a7cb4f1c4936663fd888c969f0a1c4b38d99086e37dc5a78dec8a4f14c429785269f7b22142944fb7b1b24d3a7d9c08f26d9358638d8d609f4b000c7cfd6b52f8649f27bbc48d2ef5292e3b186c314953d4e2e58d289e9f18242344f438452095a798c02b1d9310cc9df4ec59d8a1a1a206c6b31d91102e206840b003a1134a954f2ba7064e2278cd04b23063df48bf87a522c53c3e7b48efd829a2a3a774c2570b713b86834906d0a0e41c276fcf5b033242ea76ad6bb04b13b26764843713213a8e75193889d934d8c753c5032a69245e76a89171d912426778903d225600d42cc95f9043a44843fb92cf117a2422751c90f15120ba2500cef922ea3fcc823916b0b3243120a4c1491401026e0a4809a9d3f0524b144e91829252f25cac149172902760a4809c84fb052413e4b0582922c121abc14906ad11de0a48476977705245dd4e7d82924c126d8c1491b6129160a48a448fff) (ReplayFast.packedGroup 6 0x25c19781b12592131a0d8c09725c206c403f41b7836e01fa197c3a10365025e03f8097036f0304102822c82130d6c95f4097812e06dc08481ab00fe0304102832f286a08143b393dd024e06a40d38e7d045e386204bd709021201fc0608205076213b404b84e309db420423144e384b2098403394c487635c248aa810901820814840843308ca025c70441b7821206ac03f80c1040a20541d094e326165c2484084652542025c1304109818206ac084807f047e596c0c783b1102a0e84a718e410116122caa99047036e3a247bc43b1835650d4060810900fe08fcb2d818f09c6122c1d844e38182596caa943b1839e10d407541ab80fe53840d587592c320ec427194910452579400982590aae095a271c1ab0c96190406083a72cb60ea631886552cee40242e584f30916554c7cf911e835753841d481aa87631c04afd43a980fe524c114936322aa0e8472c41ab835601fc0608205045a0cbe9eb8d4e845b1dfc94341aba9c201fc3a1832f0aea08b499782c3248e06aa197d15500fe2ef42f08e088213188403f80c1040a0424156c7812e6506c611f83b080b30164a6240eb855a45d48238f7922be166471e40978c2a16ec73b407f80fe53841d383610182538403f808332163bc203fc07f29c203ac1d3832f03620e840d481a70e6e1cc46a78e0f012e020c0f185b909c60ea4af29265064a3a421d4d9770582382c768409783620e8419780eb00fe1cdc70794e1074e076404b8fb732ed025e04b95e4836353840d881811b5106c6197807f074e26fc0d881c922aa4d3c1dd8e090d7a3d82197c07f0bde1d843ac8767018208147048d470acd0ad63808e0e80ff1d0c3bf807e84cb39ec93d407f84ca53841d383610182538407583a10e7601fc0c780830b7212e48d2407fa676533400d807f1f8216e2132c0eb26c60e84a708f6926761dfc7e086e681d71dfc075961929c20ad40d983a1074e58e47b48911150e008c6b18fb681d703ac0d987370e62351c87180eb03661cc430787fe81d71dfc13281b307425384060965b0e1e063c60a84ed2c720ea4a1a8f870a521d9cb32864b065e20fc964848b01d514a63988f608753020c91c8c1504ca0c3c15a923d07524522276cc1504ca020c15a828b21f20c3c91c83a985d206cc1d0836d074e596c387818f16e62dec5b88813106620a41d488c1222a3f9c81d859916c237f43fb82d10f3d0ea61d08b7106da0b1c96492d924a62de2132d4e1036609943b082b507421c3c0c783a91a26365cb329239003a43e487a828b05be162c0c888f721c90ea61d3870f1a52020c9a782e91211099615a81b30742538406082052cb60ea413282b5074e3ca2132cd810c061cc46a7819109da34a472c8b7b145e2df45b8826516d113b633385c5047641847b243a98ce2353c307861b1cbd0ad617494e1177d05fe310955281d7411c7f993a922e903060fd83a92cd259c406080bf035a049c1d49669018202fc0fd9671035a05fc024835b056a12cc9b983a11cd25a1c075965b0af215fc2b88583086e12e425e8f6926c62554276896d22190ea60bf937301d610dc1d484eb842225a21d4c0eb010601ec03e817f086e05840fd8317262614a49b184b92c2d0ad60fd816b210206c418b966882ff05fc0758467074e596c27596692d0e59c406280c3018202fc84083a9074214bc30187370e6210cc6cf93bd056a272c09342b5856a14c627994388a5f1dfc3598fdc89d705fc0fd808300f648840d380eb01c234fc0b093b91a2a3cc4a04993a82ff60dc0d992492ce205fc0418317047e38cc108895f1ed20a2c8bb873903224e5a075c1fb2cb206b40fd80eb017e16d4074807d2cb2348c1ad94df01865c8c2759081075235bca6082ad302914a625e81ac89d7596cb89815f01d113a627986e889cb124c00190dc8793177c00188df0792334452e8b4919462fc40538777280602cc05d924b19750f2646f85df00060f242928bf514c2329c053877d280602cc05d924b197d0f262ef88df15fa2cdc5a687752eda373441d87c707922f6c1da84e5291e2d12272cb19000628ac5488b29316652c45964429a4962d0a1e4c003145651c4a01890b16850ec60c7880a85ab167c6ad8584838716ec69398b6837f09745cd41b99f420af20cec24f2669066e3968d0e832f37cc2cf82d50b09025604a819709d6259c45c8094832f628469881973112213442089cd0385065e0dc81c31a6214c42978e8f1af2066429488892b990256298852f1992025429a896708f661fa04ac3c912ce070c1f58095032e0a1c0ce93d9084211f422082050b460d7438f94a70a2a074caf2868f1c62119420b81bf09ca37d43c58b2b0762066a0dfc2870e9a06fc299852f193262645318ce10e46206461844178b461ccc30a8d890b0906760cb82870792259c69885350a5e2d440ce8433085213a414988cf0e0e373a0cec197050e070c1f5809508820d744678514832f065c4b385350a5e11f465d41978792259c0e183eb012a14cc29784170916108422085a3033a2bf45fc819703361ce431786c70f1635ea0cec967091608140e183eb08421104b88819d21ae08fc278c083292d06760dc81c31a62553c3468d5c833706e46988e571fd6066c72e4197837234c40cb819d1b15105e1e481c307d652743a885350a5e105c5fb8bff17ca))) (q (ReplayFast.packedGroup 6 0x20644e783af226904fe23e8a46819714fc27b843101a2122c09f874509fe032a09fc4f709e6172c63295691811031e36f84f7097213cc21884370b42172c3858205018e04fc5cb82e9076a0eb41a381810cbe06b40ff848b11b208ac7b48f911a0d04fe37093472e9204fc1d948d997622f0c51c9569178904fe218865f068e031c38582050dc21b7c27b84b9086e16841ec92e9027e072c115881915161192115c44505d208ac7b48bc111e108ae32196e3107d031e38582050dc213dc21885a1018e5d2409f9347076652bc9d687450c9626d4115835904f22912063c70b09ee12e421b85a1172e0ed446c8f4728be031a46cc20503660eb40c08819035a192c0ff848a8e1713dc25c843702c21b8436f89732d0638aca348b9689ef12e421b818d0cca341c70d870b09ee2b445cb44f7886e42f42d086650cda341c152818d09721d7c7738e1b06be098c14384ab0dbe1c2c24185e31d7a10c423384f724720ba475188d9206a093434548e585522e5a46cced71e0a188c77748cf9e0e055c78448c1ab6633fc15e476d8eda33ba45ccf971f263e6c3978f44914f3aa428c48a5a2d645d4823872f1fe5223680a91c1243a3c8491288a3244d22263b883551ac5221645e86a0800f0a640034869860636f242bc59d04c11dbea79876e80c3018422e483fa01212ac9e34061900e01844de91ac9033401c6834815a91a095a409ce4908b920063fe80ef1a02533a15fc641000608143c388010bc652cc2eb85dd26360afc3648d5719ea17f49d792d1178e326c15285b8857f20042ee85d70bc6190400182bf1c0a535c7ac826f27e9200600182050f0e4e1c247c611091d1cd60e98faa89ef0a1c33490bd0bba000c1028d071dce1b6436f866d0bc6020c00c807f088212e4255912b054a17f41af8e37137248e433d956f10010bde1c689aa84cb3fa421b8265225612c42188911100200fc17b8f99237a47248e980f910250bde7b78265225612c4890843704ca44ac258843110023fa44889389060e0bdc01c80f910d2449439a9195235213dc056958701a243fc9818dfe89ef1eec3fc84f69003200483642658d3e10dc4888431086e44ac7f482651f3246f401c91d30332568c3dd87f911b241d2132d12b0b223fa47b79125223a00e40cc871b04c9204e0cc873490033fa407c891120e23d1472a906900721cd23ffc07f17b11fae3418ae48d9b237c82645bb8b76351c5c4880089c31b542fd82d486c300f401b80431d710b96172868d14110b9676c8ee51d9904feb4183d90915001e06b859505f64b143fc800723c1006682f87d7000608143c382e5003215ec2b68c3d0d2231ecb1c98d8803304fc17280192c720d8411883ba86c3417c63d413fa68604fa172c7d70032000c147c259101e098209fc7870fae000c10290bd1f1619c400dc63b1ebd006682f87d7000608140418787003254fcc0590bd1f164e1c338934f0c7604fc3488cf90b4e019411c801b003a5d8417292ad06c1006631280830b7213cc301878720be1f5c001807f269e1b249b48c1524e20a3c2d193e70caa2a0c00c8467086613845ed950f095a42445c940198d9249c4001820513c600647ac86910d991f5e3c393470bc62eaa3e9c4b9097a1b9a1e2c1fb036604a41e240d98fa61f5c97a925901b116de70d8d068b07178436f93f8894f189c30a8ec488ab00ac9e74125a23e3be47f99145024a45aa139c4550b6e1104139848508fa1d643f596830006058427984670ec218c43b385cb094e030cb348a751f4a09cc3ac968302c25a1c3b3967f175509ce2db848508fa1d643f5968309e6160c22a84670ec21d9c0b080030882129cb0c9125018660b4b34827317c516de242847d0eb21facb41800302c213cc22a84670b6e18c42e5860321c600ac57f823f29225ecc0f287ff101765dccb947ff800649f4b6496b48fd740242c1c4550b0617bc2fb84408b07058400187610eb214ccb9785b71ebd11562db87590ece05840018f470b42548cb3884552e5e12f4c1b847d086e1fac50a85850d2240b415289bb0b051fae2fc84550dbe058421b84bd054a3c3a22ac4370ece1d6400181611e8e1b9ca918485097213cc23e87eb2c3259c4c1b902d08a91fae3b387590006058437396192a4659c425c98370b6e19342fc82a5076a33da3e5cbbf18ce1824632456f85824fb211bc2370ade42ca3d0c5e31a691e7e02b84648ea33a4c46f474d875e4aa41da474991be476a3a3d1472836412239bd1e923de479483c872f807e1cba20fc41f1a211cd60ee87b32b451cbe5b087f90f9e1fc4437830d2bf2630429192968e4b350ca2c4723808a1c7ea6286bd9cfa04aa346c3011499186e1808ab08c1f3a4ca8145c584261bdc07080e3146e2a322c1c203179515fe3a38a9a8ae30c8c12b45678e721cbc138455388f2153a29acef52a9e3b5a299c59f1a8e179211cc61d047114beaa790508a53496cc1c44ed8006081467c44e3855625e46a243b184b2098402d8da080ff1acc03f4095812a1f2a185c09506150e8604a9462865f0254c7a42f3812a5562178c0952929071604a81c4836f02543d041b1812a1faa0d5c095114d03ae04a88a481831cd43978770812f0bcc1788fd080ff603c0db8621012e03040d582e9036e0cbca1a807f047e596c0c781b1086a315c21b80ea8363) (q (ReplayFast.packedGroup 6 0x411c09084bd22ea158c3408ef9223e1664181956d28c1158e0248161283d0fd6823916f0ac645cc88f856d096a45d438d855d11a621241fa84b322890fd602183f48adb0c0c2b645638966158a2b6c4b522e9158e2ce8121296613748a2911f208e12a625a84a889bb08fca2f919885a70c0cb6741258b5a16bc1d04121824a3fcc25c911f228a04848238ddf05a612a65a09174824b411c08a84a9289e411c0928121095645146ef941a895312b4092c121095245d425d84b7024a411a254c1211df21374254904689bb45ac34087f10fee21bc26e84b91fe645bc688915f086a22148b944dd8ff221240908ef9228a00dcb2644a9a8c2447a200c43522e50b4e36f82d281ef03dc77c41218802048425b84a915aa08fc25588a522dd12a609084b722ea411c2cc84011fe6447c182917113361fdc45e8e65095645aa090c40102423fca200c4b9228a0114041840102c212a411f904728364e7c73f9374895312dc169c2d3228910060228081097612e48a2801d010608fc022904728361af492a42d387d60b4c8d0911f208e506c18184bb22e90b4e8d0911f0a564f42113d4812289085ec88916a82433d8c8239145324a447a07bce2f22a500ce8238ef902a6442417680f7047e55f488480ef218e083c77c82610bc6411c01982ed01ee08fc2ca859922e645d409087f9042e0a1c3584121a08e054c3e795f481df442417680f7047e0c440778ef90066054c02888010f4e01e2077d1090622088417680f7047e0964823803f1b0a45d407784b7096245b48b5987b260e345a077c31105da03dc8a296bd0fe21fe43fe80ef0f9e51dcc3d82d322a645ac2b18d05044e45b40ab81208753201c4a485c086ef1aac3138615040a38c42c28ba703361fa2192c8f908c50be6760947f05f10b569b8840f16d90ade3bc85472766195a0edd76d07d22cf20a2c8212a7904ee0a8963c82171e84a2f41018f1223d2076c5652181032e8da8fe901da0554aa78f0c80c7018c080810b0276032c2de823b06424acc14382d51fd1032e959813b02160a1c08085bd064a032c2f0813b0216040403181d9039208a46bf86c3028a076c3aa87611b81051674688f28197042c0e492eb0bc24acc09d828702023fa41d4806303b216f419282291afe032c34d8e63144e1b2c1fc82b681971b0c95981c903b2178407285e3047e018c2de820f03b61d5450b900729ae1a5c28184ff18ae0514a6080cb315e273c39b43259fd207240e88d5906420b567789103207a44ac01986228277042c14381011fd20ea403181d9039207442de813b09624acc192823f0e163564187832105a90c9638593ec85ab3bc4881903d224200cc6be8216827b167c36f82bf0bc904ee08580630392074409d8143027a21ac4788db68277018c09d84dd10d504ee2cf81d10b7a083c09d82d5064a040436f84c0864b1a3c25485850bee3a4a16ac6db064a1dc42de820f05aa17f42fd8fb102020ddc12a804a86ef083c2de83250ee20b542fe806303b215ba085c377256616f4031810b0bc608ec190830f000604041d48ef11fd2440c07b903d007e1b7c89598691b090dde031810b0bc60b9e15f93ec821704040858377080208fc12a8fe9207a3bc4895814d05cd137611f83a921711006085874086ef042c0808fe90752083c95985b9047e1ac447b814d207a3bc4894911b007e390cbe3410b8dbe042c6cd81011fd20ea42de820f21c60d5c11f8d070e1e28a481e912b0cf61664acf8b60821716f403186df021608ec4da8321207a44ac88c87eb2205042e11f86df02023fa41d48063207a44ac01f8f5d043a1fc43fb80ef117a399489084dd02160514187832106ed04062de80630ada4fb448482bf2d4607649d786410202239c11d9745075210042cd86250882110c2de820f0cda11ec573459b8b7a018c9f681d9275e08ec19283a9041e490c686866918651006045809f223a3bc481e91192486446c01a859b07e6506c33488410802377a484c56d00c6040447383a91212167492149098ada517a473d74527da12e402485b91bba12f480446cba8fa52322b6c255047e0ea4778903d006a42e425e84b3225644842cc8cf3043911ce63b848a8753239c12a806303b207240e885bd12120c8442992cf05c60b7c70c81450d2a0ea413593ad09fe5be21d4c8e7121207440e482550642386403185bd03b2214c0a283a90d96242c171856d0af60b7c8c985e3047e083c15e92eb201249e41a9847304ee0c4c869802d1cb604a42ef490b83920764429832105be464c031820f057a0d4c13b8313009200b21d4c1c903b2074470c885305c61a648c985e301ca4bac68385010c960ea2484c90f12124e0c14388e7047e12f4cb9490991ce243c2f1823f041e1ac49c184bd1fe123de03185bd2aee139c94988c091e31b7c2cf806303b208a46bf814511821a3cc5c48e791ce16f4041806327da1b7c15f8cff0b72438c15248e78b7a018c11d8321121d1c2e2cf8cff0d5a153627182c0834f069c0d481e2845714ac88f413f81063be2065c0cb09ee119c2e5813f091615349758c6718ca314c58c838d2f8218cc62e413f88f2318a065c0cb027e14fc27b848b04e6003425c84370b421b6437080c72a4608aca14945f040636bc15292f31bcd08ae27b853f0916548c139800d097210c44b984ab13ca) (ReplayFast.packedGroup 6 0x512a030c47d003f0fd4017801f0a0612e425780c5040a531404392a100ba015c02d823f29e6118c3b387590c7e465c117858300c20a1c4f583d5042731eccb94061aeaa01849d2917727bd031600f84ff02c20314a469196818b0fd400f84bb02c259dcc51401f805e12a40b080c509ba007c02e821289bb00bc25480c509ba00a41fa802f267204aa26ec02f07ea12a4062816104261ba4c919327097a12d414d81e109ba00ac2ff809f273913761fa802f0952058437484b5018a084c9d69207232d12a6254944b040a118c10987670eb21d8431f86430c8e13745f4853289bb4024a2584628953033404044018f0e1b921fac3f50801127e5ec83b4891f0aa4243c5df076a04fa077c20501de122a207d8a302bd10067e880391e810fd601f93c087bb04fc34443c5ad0e0eea1d0c6ad1c62343a1a7c0d11f6602a21a2cbf517e2262c5f0430f913254a217cc6b304590b2637a82c906f60d3a16ac003199d0a26b5397ab08c5073e5ba91f92d5e3faa0cec19d17424bdc5d2419d80ea37a209fc19d001a04fc0a8ced5010d04fe0e7848505aa067409f81cf095612e425b800d02a215543aa8289000648fcb2c851909a22ccc1538bf285ab054421f8485039f04fc25584b9096e06740a8815f051210c40e742899fd647bc7ce857723da46ac8f291e90e3616441828eaa827f067400686e9264e12f425886b31fd604fc13281b3086214541448e9b226e055c53b9138851304fc0ce800d0dd210c425e82651fd612c4144851326065dd416a91e305da467a16ac19d001a1ba425e813f04ca3fac0ab80470512020402d84b1313a144c9819775170a06cc7b8903f033229aa144c19d001a04fc0a88f15091504fe0ce800d02a221ec09f815f2aa608ae7278f94827f067400686e910f612f47f586b309624c9c023816b23ce46ac8f48157027e0174c4e81e1078a29da09fc19d001a1ba425e813f1fd5089e73780868427117c40d8462833b084c0ce8047086211f409080808427089c25e84b9201106761fb819d0972089a0cec16b008e06742128423042612c449784bd02a208acc4a82a90afe20ac5f6422b82d6011c1098081313a015c35693b68427089c144822b000618fc109428982a20aa2115c2270ac605444158cda844f0544472419d887e0546113819d086a10dc02381510406020208ec151023a020414d97731b6a5c7496f4227833a189421b81cd1322085a0e6c4370065067621b85a5039a12e4113819d0066085c20695e317950676113800d039a12e42558435086e067400189e300663cfc4e0926b2c85067600181b32fe606740194227839a12dc2d282270c7e3c5a113c435086e4e2cc4e845c839f0c4c89a41cd886a10dc2d281cd0456054414481cf097a3c5c11342899cde58f2115c22b039a10dc2d2860328f657f473795e30512342a115c1cd086e085c019422782a24e2ca62421782be554a109d89d27c5073e89b80330366160489c8541169107360b5848e833b44bc7b88a57226104fe8f5907923be46ac0ce8301027d06768f59079049e46aa09fc03f2d9d04966798b60824301743cf40f78916109423240efa35a0732019c0430456010c7f9803322ea03dc258916b01f201848b890470b1e03bc092957c81df03bc0218ff3024245b40aa813e824b01848d040efa08e0484021803322ea03dc7f984b122d603e411f806122e245b42c7911f02ae21b2030c03322ea03dc2d380431fe604848b6911f02ae049411f819d1df2011c006816104aa12c4823852b040a431c8b580ef01f21a44abe8e310b2a1004030419d833a45ac0199175096203da0cec06b024a447c021852b208e5cbc7f985e3047e04848b68157006645d407c8487093e165414386b122e504960218ff301ee2b54090916d223e055c2958ddf14f5042e12a810a81ef010c8a2911f0a5603dc8238f63283503de0218ef9228a411c88f852b32c900ce019869f039e010c7f9911f208e00cc8a2830d32ca3d8c77c40338066011c823859900863fcc186803f024245b434f911f0dd2055c56a8da72b2609542ab82168067411c2cc80431fe60c3434f812122da3be40aa911f1bbe581453d87f7140200cc4138345259d010e021819d097a45d48b7860301ee468482391710b1e380c09290471ef200ec02184bd22ea03dc8b889c5223d04963fb87f3117a1e6493485590ba21c5c3888124833b03dc0ce917522e6010c8d09047096645ac8b786810d4223543fd8cef1ef1067625e804381ee468482391452a9e0f748b79145208e03dc6c888430f32211c45e8043234245c47018603033a45d411385ad0b5e49a42ac87170e220e820cec5a3208e451407b81212342553c143941b1b22210c3cc804322e2163c88f8aa305f2067417582fd0952011486385590b561dac8849133041e193c0828691051a21d416a40f78ade167c823856d228a010c090916d223e0c3c77c8ddf32ca05746c8954f05d60bf4576884b221244cc86387b10426041434891b32bb637fc19180f706aa5f2436d8718861f447c2b7859f07ea45ac823812122da011426e82eb05fa442489981050d2246cc6ff840f061e4a4c4ea98b1218e46645bb915289bb15b48a290471a760f7409094b30ade167c2b69145208e1374a0d456fa08e15b48a283f522d645d4340911f060622a22b6c3f522d6)))) (q (q (ReplayFast.packedGroup 6 0x15ec2f98c788d9703e428381dd1f791af698187228d6f0204090848a8d4328dc1e088508d2f4774a2f92ee8cdb10dc54a465782d642d2326c1a703ad18a69dc90d48aff41ec4978029093615fa311ce5f0dd5185ea23888127c90ace47694850565184e68f87010dda18f48ae4493957229ac2928abc842b3c2c0be821509251006b3b8400858b02cc0de92cb058917e66538a6119a2359466941259eaa3f2c79d8fb9176e093c09245f7a29a3fb48a890c30a6e441a2e9c3d917b1103e233840e83271c240c943cb87260f2a1e1c46f078505264b18c0e804b1b140a44013802600922e0c6b31d2d149e02389fa83ab071c0ea449d8ef61da2014c029093913f627e852685b337ac2c2427d8b3a2eea107c20f05b1043613e810c8b5f49dc26445adabee51a2150c16b19210a461508bca815f0a4c5e8409d852202ba04cc09901390e563bf8ea083db07b41ca45a782d62e1a2cdc6290c2d15fe4b193fe8aef020ca62805b04b2020ca51807f298a016c2bb82871cfa4cdc02284b9047e155c109457784b2178c1ab4323a0060c8c44445338b6214ca2b6cfe920e60c348eb4555ab720d5c36c8d4e85db3ffc88a82ed1371150e5d49811146514ce12795c5133514c610284672aa6108429883f7087514c621098f72e224dc41fc843a890312644534459900e1d849f44449a05e51040de93671125104e8e794ae861f0c3c41641598c6a05621d4c1d70022104a1acd86916e90d3e44c8e51288220c43f181e72c1e05c49f2814b08920712173c6b726dd08f6718825b075108e673c834e83371bcc2404185875a01fc1d5413d919e4ca40a988ce81af0614529402f89160056aa9803280230044022802f04ae010c00a801325520b7ca2c82290ad90046022802f04c2095c2de893500860a9400b80110ece1d642fc902d0c9a17847af8be9095e4f1a008c045005e095c008822901ae08fc14380490425004606b8045005e098412b85bd0b9624d402182a906da0a940098011047a64d4c6c88fb0d92341cb4382ef2a6a195462b8c5318ca184c60440d7808a00bc13082570b7a004406b80c50479035e0218045005e098412b823f054a0a1c00b826f01ae23ec3c585e119d9035e02486df095e0bbc3a38c7f0d022782017c043054a0114008802f19f60abc9c0886b018a01140178cfb055e16f40088043054a4e049f68015027a035c39294590eaa341c52540d780860124022802f19f60abc2de801127da04f41778bab248503067d0981e805f004400a8049008600bc0608ff10a5a03145d540c1854a1d643b0967727e23fc4296981f057208e2017c043054a01140248015002200bc3ac8761270201943b1853308b100be02182a9054a0a1c0228049005e005400880d701820b9ca14876328b2066c68783590e1a12d47f88b750a0a15dc2bf42e785ce0192060c043002a0aa43bf872516ea0bbc36a80c088b351640cdc2ef16e9035e00a86df0dc21b642aa8b74808701140248017002a004c00886030b36172c02195b901ae13cc36f86e10db2066c2988065055e3794316855516fe2dec5be84590a8614940938aee8aab390444482ee8a63166c021859d0c4a517a0cdc50301af01142cd80432b72167430194b321c6517c36282af01ae54d40cd97570b4e264206bc043008a166ca598de50b3a517c1578ba32b72172c00b801300222e8422c80d7024e2bca22cc46f1c2d035e3018659118e2264a20862d1749010e2cd80450b3a005c12b85bd0086186498d878b047e0a1c02499730252435c3168015002600442be8c7b0d12155429883ae8087140c22c8043008a24d406b848a88b3010c2cd80450dc2095c2de801104065a1c139852b1a0e0fd411e40d7850e166c022823f0092005c12b85bd21ae18b409497110e91010e2cd8045126a1b8436f801704ae16f486b823f050e012402180e91322315caa98e4105de0a7c06b8d43275a116421d40d7a5c265cc63f83031e82410476b904301ae59ea2cdc049008a0a1c9dd8cfb04c2180c312862d0b3647642d697571756647c91d45ad808a098467d8017002600442d381272475169e1ec847921b5166e022804301d2470c2c1c3d9175515fe82090510b260fccaa78841207635a482442ef921e21a417790528aef553c990456f8f1236b22b6c57b256d158e22984408a6308a400b801500220b642988fc88aab08a414f85f51d66401c16c83670a630744c6c452b81d209cc22a451988fa1342270c4ff27410fd63af8f751c1e0caa062c78b2e9265346ab83551c1d007e00f8e0d003e3b5c0188f4080c30d846d18edd00623d2200fc01f08f20184981806107ea00bc38f851900c20814062801f07ea00bc270852b0dd2648c18a84230102114c7d38f5e8a57172c69a92b301020164154882b0bc652bc02e853111b113861fa802f00c20314154882b09c2020402c805d0a61138604180c5005e0fd428c8061040a0bfc25e86b50d5a38c457582050db6176c27084408a33018406283f509e65314041880f0a06528c73e84bb0a32172c2f194af055220ac72088d88a330fd40308b8a89bb108c23240c580c24c0c06244a98efe4f5c3b840c5805e018410291ad003e0fd423d8479018a23e432186470eb21d9c10284371ebe2e2c373859d0ba656e4a6294a30aae08fc73e96e117760a1c10940c5805e) (q (ReplayFast.packedGroup 6 0x5df437b8a132a4631ec132408181c612f49899523090d01361d7870c8073273c372400988465d82002c435086e0b9425c84ab04721c640028091001200ec01c8599009a3fa4346821d0fe2213443780812036405c81086810a0e124420c84cb088e03d480740818b322052026c2e5001200e425c84ab047210dc21a8719000a00ec04883df008e2d8418687f90fee1f3c3dd88bd009a020449580d102a102064079228809b2d843fb88bd0fe20c3401d82070d021cbc07c8793009a0204068802b0ada557c8804039897212ac11c8437086a1c640028fff007221dc9138ead243d00e625c84ab047210dc21a8719000a00248be84b91ffe00ec0488437086a1c6425580392456472c916819913361fc43fc884d0f76222c729403989723ffc0488437086a1c6401c923123aa266c3f8884d10de10742b29290807312e47ff8ead0d1a44aa004c239097212ac21b84350e32001404880092176428c7ff90ad1dbe00e4756850701f21b2c17681dd0a7e4a643d980a901a204ecb214009812210dc21a8719095612e40798fdf1fb23f6c7f086810a0e047c42e885910e6213cc5f84910012132c07a87ad1fa9047e25c8fdf09563f6c28384371fb21064ad284471f9e3f54015989c81e7024421b84350e3212ac07990b720e2427c853858b060a1a0407c8e65119a2134437881b092a422426580f593ba6272079c039012212ac21a8437033203cc835906d1dc21b2c07c98c103ba21c43d9885b015211ac20c40f3833200e40488437086a1c6425583051d5a426c6d990a9024a218442e88590fa21ef445e879901ea048c08f80a92abe157407981ef01aa19f433f87170b9a071432881aa824b12ac21b84350e3242a484d804710361edc8424005800a3d5c7a28f2d1eaa3d6c7a8858b060a3994340841e800b00147e58fff1f363efc7e6868d0a0e03e42c7899b1bfa1fc4412884d10de04fcad295df1ed6445401585f5053e0d4c9508282800b16640928f3d1fd23cec79b868d0d02141c73288cd11aa21bc3fd8497000a235a092c59911721f740928fc68fbb2d843fb88bd061a00fc397880f1f751c660068161027508e625584b9086a08e47d78fad1e9a3ea43978f32847312ac25c8435086e1c6411c87dd027600323eec7dd007620b44008fe9201a0b4c80848018b322d8418687f7117a2004732920c90031cbc40091b905a6480a416cfff237e485c90c92110d1a3cd2413d20d23764a3490a47dda0d23f5c841908f2132425434083051b9108e60b082388e33011c21a84370f6d08e601580d1047215b48764239a0d23f5c849908f213200e40cc80f9060a08e22b6c7dd2f721a342b642e589720b9476b87191e0a10d425588271dfe3b3c7568efa904f3c7c769872f1e39206e2d88447143e22ba38cc4b91d8e12ac38c4815843a1fdc45e880f99e2557a400d21920221cbc90747258efe1c922ffc5ff12751fae01982ef18ad1fa63f48b1714d60ce458947e98fd229bc1988a6c8fd30cfc19a8b268f931b7c16c819a8d47176c36a86db0dbe08443518be88f634f0c81546fd8dfa343a3cfcc4f09a11dc61268cfc8ed7517c1574769873e1d0a3a4c6e706571b24939406380c60caa3a3c6690cca000c102878125ba343c39d473da91200ba1f3c07507cd1cde069819e8e631f242f74725a0121b9ca6b84a926c518de224863681571bcc3bb81f102e20e34291861713921c7c05581a08e4712e49ae471f8c2e5dec28394168e333adc7618ecb0e5e3ae2388c0cd0fce03240934345868a2bf21d5c65f27d20eaa386c9cf027d0c5e03d807d062e038485f93151a7e3462384cbb517e22a3c51d8bf5017207cc9ad929e8df7066c01946238dfa1bec7b387b88be71dfc39e8a1c817f02fcbb041a5867e06942a096888bdf11b498445bb84423d4a2dad76b03bd0a2611a805f0511066e0cd8d1b03361d04315945f1805066e21982bd0c061d04316862b033616d4a988e9b24ea3c922dacba308ce180c01780832ce25a1c2da93270a362e3c5d08ba517362e7c28f89a88b6b180cadc945f08aa16d20cdc7410c5618b45d1843308ce0af4301847908fa066c6f295b928be23e43a281d90b6b0eec5c0419b8dd24c9c34f8b8f14622e845d281f530ea2bcc9f48b9f0a3e066a2bccde5102515ce5248032857b0af49aa987932fa1e14398820501361ba215ec2bd0e8215cc2f986250c3218acb0a85ee8ae715a42b985750af20af42da8e310e825d243c592eb0c460e5c0e585ba8ddb38c447c93b68b6b1e443a086250dda16d401745f38f220af43a086250be61bb6a91848a8be70af431286190c5616d42f7d0e3040a188a232cbf117ea2a3cb568bee857b0af42d185e10dd10af697581cb2a4608143c582bd0f221bb42f985ef0c2235ecc9b8465005d0af63c592e903965a0c42b972f0f221bb438485ef0c2217d49b488f9057a095a384d2e903965a0c42b972f0f221bb42f985ef0c22201c01746ed8c460b6437646238f16188a376c78b19d90b662cf85db0daa1b6c36f8d7b05b2081498d452b98ae00ca16cc5e30b3e1b5436d8d7b0bb60584074852b2e5e11f416c46e598f6445a337d8b1102919263c3866f0c7a18ec86546458c8a40243248f5e8893149422440ab82324ad405546e1afaa3c0234ec6c30d39036603a838f02ca046c06c456b8ad6) (ReplayFast.packedGroup 6 0x5260098261002616e437484bd0d9264eca918437028b5a1c8fb82a90e9a6362092c013028a10dc09281490dd212f45909923264e548c21884852ce2146cc1b918914ee3d84130934e828b05140a48437096e0e520d5c33b13da30720a2c4b90292004ca918261002659c4c1b8145024a10dc2428a67122e29fc91d8153204506262ed822d0dfa1a1a0a4c149086210dc24280132ce25cbc715972f231216842ed82f90ea105262e581250006548c4da81492d7e4d3a0a4c14500062e8c2338659118e226423e8485173a29f44db8ba0828b10dc0098003047e05144da8ee2828b049421b8013231a094c7814125886e44a2091d97b0109047e22085ff2739043e2b28218821b5134791851f15b613d464640f58b2a087a026c367009903ce25786e881c7023ca41964e81c300441ad40a982c2095a04cc3130219018e0318328812b153c2a887572a41022e542838714f5020605c92c080f7055c27c4013802613cc087401381e6020c03d80e101c605849dc80131b1e049c9df843301020584374808300fa0384071801309fe01ec9dc8d931b1e03cc0938e070116051403f818f095e12e4b3b82c10f72548c11f80d123fa02543cd965508fa519c04c914b229e45448758f7313e6451a04cca0501ea3e0204ac0f30549004e009808102c2020c9dc807b00fa038c04a8437262608b421880a8812b058404193b900f601f498a808102c21ba427f801301c203cc3dc80832772548c071809524c238248aa86a10d861b140c2862905f1025604081610dd213fc04193b901c2038c04a8853141e02a404c84c7024a4b22054c0832a4602040b087b92772047c1d78312812b02040c84013890a000c0098abb0106548c55780e101e602040b0967705822a649dc846716722ae45ed833b06da180c91b8145054e17cc1c840138102058404193b92a4601f407080e30026048c7098485012a06140a2867921ee3fac89f813f220a35d4896409580260384079808102c259dc16087b9010602a404195231672004c09180e101e602040b0967705821ba49dc807b00fa119c03580030356052474e86f7025a07749c8854b2d6a225444c87d5031207846228c0718721bd404a86c109fe1ae20f0c33920de30da0eecc59179207720d5c00301a225bc62c877b06fd052604195231672004c09180e101e602040b0967705824ee4233806b03561bdc10083af139e052415381330c0631046218a73187d06ae009812301c203cc04081612cee0b0404193b92a46119c035812d029205141b681ab18b2077693e940c835704b4a91801308ce01ac63d93908313310c61d8c5a82932ce400183af139e0a9c3018ab7215e29cc9c88c430672316a091c0e101e602040b0967705821ee404193b9146e0dac37b9467232d004e07080f301020584b3b87b901064ee4a9180e31ad6355c7b08a0f0f12048c009814918aa0db42da414986e216d2091c123024b020c0b093b901021ee40798a3706d61bdc19091968247080c041808102c21ee4b3b93b901c603846b58a0f1ec203cc15280e101e6548c76483ae823f03cc04180e101c628dc1e08d1881e703cc218802b0102020c11f8161023e12ac2748f18823f0584079802b0102020c11f80d1021e51d42188fc104ca1fbc174903507c658143fc87cf0f76047c14c87d91256209c8b4411f9efe3e141df8f80821f058404086e881f33fe486680f92315043613d8581164903e629b910e81e70204041807b00fa0384071816101e503d68528d1c81e711f40158211088203cc04f84d10e0614443838c4f0b521b4a079c47d0882027c268802d021e0782040c08302c203d49dc952301e601ec03e84bb262a02042d688e481031acc04080f501e6110423e84ad010601ec03e80e1004e1e7c15240f58d5a1ad407a82110106548c07986b300f601f411f810d26be3d7c18a931501f2283c13a85ad0bbe20ac1ee40f981f2548c07080e31ad631ea086c0f9023e11f4041952302c250b40868c7a823f03d410880f30d66020404189bd210e283a07cc0f30d660204041823f1fe103d607980f528e625a207ac08301ea26f450780f908563d7c2d5808b01e61acc040823f02c203447b4811f274a520497c411fa29e41043b68f7281f303cc3598081088103d6041807b01c2038c07a882101f202846b840f98106208437b807b00fa03840718161320a03e47af810d1aee4c52086c231132903e62158083104201ec0718d7081eb121435686b50106548c359807b00fa0384071816101ea35ac3649923264e283c07c83af2bee28dc0c4977d0dee0434c8285c91dd503e607080e31b1e03cc359808101060a9c5998c550bbe2fb4546903f22c103d604195230d6603840718161264e1a8401cc3af007103ce3568433010605849dc802b00f601f407080e308fa03cc2568b950e3a389a079c0e101c6020c00186b30b4610cc015816127720c5c6c784850d5a03cc8c99523010201ec03e823f08ce130490984f30dba1b5c6fa828701ea42342d3836d1b3a476c93e8ac31f8503d62d186dd0d5a020c015816102920ec4079c433010605849dc802b00fa1b247d884d70d221712054c77f07610206054808300fa01ec0b093b9010102a6041807d00f6038c25e816127724c4c054843707a6123a054c0832a4601f403d80e3262610c407083af146e))) (q (ReplayFast.packedGroup 6 0x548c00b83270752051204fc0130d46098204cc14900260e6409e809f0292004c01682872a46030c04c934f02b7525ccb94099821a004cb4380a9005a005c193832d075208cc1428353013104f609e802c8293043400b802d28e6004cb3880a92a4616140a4868f1202146486f82a68293043400b802d28e6161400996710152548c06192e50a320a9c1d7870529360ea4263413d802e0a92089c4c90226131a086c017005a030c5c182a481531acc03f80a881e34aec62940a9802e17043bf80c308fa3f74b0c802331aa1752050d523194900b601686b30efe548c00b87fe805b548c24280a1015204f40168ca308fa03c40fd952300063294a918609159a548c24281f3021a13cc29e822518f50436a91801308ce5ecc0d5402d827a0434242952301420cfc00187cb0059043609e8485000611f40868abd120e2ae455d8ab3071611a2086c47d027a0284a91848500060cc41c1810d2d6a49f45628f4f15810436054847d03f6005c06184850026119c0a484f3138616e411286c9045e07740868e6d030635c20a4c48508ce2f6c56e413d8142548cb4d40a98142548c054969a81e3548c65340a1aa46121423380a1068a02a6a9183b5002e20aa050c017002613ac715402d88fa59d46318c5318ca11a462e4017aa4603c4139813d08aa000c016801708fa18542ce85db0db2388a00bc02d01e204f416c80c3020e132403f812b002e1c92016c02d01e204f416c859d0186004c0018fb5175260447d1835708fa132425f80a92d0e59c4c33891b0c1d00b609e80132e5e03c416c82730056030c24280030152080c2ed9671024a166c1d784331032401c1b580a1098a0ea4191804b11e61d5c016822f05c504f6078827308aa548c001859d28be438c009860308ce0f14a4b8b8081e3004c13080f1182a00ac061880a822713fc98040ada41602b2072c95109122512050ce3f0141030e072843708623f0406184b701c9030e09e8437037e3da40098149018659a40098149259a04f414384370226056c3aa849e82b710dcc1d4149827a0a1c2188437090a004c7c881d50a3660dc0a4997d122223143548ab5229105267c8983b022504f609e87cd01c904f60a481bf06da04f40099671306e2bf40728437002607840ad972f04e616840c480c683c303942798431086e121423380d11e9647d4cbe8b648293004c0018148837f10dc472413d84062c0c0098003027a052611f8c15136a0aba09ec01323ee098c218848508ce04f40df81490d16197c5bc41bf802659c421893bd18c104f61b6821101ca10dc09e97a5037e056c13985a108ee16f405441bf81ca13cc242846720cd04f6218843701a204f48fa4149802647dc108814902b7004c130414981ca09cc0a4413d802647dc10880e508fa1214001813d04ae09845ef8149aa4620641d7413d8a0a2bdc57a852115f104960098e2a81cb548c0a49123086e11f4242801308ce04f411289c30a7a521ca26815b090a0524891847d027a089429e820103e210dc2e19487289a0fdc1fc89c3024a10c40018ccf197618241b280e5037e23ac0f088330442471c6144201890a2b742428149224611f409e82250a7a10dca43944d1386004c233815b931638ac5a2413d840204f4242815b15b9078632293ce837f0f341b682a682b707c41db813d029210c421b847d090a004c00189f1199e32ec640877b0c66521c0df8cd119861b040ad8833079a38acbfe415b85e603ac64986f30cbe332209ec485086e0524891815b0402081c09284310026119c0689487037e2fb4a2681e103f6530caab813d21220432103c437290e06fc0a4912302b608043be8125086e11f4242801308ce2fb4a2681e103f6530ccbd836f11061c4c0018adf157e2b645588ac930621d4a0dfc1bf02b610c421b847d00060fe438a8207054a257a103ca111c4e646425886e929ae402454586011ecd08060df8149224610c421b8485002614f456686c713b20fe4a438a11323253442598c8f040d06fe0ad8149224610dc2428013042203940df853d159a0fe4a4396712d0e38aca5599191f86123442a41bf82b60394131814908fa07e43be81bf04022b5c5b78aa08403121406180132cd25a1cb388211029210dc23e846707f20fdc100826f04da078483d857f30ce13ba0f0d123168a521c4c5944c837f056c1318211029204942188437090a004c23380d1037e59c4b438e2b040209ac09e8517290e234209ed123096612c4acd912b1fd23a540aa813d11763c420dfc1492246056c07284f50efa07e4131843708fa119c00183d1107620cc41c889925f6230c0df8c2b184a60c432e94870d8e172c61693272a5219cc61341bf88fa004c233800328aa32f463e98310cba0ac42e58221044606fa072c263029211f424280e503c1081e7f18fe881cb121416a8ca30026030c07281e52ce21214b348263029210c45f88b4904d6418c64993bd06e6277c6644201a2462fb48929449290e2c020f0c00315ba328c6148ccf19764cfc481415b886e24440a4c3d70026000c0a4815b136a0f120eec48515b9056e218823f086e11f411295230d925c2c0a485cb0b4209cc0c4822f0c1a176c1fc8e851e32121429e81dd02b60cfc23e848508ce000c63184f5198a3234c18902a83bb1214a26853d08fa119c00197bf15ba2b7c56d851f0f61) (q (ReplayFast.packedGroup 6 0x12079c63f01d311ecc0140e5a96603a445a874129660394305948c81d352b4ca580e5a966096206cc04d1fda3fbc31c8ffa8187446c8938639223101360269043324a4502026c04d0c726494827404d917e45342999040802b0814233804d081a05fc21a86150c5a4f7c061877f27ae1f4c10285a50af23d9c33d85db05b21dfc32b823f08c21c3c00a801f0d365b8c17490f932ee0a2c5fe844a8187013430a80c3040a169425b943e8187119c026840d07f210d40bf82050b4a030c63c837708ba266435784a31bdd030ec4e85a5040a0134233840d0c2a05fc21a8461018618b45c840c38b8e481ca02948c809b4a6c23384350b4a0134b8698112aa660641fc8ba9040a26f49b8404da536554c21a84670276554c10285a507f210d402680c321ae1024202949728f2470a061d553040a119c2ba86ad012e46b44038759185e59dc270866f2385025e00e89bd08210136233955308c2081422e8c791332592422f8c2f003a0b6c0e981cb1c32470a014c04d002a025c25c84b3086a00a462b817d29661894ca8813b265a2e42014c4b900921c8cb1f85510a9e60940eb812b03961d5c0149110809b005404b8013006612e421a8e6f0026000c726900905350056002804d002a025c2d28615133e50fa026c015000a1034310866d086e1faa015d0090951001621b802b000a1e341ec804d012a18949f58487126902561ec878d0c4a4fac2ef83b5090e3b6c0e7404d87b2178ca1994370c4a177c1da81c91f6e445a002c0970056193c4d685a50c22189421a8005006605f452a8dbb32a26294202829103a61c1456840058056025c002817d0065001602684350c22000c00a80970b4a654423098a503b20c9cad9989d04ba4d4c1ac8004809b0054a5986e8805710dc01580970066264462b402b886a025c009802b005a0134726977301d205840dc9196809b004c00a989501d201ac0b08c150009011e5bf8b7b0a3e2de200ac015000612dca598151296618945514015896e0af400a81b3012e011c25b86b3086e14ac04a85510a9e030c0e38755009900562d28097008e10d421b80e5002a0362072c2d9132215e42b940d9851a1acc25b835d057a595200ac28d096e0af421b8435096e011c10285a507f21864a0e80c302762ba41138014818710d425880c3269e3caa061c2d904c1011e21a8013096e6254074802d02c2011a04bc0c301ca03640c88435012e004c47e84b7312a011e00985a501d2011c10b80832772047204bc0d9032212dc04b80c3086a10dc30c88fd10f612dc102955304b63d7a04bc20501b206440618097207e1ce42588435051a16941ae8ba92caa10dc11e947b2aa623f2072c0d9086e030c2d2819105b22b5454580e9086a204c4c8802e8187030ca5984b90dbe0642061c1cd0186036625e82ee818706442339803096e648a050c4670142619c072806509fe50b2050c0c30a06036405080f300060634757862105cd03ce4f491d108864f5cc9d40d98186140c05f821713d2554c07389ee81431c3c061850309e6063c050869f0dba1ab435a84bb0dae05f41c980f30006063432488032686189427685ed0c06187427286ef135e07b475a8add14ba58046fc80d9014e48ec79d40f3afba554c08d843d1fd1028627f850309e6028432795532a4603ccb9e81e70c9e063cbd794472dae20dc66187d5026a58040b140f38c9e5cf407997af067e05f2079c64f2a46554a050c50309e61004aa98ccf1ca2227441e94470141030e072822b1322085c06140e58dd24c9ca4f86ad01ca1e1c012934281cb1a7c3018991042e27a4aa98e4d23a2548c0738d3717ce5f74bd78a7513de1ddc4d7833f0fca1bd47f4872b1992324c25a95388187648cc01899101d200ba056cd2904be01948e14077817e45348a085b1006622fc8208c150ba222ac45887950f5e02b477a826100a637ec01a8ba308da01da056d119229a45042d880ad1fda465c02d94c5229a22fc8a085b1182a174445987fb20823dcc67782fb229e00ac8bb40bf80061e1c33b9915040a18f431d8f5f24e102b608a80412b764102054c4b70009003e0978131001d027e5298a310686289204cc26b073a0604a1e8363035d00e60b781c4805b004c019401781d2004e04c80130db21b5401c80c3097d004e009826101321d9c3af9523090a02b400b8c150d921b1c482934f0311005e00b80c30b520264054802d2a46121423386c9269e305437484f301ca359c72f4039815200b4a9180170026048c01c801304c2027c01c952301321b2407992cf269e030c490403981321d7c3ab9523090a004c36486c70db200e4333934f22460abc5ce403981321b249678017005a51cc00996710d2602a4a918f67320e00e4056c017005a51cc092409f81321b5400995230132027c1308b06813f004c25a802d050e030c0688fe922323dbc7789127224a06640564099802e030c220810d002e00b400980992cd265ec05f40998132027c09e80132d0e02a401682872a46005c0618203010a16a43a68fb713120abccb9413d802e030c2f085a8813f0264009859f04c202642cf80170152548c01682030e9a004cb4380c3182a3edc7f8409980265a1c054802d2a46005c0a4813d0a3202645d7809f028a4d3cca18013090a54e4256949703132e748914145815204340099687005a) (ReplayFast.packedGroup 6 0x6074791883b08ce20c4221843f01aa04fa02dc05b015503561cf84150a1e3252055c01714be00ac6678ca50efa07e40098ccb13ee334c379851f027a6074a0b8f2326c220ec30184672aa613cc41894f9088610fc1fb84150846109456f850909ea12344978cc480b7005c52f802b199e3294009807f16965fe4632838526923c8a015c5032cb6004c665879115be32940158cd3025e049465e402b8a0627dc35987248027037c0158cd301ce2b1c009402b927a016c4fb80ab19a61bfc13885030d6600aa055c36d0027004c06f80e7194a1ddcc0e883b0f8e0edc5a581e900b6588c65e80bb09fa33144fa89f913ee2b7c09a80ab01aa2644b3181c512f64c2405180a5038e05bc0b68195174601b43c992e5192a2104455865f139a156421884271ece47ea073c3d900b5037eb2d805b80260344017805b19a6004c667813113ea27e419993d9169618dc64a405b802604c4019805b194a24f41d283a70026034424580df15bd016e02d80e719a604f61c38c6481cf016c1b6893c80b7004c667813117b6016c0738cd3084238d424c96a881cf016c0098ccf03ee1df41e7883b113204c4a2083331695016e0098ccf03ee1df41e7883b113204c45ed80d10916039c669944100b62d2a073c07f199e004c0fb877d079e20ec3e38cbd28e20b5c5eb401394be004ca918ca501ce334c953813c81cf297c56f802d00fa004c4fb80e7015504f6cbe8ca5005a333c4fb834b18ca2d2c56f86ff00fa004c5cc84811989037e5f98ccf1696079c5eb80df026211243da8cd30f821bfc97a8c65071e046c0cf889b02de5cfa098c0d10a61037e05981bd038202e4615864b01be119cc5440df83ce11246698dd918ca0e3c08d80df033e2e8c3f088dd1046320c19a861e825f2d2c0f3852302e21ddc055838d288e00b441d8a5f0f8e02ec9879309028e07aa092c0ab005a297c0f887770e1e0f1c56383cf10761f1c5a5883111325104667812501ba01b406a80a50fc627d4222962319964f9438f852332d2045c1204125817602e465e8c2b08f2588c23082dd1995035605587770e1e0f1c563802d14be500c09280bb197902ae0f887770e1e0f1c56383cf10761f8c41b87d5169602ac94d8ccf034a3192055d29b03e21ddc38783c7158e0f3c41a88cb107622645a58ccf1ca213d4662812f0156332c5d780d508ce085cb939552825f07c43bb870f078e2b1c1e7883b11322d2c72884f5198a119c1db80a714be01f406a9727197a2ebc1a78cca81ab119c0f887770e1e0f1c56383cf107620c444c8b4b024a03540538a5f00fa5c9c23f8ccf1ca213cc27a8cc5175e64647bb8cca824b07c43bb870f078e2b1c1e7883b0fc62d2c6459623199e14940d193d91929035622281f10eee1c3c1e38ac7079e20ec4188b4b01aa333c238962310ce332c42693e51be21c7a06ac46703e21ddc38783c7158e0f3c41a88cb107622645a58e5109e613d466286c70156332c21094d109321472055c8991ca220c43f181f1076e05c4c2380ab029603540e24123a39e10cc144411d800a60a4192401780fa005a086c56f269d03a6259917a80fb004c0198e9b02be020c0b093b900fa59dc32186471ebd01f674d815f00260a6c212840f010601f40b08b23232d0366515846f1695030e32f86d104fe529200ac0050029028609a838302cd02560028f8a8037000c04385e3040a0014aa48f8b217a006a031c0050ce9016e02d818309e6018ca249645093207243af818b284631a4a844063a9f6060c031807f0d6a02540fe89c7035a12f422180050c5d018e031805b0142000c01989e90695028627980630142016cb8d94fb040a00bc71b822a8143018c279805b2e3653ec0c194d70dd21284a5393e90b3a10d42648129014205aca9e9081234616147b3808700d1028627986e9000a06a40508161053a3914a4c89e926e90256031805b012a12c425a93310886360c050c005005d0256031853d00fe513434f97bf00b65c6ca7d95392c822eb437789af0c06110c25e9357040a00bc71b847480c74facb1f83ff0eaa12bcb20405b8842424422c843b09661f9a026c4f313ce32ec9e6802983062ebca5581c928450066a57802e800b0014a59801908ce4712002c625003200a4002804d0c7e0282026c01908ce00a4c0140058032119c0028621086a654425c80a90052000c130809519f63c2a014c6110032119c2f186610dbe341c041804d1b8600a2026c75f0bc619843088003040a01946e18cf516b6018cca68baa8033006423d8032803300cc0748083000603a406c94b304b2016c3128437000a188424182bd298a08fc32780410186006402683c91ff1036607480050006193c041823f0bc602a42bb804101b2030a074c1cd01d103ce396861c81d300cc074866904c103a6019866919f619ac331806501d203945ba40e98c4a16e427980330cd60194001855b0a062d7c5d08ff714622e94224934715e5039672082e905de041419140478aea08c49234005800a178c0794005821a03a40728b3501ca020c07486210006047425584b930ce170c21b800526a602545488f0b10ee011c446410d81d203940868083096e0476c338064821b039436f80f3894a03a631f80f30106178c07440a9810608fc03580a881e724d431f80f30c42039468385f11b8603043e280650972))))) (q (q (q (ReplayFast.packedGroup 6 0x34429380570b42003456a85db064a1ab42bd81a504aa52bc09d8121086e40241449619256e031a192c169035e13720d8c3bd017206c2191c0111bba008c084431795c22e9403a8164826314bc8a74017802e247208ec0170239036600b80d8802b005c00a4029826200a218ac1310e21054600b8150861b005c6394305802e609200cc017003102b600b80ac813f005c04f42fb8262191217cc01706490bde098856a85db005c1ac42e7802e1c22172c0170e790b7600b81310dd904ee00b813a85b704c439242d78262188a16ac1310a850ac600b86bc842b005c10a42ad802e17e2153c0170aed0a7600b86b681af005c06b402f802e00ba14dc13109510a3e09882f8851b04c41d040ef802e03ba07bc01701ed0a26098883e850b04c439a4283802e0dda13fc01708e509f609885b684eb04c42534273802e0a3a11bc131046d09c600b88f880b3005c02c41978262065a137c131082d09b609886b084cb005c9ef409b8262026a12fc01711c1096e00b90aa84a704c45824241802e342211ec13104f9036e00b80da847304c4a1f423382621c82116c13127ad049e0988126845704c49094227802e315a111c0172605087e09892fc843304c47c64217826246b2108c0172385081e00b8f0a840b04c46ca42038262173a100c017144107f60988c3c83f7005ca5141878262061a0f9c13119e907b600b83e883d704c486b41e9802e642a0f3c1311ecd07860988f5e83bb04c421641db82623b9a0eac13110e9073e0988e82837f04c472f41b982625bc20d7c1311c6106b600b8a348357005cb4241a5802e4a820ccc0172aa506560988d70831b04c45094189802e122a0bfc017149d05ae00b8a4682d304c42c24167802e294a0b2c01714c1058e00b8a3082c3005c512415f802e28ea0a5c01714b5052600b8a3e828f005c52e4145802e296209ec017145504d600b8a408263005c102412fa23241041268ef481f31b7c7744039877200e2073d03b1e823f4482088e320a501f603e8b8a81bf1b7c12c40d581f2461a068c07d3139022603e94c4810f0cac4c4400380061e042b383d4800700141568003040a001470d92bc805b1b7c15f402b8066120c06a802b00b600cc01693f509e6021c5c78a5319460224566807f00ea329c3ba87ed01cd021e3c7934701aa034402d80df022229e406f80d500b600b49fa84f30066021c5a48a2b10121dd43f6847b1685021e02d80d501be0444068802d010e28941a08a46810f016c06a80df022200b404380a708922b7403a8eba822300b45188af3174211245af40df80b600cc06f8ba50d921d1cc9d40df8066037c57080050e8e135206fc0d100660d0406f8c670d921d1c78940df81a20d0462380d106820354019802d00b64fd40438bbf18ce2c641ac81110e8e49841be8ebf16b22d7206ac0d100b6193c14380d528ae63c4c778397248a037c0978c6706822b82097c02d025e0d04512891512322b7431b8a70825f00b45238b1918c626744d0944481bf311c1a08ac881ab034402d86c9005600140168b8f14a6328c0448acd0caa1f5ca70807508723e546538c1b09e61dd405c87a281a30344015805b006600b406a8b8f14a6328c0928acd00ea01fc65387751406327c23d8c9d0fda4c2427992592526432444b92c901be152206ad05f01a3022402d864f005a021c06880d531de63c4ca68ef106b20ea41cb88091fd2046c512891512322b8431b8ac881ab00b40978a3b01aa2bf2097c0051221035602d802d01aa4d44c8540d580b600b40438ef081a3016c0438ba114ba4e1456e4089805a00ac0ed8a5300b62e3c0198acd00ea022498480e6811300ac5668b37194600b4529805b171e1f0c3e092590faa4bd444b9441194e1b2462980d102ca6564279853d01123282068c00506da184c8c0402b805600cc01697970056016c00d812f17422b74026c343270900ae01583c7006601fc3a386c91f2a3c4c279918117b500ae1e3805b175600b43be813100b600cc926851f00562b6c5cf8a5b00ea11ec47f8cb880571224279802d0efa04c4926851f026a14fc02d80330c9e11ec01580d5009a03445ce40d5805a0814019848909e61b243be8131249a147c3c381350a7e016c002864f08f600aca7d804d017603444bd971b1c6e1b8c06a8f5f154218f4119833725a658ec2054135805a1df409882f70a7e0f1c02d903314562024538834312f6493447f80b30852392a098c13114c10346068820511fe49344c5819d00522022098c13100661e1c002800326ca4a14757413188ce016c5d2847b197e02ec4bd8ae081874c2c06188de825f120c019412583de2b32073c47b1939037e0b48c8e81ab4b6c244883b09e60134432945b082a4fa4220909109625042055c01300b7006c49a402b89e6004c00189f70a7200a452d401398ca02ac5a5805b01be004c1c9998119a5004e06a8013005602acbfc913881bf0354009802b01565fe45a58c9506f244e206acadf01aa004c01580ab2ff22d2c06f930318ca51bc8ab40df81aa297c00980ab00565fe406f846701ce2f5c7bf40e781562d2c02d802b199e0e941cb8cd3192a1f7c63240df81aa297c00980ab00565fe454040d5aa46016a055d6e100b702ac03f802b199e32943be801714be004c6658b4b02e25fe46b68bf30156016c3168c65070a) (q (ReplayFast.packedGroup 6 0x1562d1800506ba5c346878513003d010e02e804305c61a54bba9535003d010e02e92cf020a010c111801f04c20b641f2404380f6007402e823b0ad221ac11a92cf052e048400282230b7250ec135934f224604040218055173a062434b407b80ee02b4143807a815b088c05685b880f7088c02e807b04ae030203dc10504460174002807b04ae056c87140c1857a4d3a056c22304ad01ee12e935300f6032c53f407b84ba14b202ec01f0a261b24a9a82d901ae2642021c04317710156233907703310116210822a807b11bccba983880473d0482790411a9a410a00fc01f000a01140118fb5007a119c03b843a807b00f4022801f000a008c03b8357175260440cb84bf09ce00f4002802f0066115c00f804500ee008c99985f5175260440cb8fb506ae132402a81a729f60a842038c6a80ab001400f804500460d5c15e83b5003e01140028023266617d41ab82bd175260440cb85df2272390457d403d808a007c0028023005e01dc1ab8ba93022065c2ce82dd03b203648678c6a804700f402a805d0112007c0028045004601dc03d846705a901ee00f8005008a008c2d1970d06ba241403b8055008200f4c0895a709960af4af18ba903aa180c019819b052208fc1b6880b07561194ca9828b00f645da02ac01f008a001401185a32e1a0d744828aa2804701541748055015a00f4002802f004600cc22b801f008a604437496a304c233ec72081a701810156056803d000a00bc011803308ae007c022843330221ba4b5187b900ee0154257851519f651441308cfb00c203045b181a722760a547fa921a80ab007c0228023006610cc0029811007a1ba4b518077098e24a426d8d290776015449080d50bee506c07340ad803e011400286e9007a604427f95a680471ba400280ad0046089a056c6e900ee00f447480ac818304445d2403d803e01140608005031200f45d49811062a001417c83250b4659da060c03d003e01140029811005e01dc019811d05760bdc132862f0b0e168c37490f922ee43d4cbb93a507e6212c42196770ff61e6417c89c50492074c0e587e7204a372c1538260807b01dc00280c1005e007c022803d05760bdc31785870b4643e48bb90f532ee4e941f9884b2cee1fec22e89c508421b3201ec005005e0474222801f0866030c8c38f7f22ca45648a580910b1a00f41f988410f2a21346fd95c308363bfc87985e7034a0a02061c01f008a10cc00280c1005e047446f80c30a0a65dc064808319f648ea064c23f04e6032206cc00505ba074c0ee40c9808245dc14583ef324a21048228d2d206d030600f8afd003e00141328bf3008a180c5fa815f17e200bc0fb8525023a4ed431a8bb480ef00540e64045808a1dfc03b82590c4e185413a80f3047101de022801f000a09b416b829b005e192c16d823d06da18c427985cb00fe180c009807725d636fc0f281c7278a0304b6482b701b211bc290814a8183051c6148cc919260d245f8407780ee29d4bd4407797c2306c0b394531945012e8e68166808b01fc00f8005005e189c11680451c120b6c2aa95b90106517c68397490e021bfc87b91172272091c51140458d561cb4137828280871f140604023854e0ba200fc005003e18ac041862d004608440219749323e1362021c005003e020c3158023042200cc21b8287175665ca011c0050ed633ea00fc04500460014017801f01be1b7c1308043054e137c25b823f050e00cc03b99730096089a022c023000a00bc00f80df0dbe098402182a7096e08fc1439973008a4b1c025d54f06d101162198023003e1b7c13082a7096e186411f82870dbe43640f084ad0b564eac81a40438dba18ac34881eb035e08c41119002803f0014017823f00460a1c00f825904c21ee4b3b80a9054e010c17481eb044e171c01982f90866074c28d81131265007e002802f003e001430c81e70cf600bc11f8023050e011400884b925c231fc02582ef1c82041414f812b042e27ac08181a927ba06340f1404baade1a949bf9040808b010c33d8005050e0ba41138033086e65cc9708c7f0a6a49fc49990c52ade1a6c82440438cf60014011828701520a9c02082e9044e00cc2198c7f24fe24ccab7869b0895008e00280c901ee176c16c90090046062421b81eb008a010c08384bf042e126c33782708087010c02540458bb600140f5867b0c3210dc219818905b208fc2ce8287053a007c63f804505d249fc499956f2936112a011c03302120014064859d021603dc00a85db03d60af411f8287002665cc011846f24fa155cc0f804511e504260028033061a005406480f7047e0a1cbda997302ba14d207bc59d000a517c04180d700660abc10840d7800a066a064c00501921bec0028c15042103261308259019208c4374861903c103260a8823f050e0af410940c1823a048a011c023057a035c1004023804616740028de528be1d8c01783bb03b20b72011c6c90b3a176c1178023018204ec208402385b24024364822f000a008c01790090192117421a84c8819310dc2644023800a00440848023005e032407b821e82774a4c30c949a823b192c067811c82430b7c170801d1c51031e062864d10d5015e00290bd1c0a0a92006cad504aa0034a5785e30b42034429381a500ae176c192857b0d861ab475380c7086a10c48ce846305124adc1328032818f) (ReplayFast.packedGroup 6 0xd47b992f101da4f8200dc361000216441f98d3b0882211c1438299143620ac45e933b06a6035a002c4b9095e001400d8361000216441f98d3b108e0a6446288bd165e3dea00dc0010b223bd48a59147006a1c6c34086a711aa1fec97880f4800b12bc25c8001010608fca0d914b228e1c6cafc803b1ee5000600d80051e0641440008083047e12e48a7941b00174144000801b097646440028f0306120ac489e4001800a3c0c015914f000203448ad40018056453c00d80e9230613340028f030056453c006918d20a21d9400d8f6300160002015d051000a3c0c00d8083047e553c005c2b11055001600d802b2306002c86884b90009002e015918300d6002c8949051006a40e48c6802d22b616c40799481232212dc8a7402d8056460c035800b04c23e0c81c801b00ce1f14b5398670d924eb415c8323018a2d7c4778241291a1404885402b80d6002c130912920a21d9401a918d003613cc8138fc5154643448ad80670f8a5a9cc9186c9064500167c1800b00d640e4002918c803b4ab4aed400ba25200748a785cb00d6006c828824d0ee2506c0058131227a0bac181915b050e444c8c880f923661a442cf9867064203dc0d78d0e803b000c00d84b92306168402485cb00d6387400984bd096646448bd91890d023e0c00e8467086219648b388c70122141c0158189088a1064016885d1992052c43981f701a6124424b84cf01fa0712016c04531ee145c0c58187019a0744034402b803612cc8bd91890972460c00e843122ce141c23c811d2a4e456c44381c7099a145c660401d8066254c2a08991028d006e8948ffd00363c0c0a9861b20a1006e7fe80830056463400d80d122b616c4894801d20a100ae11f800d22524144c92914e803b00fcadd401b8106414411f914f1ffa6494894400ba31a453c01b800b2322165c1f9884b0ff644a4a3090508017014c36f9129230605743ae92fe800b16cc0189481229d000e02d801b000a16e4015800300ca13dc01984b90dbe1e1c9b2813d00c5000e9b2800b003600ac002800300b616e436c86df2e9249cc04393ed0642007402f864d048619940ea400380b616e436c974900061e1c32081f32d6d0016005802b2e92016c3c382872cbe0e5c0e481cb00ae0014320802d057e02a408080c71b0213dc4994005acbe072cba4839700b6001493993ed2ed2040202bc00b0f0e042cba4839728ae006c001936500b60abc103924480571e1c0848103012a18ec0f0400b8f0e002c084800b017e119c02d936500ae00ac5c78ba11c3e1224279992280af002c05f846700b60734694400b80b6077c2ee87a100ae4d943328033040e002c0be833d00b64d943328033040e18ec3208005207a0abc10a8a0b1e4e070a02bc0e70402077421881df03ca175c0738d270f42015c9b2805b000a0abc5ce8f1881cf1e843c380e703d60192073c78701ce07ae27b806281cf016c2eb86d904fa07cc2ee8d0703b607ac6a48bc7010e039c9d741eb8db21e1c00281ea83cb1e1c0028d5f2942079410986d903d5084e0f282018f42015c03241eb8bf6110202bc7a10f0e016c02b85b883cb1e843c3805b095616e40f28057857e015c3a441e580b61e8425981e3829a0abc53f41df8f0e042a05bc0b701b907763c3806283ab04f401941cd8056493a0e1c05b1c2105fe55e817f00ea2dfa0d3d11902223bc20d2c71b14a104460068150820304442de878f0d92355cca685dd08b61a642a681008337020c77f41978c8618020c6c5db0d8a1baa0b6c03100da558a049c63501720ef40fb96d1007a514c19d956901aa224444e806d00e24bec98c88ed0bd6023c0078093013a244a007c32f036e37540078804813b02e40b7816d056501e62f5808f006201e43d487a70f5649b444f809d05a209a20adc2872ac5038e29293111126232c97a889110522274237877507721ca4a97816f03461bd441780a30e4e1a0c3ce81b101c606da09ec63f05d205f2071c0b701c504ee35983950f7259dc14d40cb89e604f40ad84f30006089c095807f003e0db4359877f02d62c6463180cb0275056e5df84f302560e9409ec07f003e04ac1b686b30efe077c58c8c630a4204ee39d86ff18c1032e05380ca825704ac28186b3003e1d0a095c6b3004a1d0a092c33f2499048e2b1802e824313fc014411d966a070a07bc75501ed002e002800a822707d40924111800a62f2085c0052509042600286708207001485e40a9800a268a02ec0a9001a0172080c5bd046d03de3b083f481e7093c16940e7800a211206fc59f051903660a8826081af3db46b08f7e81ab11bc29487b4819705c4290960c8183010c0608479003d03060198055004a0304281857d000a004c01284f3044e012c156877b09fe0c3419f80cb08de2d248098cc2819704f432d81468193119cc3e40c3a46a605a060c46730fa007a021c043000a0664056c5030049026e1899709056a1cfa03dc0250a06007a021c033000a06ac012c01f00ba009400295350d8a438c11f859d0d86391ca6b807b07b2010c17782332a6201dcb2a85be80f70094a9a86c30d8a07aa02ec6e9004b009402ac3d9003d0096012872d0e66168c30a809b04a500960028025003e1f244c8402580aa4c9cc91801f0f1254c40128d5b03d657dc2ef86e480ab010c2d180550c320c9c0e49527003d))) (q (ReplayFast.packedGroup 6 0x1e4616807102ba024a038c07102ca01e461680b9002618d40468ae108de07dc29f813501661b1c0dd8133029e321418596d080e301e46168c6700e2023457081650026055408d9453169a647c5fa40b380e21e2c57080130ef20594237853f026a4e4c7f486c709e61b9c97584b52e5101e66338071011a0c5c5708165002611bc29f88dd25d65b8452181c9169a01e408d8ccd175e04d2046c07115c2004c3bc816508de07dc04684f32da200f444a81c101721f549c88c2d18ce290c1f388dd1749023657080130ef20594237808d007a07049c88165017230b405980710f16029c3648a42814f1b9c37586ad0d6a1c2c5ea408d80e21e2c5708de30d8e023452193a10dd608940a18f892e923dd406f408d95c2378c038853f003e0234050c0831de1023e9d6801c811b1b1c3c5823f27421bac0d386a307d6469a038cae100261de40b2846f194e023403880a709e6378c3a080a1011e30b450c8244814f02345fa853f2cea040a050c08d17ea329c0388ae10a7e029c663944d0142319a053c08d0e82004c3bc816508de329c038853f003e5bf450c88ff034e32fc1f5939b025901c6009816503ee11bc5708ca7011a2fd408592db10761f1c18b84891bc620cc97d8147190a053461687e3106e208c0a7815509e601b4038807500d614fc4ff89fd1fd20bec05380db28e206f405a8cbf023e319c0698221063a0c643a786bf059602f496187970b1222b2069d00501a5047e5a685df033d034e09398171ba20eb47c740a795c20594009846f194e042c24481551fd207dc0468bf525b620ec3e383171bc620cc97d8147190a053461686c7029e13cc1db853f003e029c0698b4d036e048409481cf199a05ec64b997704ee08140dc8b230966047a0a6d44329ba0a4c105414782ca004cb5f96fd0442610c616410b994e02bc570408d994e2b8404680af867e319a047c16500265afcb7e822102b230b2046c53f003e04f411f808d034e0fac7f8408d98ce0594009846f194e1224570814f02aa01b4038806b25b620ec3e38833027a023c64b83b703ee14fc4ff89fd175a00e404683c301b630b40de8f4306363212046c1f701a606dc046817302b500e63f1816f0e6e00e2047c287194e0edc57080130ef2059423781f70a7e27fc4fe8c67067e4b6c244883b106620e43e392fb1186042c61686350172223c4e894dd07865574018814f0b1217ac04781b7013a02ba09ec083062e3bc2058c421005901e600981650a4201e49e4838f18cd01e60b2801308de1de4c8688911052063c29f89ff13fa2fd40278c2d003a192c06793ad27fa098c64b8acb27ed013e2378779321a225c4619259112220a497d889d02e214840fb83bd0c6a02e40d880b126320f0c04092e72aba560402785b3011e02942c4800f00f104ee8c2801c825b1b1c29f801f02ca004c23781f709de5424513812d03a207240a08ccd091a04ec46f8b4d263e05c4448889d036221fc6168c710a1504ee0ca8425088104d66638cd121fa004a098c58900e202ba091c5cb2dd5012e09d80c08057053401540038006012a08ec0030245005e00180168027000c009410f80060c1200cc0030031042e00182e48213000c5d1410380060ab2080c00317e503be00180ee81fb000c13f40f980062a2a07ac00304c903ce001822681db000ca2f40e980060842073c0030ec5035e001942881a3000c4b740cd80062f7a063c003035502fe0018198815b000c97640a98006179204dc003154d02560018b3e810f000c09a4069800630d2033c003161d0196001898e80c7000c4c6405b80062b4a02bc003196900be0a8805b0dd200bc02b80770001015e8c786031f0200148c381a51ff500be03b80010006016c67d82611746018c01986e9005e180c00280571ede3dfc1df8f2e80af000c02d858f19f61ba41308ba300c600cc7068603000a0ba410e87f5116e00bc03291250956015a032c2990e36043c928402f80b633ec7c2918b00ee10c4017800080c7005402fc6530001016e374805b0956412202dd04f209a3d04829858b0972414c1748fd11cca4dec6e34057a3163bfc7fc88a322f10146222801c808b3c1438d8efe807f1a042f48e2d11b500ee41582a900762bf41c9803717e900ee13d807f10560aa45fa403780fe00dc3c183d9015a2f6201bc2e9006e12e416d4037803e00dc263961900760e6c3c28e0f05dd00ee03f801f0b5a00ea01bc03f006e01149808190808b13fc264403f895e0b6a01dc743003e0bd43c1809a806f01ec2e0403588420072017c7a522d100b600181888057000c186401d800600ba003c5612561001625c802b000e00740028303277500ae0018007003a0014181869f05de0414778802b047e1d8ca2c81e8805712e4cb94007800200ac0038f05005a0934895402d8972134c8a84007897a000c36f8cfb04c22e8c000802d0066001c370402d80021b7c67d802d09a63bd2016c0010dbe33ec269800119de1fcc3cc87f10b2a00b48a187a5229500b636f914d22321ff468191413206114c2e190c3236601449008311220d00ae00e8e0d0002165475d8f850dbe094410d87f9109212dc1f88f72803b000414c802b04a200b491e801d096e3dbc7b682eb203100b600082991ede0c0c002402b80021b7c25c923d00360c0c79c401b8002006c8a5871b1dea) (q (ReplayFast.packedGroup 6 0x21ec0538431086e12f425980011dfe3aec7828ef7008a3bec2c8803e814f020c77a40a5837a05cc0bb80d502da00f2051c2d70bfa076c6a4409d85ea003a046c191001d0216174800e81030c4c007404f8fbe003e007804f07b2314a027c081009e3172040c00f0086004c3bd816b015e0f1c31980810cba232441e80c330390206558899d13420204007804318ce004c3bd816b015e0f1c03689b3303a48d45df406d817618cc3bd81f5076e20ec41988390f8e219446185ef08a260fc03685b10c0e181445085d10de222ac07587950d76100a040ce99009e004c087816b047e1dec62e82ed11fd013e007802788f22642010c6851021003e0b5800f00420324009807918c6007ca7080a7163230244d0899d009d003e0098c63001e314c0598021004e02140408b08810b004c0078c5312e220e4461883b0f8e02bc631877929ba092c1e1888f2aba27440988abc810300840078c53002602bc631924d011a1222013c021001e318c009808516122c9453587e9004e057427a8081163a523c29d4085813a0db4042409d801e314c63181f7002602bca038d6527a620ec3e3809d0496223c0ae8abc813b0084631808d98222a6428f84f5181a0484605408581960322007c085001e00e2042d8ef0191003e05b8c6303ee004c3bc80af00f2007c0008605018e0ef431a80b901b602142929441011a534c0408891113a4b9c05280a325f6250449f809d11da003c53d40858026031c31a80b718c61de40578aef010a207446388ed0b76197206dd91f0191031e01080c9018e647c58440c7816e318c292802116d22a6403a819a816f00840648c6300261de4057991f2e920db41cb80b712ea25dc54c8b09180a14940b780e3022e249205bc0c9323e318c0098779015e021404cc635103a231c47681230cb9021600980af18c62264a208b18804f008400980af18c6249c4918093161100860648027010a647c0108c630a4a2c62010c085013203241d28027323e00842494099803e032404282a304c6647ca1d8c63002602bcc77842e810b318c042809900fe2d9c0134099810a007c2e04085803e03240428099004e5dacb8d80c9003e0a146bf83f7006b00d422040b3b0ea01c204cc01318a6009c631801f013261d42908071014f17046304099819202dc04c976b004d026658c8c5302422eac00980af18c60bb455889d318bd009e00f80c918c6004c0138c53280e0db4988889d107a02640598beb18a6004c8f8849d06dd009e0598027002602bc3c586c9329a4bac49680330396029c47480c7011e03f4325835e81670324c77801318c6314c0599406813304ec013c0c9004e026462198ef004e318c0099311113a20f404c8c4300fe2c4c064801f18a6501c9ea836d17d630da04cc0271556318c0099311004e227441e80db16265b8462980c9013225f461b40db98c6004c9888027132e264c44992f503ee0324c3a8c5328765d2461b836d26d6045c071402798c6004c057802718a6501c926836d067204ac1b680c9003e0a8c135836e804f032401380db31de318c0099311112e49640fb80f318da05fc2f740f380260324a1d8c5118c64c44448887f08261054287842118e9036e0648027323e50ec63180132622224443f889703ee036c58a80f31636104c20a84210a1e2c7a079d25904be17ba06dc027019250ec63180132622225c92c889110fe0aac05780db16e203cc62480bb140e2ab2079c413082a10849f28c4c81b74c4444988cb25ea224441481f70ef21bd40d18729105e54bc1c092b5264a593c1678e3b1019009e064943b18c6004c057878b31de647c97581cb004e138406d86c118de2c740da8c4a81b70324a1d8c6300264c4444a882301b663bcc8f974906da4bac0e5878b004e1384558831f041a03cc6378b1d1896269416680e281e7318c0099311112a208c06d80c9287663bcc8f974906da2ac4099831d063e21e427a813914862c6407f83e1041a318c0098c4701c74c4444992f503ee038c08c936a81b7004c0578221295e00b401940d3891a130a065c01f055102dea708b1880df01bc05b40c980f22efa060c6b3257102f663893e4816b12645d781d10a2d02ce1b6812a815f05ac079982308ce588c63080af28f6314a057c0430072030423380c91632185c20a843e80871acc20680430a06041a021c90d08f210340578043016502be4868479081a1e0cb2d80af0c5a63547ee40af921a11e4021965b015d02ce3c186cf2c32131c6af85ae811b18d4292958080f3023403c80c0811b000403c80390c12004a03cc07b00f213cca43407980f601e403f82870d6602ba03cc079019602347be40af8f06174a046c07900fe096a03cc2870d6600da01ccae10043008403c80af194d00860388cd107b205940098ca712e220cc1db80b303de01c466880211de205540a78039011a02d45a683b5089e32fca448c2d017206dc0b89623199902d6038965b19a102360388cd10186445a01cc1650026329c4b8883b00e2334464b8bad00720232010cc67018201c46688021175a02d408d808c816b01ac0d383eb010608fc7f482b120c900861118c6700e233440108fe928de02240ff81811a4500860388cd1022a046c5a681ff004102ce0388cd10a06448a046d65b169901e603883d919a101c60468ae102ca004c23789ff13fa) (ReplayFast.packedGroup 6 0xe400c8b6b005a02ac00b8c19029200f40158b0a807b61d4586402d829200a400b8c19005a00f4610800f002e306401e898112fe60e4448882903ee063c37a801916d62a7c05282c92a5a0d4460982c704c61b2411782f131b202ec0e881c9040630742128194807b11bc837402d88de13cc01681f7002e3064090800f06f63e2401e94070a3e309a016cc2509ea2a8200bc01700f230b4c778bb4802f5b845868c1907b200b46148017009d00b6043806300ca01a403c8101323e019c0168636807b304c60b8c1f061e2832016c01916d611bc0554029803202ac5b54019847e0062013c00f05fe0014040401980322a845b580750291006600d801916d6009c01483a5072e0e8c00780a10682026c0b08aa914d22a74015c46f009d00a6ba48018804f00641ec800f16d6020c55283411de1006e03c8bb4803305240018b6b1542020c026401788de052200ac2a50e810036319885e800f005c00a8007001a095c0f14015802e001c0428015291a23042589292802b01e400a8017000e003477e4015800e005421b85a101da0a943518084802f001c36f8084802b00cc2d080ed002e001c36f808d0102006403c8015054a03d402183d930fa0ed200cc6df0b7a0d4c3b780a3019a341a00bc00d000e00cc43d802a800f168400b800701d9005e00c8079002e12cc25c800d144e006c00f80f517da00ccbe584311e31006e25c84bd00861e44b2d83891512003c1da90548033168425c84bd20120b6c007802500321e44a9a965b132206fc544843103260ebc17a40198972005c25e9009001e012400e8019020a0bba00bc0f9001a095a003c4b3009212e425e85bd20120b6c0039867012e19bc59192072dfa4e845ee93ad04ee1e2c1d68dc5001d001e25c84bd2012001c0248105002e007400cc0ef043d005eb2d8a88800f12f42d084b905b6535c2598077013a1a740f38007003a1e44b2d87891ace127a003c5bd08460c943a281d303960764c6c8db6800b001c03e8017000e33ec1308079003212dccb98583003e001200cc079002e001c0178cfb32e609845af8c7f0606006c00f86190c561e240fe4017802e001c67d826102120064019903d097600bc013801f00aa0432013ced700024e3ca3a904107da00e442080430f2a047400e92632085005e003807d000e01e48278cfb002e12dcaa7914c802f449c017918f16824532003c07b0972000401386df00f20074222802d0052005c002806120863b5c820905300a659340039694805312e400086df005100b625c86df00f234d412a8059011208fc1dd997303f639f499b827b055201fc5784027804e000436f84b9008600e4014d82f008a4e3c126807918fe1c6c8ed4027acb607ea00cc5cb0096017a004c013003200240a284f502c1002600c84f30a7e007c00181f900f205840b1809f02be01fc4de849d027a20ec44c8029029654a423380bf29f210fc01f84250011006600c84f300061d04a70808308de14fc0078029004e06749269407024a0cf40454027801e1d04a7080031de2009c19e833f0115009e3a08ef31de20e747c4934e803311bc00181f90a7e020c5ce807f289a003caad8387067a092ca038ef1033a01d4b8d94fb006a2a841fb828509c600cc0b482c30b8e03f200bc01f023a110a001c01902ce000c00b8b8f010634bc6478efe8033006427980270d8e54245d78673016a05042109345264d009e00c80170a79000e00b802700fe0064053801700f2000c5f0812b09e60e7c009812b06da1acc3bc8b3719121d6c37c811501a6143200cc0170006005c00c812b00fe29d4053802d166e14842a2817106da224c97a80f1034100b600c8017004f007c2e08ca08033029c5c78019004e00b40b3803d167632bc5678075102e003a01ec03d00ae029c0688017004e29d400c8fc30a8e025444992f500b60f2c007403d82ce00b405380d1002e009c53a80191f86151c44b9259112221fc5c792e7007a01bc1fd8073166e306c05e8c9c80e702ec5038acc80df009c05380191f86059c0378b8f159a020c03a8f1a80df2e3c0538017004e29d40b380d100323f0c2a3889110c6586c01692e700de23a464e94af183501be5c780a7002e009c53a816701a200647e185471122218cb0d803d005a4b9c43f8c9d166e306cbbd848d0e9652ba01ec071014d00b600b8002804f005c001818f0032029c0688b8f00f2059c00989d713b6044c5f08071191e3284c1c86f31122225c973882924b2306c0378033005a192c067803d004e023c9fe826319122eb41a8403d82ce004c697925c804f06f40bc8175007a01ccab14019971e009c0578b37002e000c05881830032007401980fd27de24a43ed40b1814e059c0fb80d1002e000c2a5889724b2037405c8c1a815f059c00b80030072005c0f680a701a2152c44b925901ba02e401980b1005a03440f6854b112220a40c78c1b0c9603f49ec80b51912273ca4686f5058900d600f8034814f005c651403f8c9653cc2038218802f005c5c780279a5e059a00bc0172cb62cda00bc013008600e43b981670226275c01f83db004e164c302819b0a4632841f6962309fa210400b8c9d193e18cc2f793b107fa1efc44f88630d764c7417984150cbe3222013c04300721dcc0b381130e62009c64e403f810600fcb3181ff01e23b3a01fc0830a06)))) (q (q (ReplayFast.packedGroup 5 0xaa00ac4f30dbe009a004c009002a4b3c8d98005097d005600e8009000a009400a8035004100760008f43001200b40d480010ae200140128257045e0c8407b803b25d6000412b8261001201fc002810500520614ae480250bc254c4804801d3236083a01dc0e11b620a92016c00104ae08a400082610012095c19080f7008e00140129929005a52d406280df015a1102016c3a907690026004802d006b00040018cfb292e00c62cf80a8805b08fc03c800f2a9e3fb41809118805301ec2b3874d0d22000413081e70d461b5436d9399054a17ec0c2801d06aa065a004c00900f2006c1748d3a803704bc000c029003612f40028025000201e40078f6300573fc417e86888037000400d805d11c9006e00d8001001e3fb4183912c805300a400280250002003c015803b027d00ae0148005004a000403c800f1ec600ec2ec40298102000608880008043374c25f401b80f23d8caa7400180020ac403c800f1ec6553c963400da7060bac1808fe680033d8c0018223001a5dd46ff9491089a0d541a38567056201ec02093f1000201e41ec80f51ec6000c035878b125a355c12a992309e60b9a000c3b50002063c00d90e70abe3dba00dc00f06023f942af8f2e801b0ac47b1800980f243c4007400380060f6403c8b5f0012000c01080e900f204245d0816300722bcc4a3894b2882013c00d8b8c801301e45af991f00070024b2d802124ea29fc01080030012058c5d2810903e24f4c41c88c30f12140c4c8855308ce251c4a5800d173500260108009174204240b1846f20650026074929521c200245d0402194fe003c010807f00060cfc0848043035a04ac01497b706da20ec3f18af30efe010c00f80c132b22e7a014c0431741008603c812b074a2d7a00dd43b072e04dc00b401988de60e444c8098802f006460d801700420e5c00d4021ae92306c00cc0190a7e007c01483c700f205245da8021161a61d403886b30ed24604a0385210b82309a010c079176a006429f94e1007200ac1ce80210a3e309ca9c81b3096600d2010c019154200a40a4846f024a003a00cc019005200c403c8c29176a48bc0104019961a00a40a48c292536140c3c481f5005a003c58893d3006200644c189870aa62a84c188c2300da5f02018c039005b010c614400d80da0032010cc1900f20084019814908da308cb118c27005a61f4586402d8dea539c40f8616804305242338c1906ea1bd43bb807903ea25f441d883310721f1c4328829118600b43198985282a4c7400693092c360bcc4c189870c0a024401880530b6200841339563069a03ec1a840218c0e1bd4104802129cd00b623c8c228057) (q (ReplayFast.packedGroup 4 0x1ec00582870022001c018802501060002008c085000a1ba2004c00f00f6002c00980110d6600e4303801b0046001c01886db0daa176c35181e1096a0fb401085fb001200ac4208fd3002900061b08001254615949be4011801e39041778023002201ec15889eb0752095c364822f03520c8401d40238036003c00e802f00f6001c018800b0b2600b49c6884710fa210442685db05d21b5436d86a303c2009c2fd802102ae005427d95c30a7e014200ec6df05d1006e06c823f0046004c01a800f00f6017c019800b006208fc00e93a526465a04420801b109a619cc8184451be20052021cc1500050006000938e80470004011401785f6005a020c8dd002d00fe1618016807b09e400b40358002413a018c001208100be000904a805b00047e8402b80024132014c0011dad009e000903c804b00048294021800240da00ec0011e81006e0009024802b0004822400d8582005a004d049000300740048001001a33ec1578007003600541778020802b16f4018400d80f20034aa78015001d00360068007097a00ba006c00f00120032010c0791a7500760008261001e08fc003801500f2553a00ac009220e0bac88c4009802a00d40048007005d0056004800700020982004c009001e005401a8e40802b00240008261002a009411f800f00f2) (ReplayFast.packedGroup 3 0x5b8401a811b005e009c016815d03ae000a004c007001e0024020801b000e01e4b7080350a4a00aa00dc079002a006c19a8026801313cc03c8008801701e4003878b274200cc0174009807600e400480210046024c005400180020eca01bc001006d01160008740807700040804039800203d201ac00115f900ce0008bec80630004600402980022f4a012c0011799008e0008960804300044ae401d80022a5a00dc001179d00560008a92802300040af400b80022a3a004c00117e10016002801c800f003c013800100f25a62001c08900510006003800901ce00042cf80d702d213c400140078012010a000c009001e))) (q (ReplayFast.packedGroup 2 0x4bd4006828f00390036003878b07aa0db40098079000e13cc3bc878b003e5a2ccac802901820092004c0790002003c01886b3006d000600380790026005423787732dc200d4a20889901321c3c00797490002002400392eb03961e2c0c68017007e0034072803d03c1005603c80150012003c001c079000e) (q (ReplayFast.packedGroup 1 0x402280050085000603c80090002000c00e86b30015000e00780030013004c0038079001211bc3bc96e1006a0004007801f09e60064c1c80411126) (ReplayFast.packedGroup 0 0x83d9000d000603c8011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37182 : (runProg 6 (evenMask 217) (s37182,get4 s37182 0) p37182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h106 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7100,(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R (R Z4588 u36 36) u100 100),Z7768,(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),Z5414,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,(R (R Z6371 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3735,(R Z7247 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1072,(R Z4929 u76 76),Z1072,Z1072⟩,⟨Z2066,(R (R Z5613 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u49 Z2920 49),Z6602,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4012 u36 36) u100 100),(R Z7483 u110 110),(R u65 Z434 65)⟩,⟨Z1302,Z5083,Z1302,Z1302⟩,⟨(R u124 Z2274 124),(R Z5982 u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3154 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4327,(R (R Z7558 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1510,(R (R Z5237 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6144,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3559,(R Z7167 u110 110),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4737 u76 76) u90 90),(R Z7823 u110 110),Z917⟩,⟨(R u102 Z1899 102),Z5463,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2793 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z244 u70 70),Z3767,(R Z7275 u82 82),(R Z244 u70 70)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u106 Z2116 106),(R (R Z5712 u36 36) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6652,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R Z483 u42 42),Z4126,(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z483 u42 42)⟩,⟨Z1381,(R Z5111 u90 90),Z1381,Z1381⟩,⟨Z2352,(R Z6031 u70 70),Z2352,Z2352⟩,⟨Z3197,(R Z6865 u110 110),Z3197,Z3197⟩⟩,⟨⟨Z694,(R (R (R Z4383 u36 36) u90 90) u100 100),(R Z7584 u110 110),Z694⟩,⟨Z1536,(R (R Z5273 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2570 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R Z7003 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u1 Z44 1)⟩,⟨Z972,Z4810,Z972,Z972⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z5517 u90 90),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u127 Z2841 127),(R Z6450 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3827,(R (R Z7309 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R Z4983 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z5774 u36 36) u100 100),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u63 Z3037 63),(R Z6721 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4199 u90 90),(R (R Z7522 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1408,Z5147,Z1408,Z1408⟩,⟨Z2465,(R Z6071 u70 70),Z2465,Z2465⟩,⟨(R Z3227 u110 110),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z735 15),Z4454,(R (R Z7669 u92 92) u110 110),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5335 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R (R Z7027 u70 70) u110 110),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R (R Z7223 u82 82) u110 110),(R u65 Z127 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z4867 u36 36) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2027,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2027,Z2027⟩,⟨Z2886,Z6535,Z2886,Z2886⟩⟩,⟨⟨Z386,Z3874,(R Z7379 u110 110),Z386⟩,⟨(R Z1283 u90 90),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2224,Z5857,Z2224,Z2224⟩,⟨(R u124 Z3114 124),(R Z6759 u82 82),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z587,(R (R Z4275 u36 36) u100 100),(R (R Z7540 u24 24) u88 88),Z587⟩,⟨Z1493,Z5202,Z1493,Z1493⟩,⟨(R u49 Z2514 49),Z6108,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R Z6926 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4534,(R Z7701 u110 110),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5363 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2688 124),(R Z6335 u110 110),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3454,(R Z7050 u82 82),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7121,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4676,Z7798,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1810,Z1810⟩,⟨Z2768,(R (R Z6376 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3746,(R (R Z7261 u82 82) u110 110),(R (R Z193 u76 76) u100 100)⟩,⟨Z1081,(R (R Z4938 u76 76) u90 90),Z1081,Z1081⟩,⟨Z2076,(R (R Z5653 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2935,Z6608,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z446 65),(R Z4054 u76 76),(R (R Z7494 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1306,(R Z5088 u90 90),Z1306,Z1306⟩,⟨Z2316,Z5996,Z2316,Z2316⟩,⟨(R u127 Z3165 127),Z6813,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4332 u36 36) u100 100),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u79 Z658 79)⟩,⟨Z1514,Z5246,Z1514,Z1514⟩,⟨(R u49 Z2542 49),Z6152,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z6967 u70 70) u110 110),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7180 u82 82),(R u65 Z31 65)⟩,⟨Z948,(R Z4754 u90 90),(R Z7837 u110 110),Z948⟩,⟨(R u102 Z1906 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2797,(R Z6402 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R Z269 u38 38),Z3774,(R Z7280 u82 82),(R Z269 u38 38)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z4965 u76 76),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2135,Z5727,Z2135,Z2135⟩,⟨(R (R Z2991 u42 42) u60 60),Z6670,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4136 u90 90),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u106 Z503 106)⟩,⟨(R Z1389 u92 92),(R (R Z5117 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6042 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3201,Z6876,Z3201,Z3201⟩⟩,⟨⟨Z709,(R Z4404 u90 90),(R Z7635 u92 92),Z709⟩,⟨Z1546,Z5289,Z1546,Z1546⟩,⟨(R Z2593 u82 82),(R Z6200 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3352,(R Z7010 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z70 65)⟩,⟨Z979,(R Z4818 u90 90),Z979,Z979⟩,⟨Z1981,(R Z5524 u90 90),Z1981,Z1981⟩,⟨(R u127 Z2850 127),(R Z6464 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R (R Z7314 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1236,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1236,Z1236⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z5779 u36 36) u100 100),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6729 u70 70),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z568,(R (R Z4214 u36 36) u100 100),(R (R Z7526 u24 24) u88 88),Z568⟩,⟨Z1464,(R (R Z5153 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2478,(R Z6077 u70 70),Z2478,Z2478⟩,⟨(R u63 Z3235 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4470,(R Z7676 u92 92),(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),Z5341,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6276,Z2645,Z2645⟩,⟨Z3399,(R (R Z7032 u70 70) u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3690,(R (R Z7230 u82 82) u92 92),Z139⟩,⟨Z1048,(R Z4906 u76 76),Z1048,Z1048⟩,⟨Z2038,(R Z5562 u90 90),Z2038,Z2038⟩,⟨Z2897,Z6543,Z2897,Z2897⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3880,(R (R Z7400 u24 24) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1289,(R Z5050 u76 76),Z1289,Z1289⟩,⟨Z2236,Z5870,Z2236,Z2236⟩,⟨(R u124 (R Z3121 u92 92) 124),Z6772,(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩,⟨⟨Z591,Z4296,(R (R Z7545 u24 24) u88 88),Z591⟩,⟨Z1497,(R Z5208 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6118,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R Z6935 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4560 u36 36) u100 100),(R Z7714 u110 110),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5372,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,Z7149,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4698,Z7807,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5430 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2782 102),(R (R Z6384 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R Z7267 u82 82),(R u1 Z201 1)⟩,⟨Z1085,(R Z4944 u76 76),Z1085,Z1085⟩,⟨(R Z2104 u42 42),Z5662,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),Z6624,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4070 u76 76),(R (R Z7498 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1343,Z5101,Z1343,Z1343⟩,⟨Z2338,Z6006,Z2338,Z2338⟩,⟨Z3183,(R (R Z6825 u92 92) u110 110),Z3183,Z3183⟩⟩,⟨⟨Z676,Z4368,(R (R Z7566 u24 24) u88 88),Z676⟩,⟨Z1518,Z5260,Z1518,Z1518⟩,⟨(R u49 Z2546 49),Z6166,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),(R (R Z6975 u70 70) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7184 u82 82) u110 110),(R u1 Z36 1)⟩,⟨Z952,(R (R Z4774 u36 36) u100 100),(R Z7850 u110 110),Z952⟩,⟨(R u102 Z1951 102),Z5495,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2806,Z6414,Z2806,Z2806⟩⟩,⟨⟨(R Z273 u38 38),Z3799,(R Z7284 u82 82),(R Z273 u38 38)⟩,⟨(R Z1151 u24 24),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2170 106),Z5747,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 Z3002 124),(R Z6695 u110 110),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u15 Z517 15),Z4146,(R (R Z7514 u24 24) u88 88),(R u15 Z517 15)⟩,⟨Z1395,Z5134,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,(R (R Z6889 u70 70) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4418 u90 90),(R Z7641 u92 92),(R (R Z721 u70 70) u110 110)⟩,⟨Z1550,(R Z5313 u90 90),Z1550,Z1550⟩,⟨(R u49 Z2597 49),(R Z6208 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,(R Z7016 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z986,(R (R Z4828 u36 36) u100 100),Z986,Z986⟩,⟨Z2002,(R Z5531 u90 90),Z2002,Z2002⟩,⟨Z2865,(R Z6488 u92 92),Z2865,Z2865⟩⟩,⟨⟨Z353,Z3847,(R (R Z7318 u24 24) u88 88),Z353⟩,⟨Z1254,(R Z5008 u76 76),Z1254,Z1254⟩,⟨Z2203,(R (R Z5785 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u127 Z3062 127),(R Z6736 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z577,Z4238,(R (R Z7530 u24 24) u88 88),Z577⟩,⟨Z1471,Z5168,Z1471,Z1471⟩,⟨(R Z2502 u110 110),(R Z6083 u70 70),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u63 Z3244 63),(R (R Z6911 u70 70) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4500,(R Z7681 u92 92),(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),Z5349,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6298,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3420,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3701,(R (R (R Z7234 u82 82) u92 92) u110 110),Z152⟩,⟨Z1057,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1057,Z1057⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5577 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R Z6555 u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z406,Z3886,(R (R Z7406 u24 24) u88 88),Z406⟩,⟨Z1293,Z5062,Z1293,Z1293⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4310,(R (R Z7549 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1502,(R Z5223 u90 90),Z1502,Z1502⟩,⟨(R u113 Z2529 113),Z6130,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4574 u36 36) u100 100),Z7718,(R u15 Z764 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5378 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,(R (R Z7087 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z7157,(R u65 Z23 65)⟩,⟨Z886,Z4712,Z7816,Z886⟩,⟨(R Z1893 u38 38),(R (R Z5444 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7271 u82 82),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z4952 u76 76) u90 90),Z1095,Z1095⟩,⟨(R u106 Z2110 106),Z5694,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2956 113),Z6632,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z470,(R (R (R Z4083 u36 36) u76 76) u100 100),(R (R (R Z7502 u24 24) u88 88) u92 92),Z470⟩,⟨Z1362,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1362,Z1362⟩,⟨(R Z2344 u110 110),Z6022,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3191,Z6836,Z3191,Z3191⟩⟩,⟨⟨Z689,(R Z4372 u90 90),(R Z7576 u92 92),Z689⟩,⟨Z1529,Z5267,Z1529,Z1529⟩,⟨(R u49 Z2550 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R (R Z6980 u70 70) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R Z7191 u82 82),(R u1 Z40 1)⟩,⟨Z966,(R Z4785 u90 90),Z966,Z966⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5510 u90 90),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u63 Z2826 63),(R Z6435 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,(R (R Z7288 u82 82) u110 110),(R u15 Z308 15)⟩,⟨Z1168,(R (R Z4975 u76 76) u90 90),Z1168,Z1168⟩,⟨(R u106 Z2177 106),(R (R Z5763 u36 36) u100 100),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3018,(R (R Z6714 u70 70) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4186,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u15 Z531 15)⟩,⟨Z1400,Z5140,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6059 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,(R Z6896 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z730 15),Z4446,(R Z7661 u92 92),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5327 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3376,(R (R Z7023 u70 70) u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R Z7219 u82 82),(R u65 Z116 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z4862 u36 36) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2015,(R Z5538 u90 90),Z2015,Z2015⟩,⟨(R Z2882 u24 24),Z6507,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z3861,(R Z7338 u92 92),(R Z374 u24 24)⟩,⟨Z1274,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2212,Z5827,Z2212,Z2212⟩,⟨(R u124 Z3105 124),(R (R Z6752 u82 82) u92 92),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z582,Z4266,(R (R (R Z7535 u24 24) u88 88) u110 110),Z582⟩,⟨Z1482,(R Z5194 u90 90),Z1482,Z1482⟩,⟨(R u49 Z2509 49),(R Z6100 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R (R Z6915 u70 70) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4514 u36 36) u100 100),Z7690,(R u79 Z751 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5355,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2680,Z6314,Z2680,Z2680⟩,⟨Z3437,(R Z7046 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3719,(R Z7241 u82 82),(R Z165 u36 36)⟩,⟨Z1064,(R Z4921 u76 76),Z1064,Z1064⟩,⟨(R u102 Z2058 102),(R Z5583 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2911 u88 88),Z6574,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3996 u90 90),(R (R Z7410 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1297,Z5072,Z1297,Z1297⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R Z5974 u24 24) u88 88),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3140 63),(R (R Z6799 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4316 u90 90),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u15 Z633 15)⟩,⟨Z1506,(R Z5230 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2533 113),Z6139,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4579 u36 36) u100 100),(R Z7727 u110 110),(R u15 Z768 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5404,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2739 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R Z7111 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z4632,Z7770,(R u79 Z793 79)⟩,⟨(R Z1789 u36 36),(R Z5418 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,(R (R Z6373 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z190 u100 100),Z3739,(R Z7257 u82 82),(R Z190 u100 100)⟩,⟨Z1074,(R Z4933 u76 76),Z1074,Z1074⟩,⟨(R u102 Z2070 102),(R (R Z5614 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2921 49),Z6603,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4032,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u65 Z437 65)⟩,⟨Z1303,Z5084,Z1303,Z1303⟩,⟨(R u124 (R u106 Z2280 106) 124),Z5986,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u127 Z3162 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4329 u36 36) u100 100),(R (R Z7559 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1511,Z5239,Z1511,Z1511⟩,⟨(R u113 Z2538 113),Z6148,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7168 u110 110),(R u65 Z28 65)⟩,⟨Z922,(R Z4740 u76 76),Z7824,Z922⟩,⟨(R u102 Z1900 102),(R (R Z5465 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2794,(R (R Z6398 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z249,Z3769,(R Z7277 u82 82),Z249⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4958 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2119 106),(R (R Z5713 u36 36) u100 100),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z2988 u42 42) u60 60),Z6656,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4133 u90 90),(R (R (R Z7507 u24 24) u88 88) u92 92),(R Z484 u42 42)⟩,⟨Z1382,(R Z5112 u90 90),Z1382,Z1382⟩,⟨Z2358,(R Z6032 u70 70),Z2358,Z2358⟩,⟨Z3198,Z6866,Z3198,Z3198⟩⟩,⟨⟨Z695,(R (R (R Z4384 u36 36) u90 90) u100 100),Z7587,Z695⟩,⟨Z1540,(R (R Z5274 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u113 Z2572 113),(R Z6194 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z7004 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z973,(R Z4813 u90 90),Z973,Z973⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z5520 u90 90),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u127 Z2846 127),(R Z6454 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3829,(R (R Z7310 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R Z4987 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z5775 u36 36) u100 100),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6725 u70 70),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4200 u90 90),(R (R Z7523 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1411,(R (R Z5149 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2475,(R Z6072 u70 70),Z2475,Z2475⟩,⟨(R Z3228 u110 110),(R (R Z6904 u70 70) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z739 15),Z4456,(R Z7671 u92 92),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5336 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R Z7029 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R Z7226 u82 82),(R u65 Z128 65)⟩,⟨Z1023,Z4890,Z1023,Z1023⟩,⟨Z2028,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2028,Z2028⟩,⟨Z2888,Z6536,Z2888,Z2888⟩⟩,⟨⟨Z397,Z3875,Z7380,Z397⟩,⟨(R Z1285 u90 90),(R Z5031 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2225,Z5859,Z2225,Z2225⟩,⟨(R u124 Z3118 124),(R Z6762 u82 82),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨Z588,(R (R Z4276 u36 36) u100 100),(R (R Z7541 u24 24) u88 88),Z588⟩,⟨Z1494,Z5203,Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6112,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R (R Z6928 u70 70) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4538,Z7707,(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5365,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2691 124),Z6344,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3456,(R (R Z7054 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7123,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4680,(R Z7799 u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5425 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2776 u38 38),(R (R Z6378 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z194,Z3747,(R Z7264 u82 82),Z194⟩,⟨Z1082,(R Z4939 u76 76),Z1082,Z1082⟩,⟨(R Z2081 u100 100),Z5655,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2940 113),Z6611,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4058 u76 76),(R (R Z7495 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨Z2317,Z5998,Z2317,Z2317⟩,⟨(R u127 Z3166 127),(R Z6818 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4356,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u79 Z659 79)⟩,⟨Z1515,Z5247,Z1515,Z1515⟩,⟨(R u49 Z2543 49),(R Z6155 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6969 u70 70),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7181 u82 82),(R u65 Z32 65)⟩,⟨Z949,(R (R Z4758 u36 36) u100 100),(R Z7839 u110 110),Z949⟩,⟨(R u102 Z1907 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2798 102),(R Z6404 u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3793,(R Z7281 u82 82),(R Z270 u38 38)⟩,⟨Z1129,(R (R Z4966 u76 76) u90 90),Z1129,Z1129⟩,⟨(R u106 Z2164 106),Z5739,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 Z2992 124),Z6672,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4138,(R (R (R Z7511 u24 24) u88 88) u92 92),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1390 u92 92),Z5127,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6043 u70 70),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3203,(R Z6879 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R Z718 u70 70),(R Z4408 u90 90),(R Z7636 u92 92),(R Z718 u70 70)⟩,⟨(R Z1547 u90 90),Z5307,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2594,(R Z6203 u82 82),Z2594,Z2594⟩,⟨Z3353,(R Z7011 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3641,(R (R (R Z7210 u24 24) u82 82) u88 88),(R (R Z87 u70 70) u82 82)⟩,⟨Z980,(R Z4822 u90 90),Z980,Z980⟩,⟨Z1989,(R Z5526 u90 90),Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R Z6468 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3835,(R (R Z7315 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1238,(R Z5001 u76 76),Z1238,Z1238⟩,⟨Z2189,(R (R Z5780 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6730 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z569,(R (R Z4215 u36 36) u100 100),(R (R (R Z7527 u24 24) u88 88) u110 110),Z569⟩,⟨Z1465,(R (R Z5154 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2479,(R Z6079 u70 70),Z2479,Z2479⟩,⟨(R u63 Z3237 63),(R (R Z6908 u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4474 u36 36) u100 100),(R Z7677 u92 92),(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),Z5344,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z6292,Z2647,Z2647⟩,⟨Z3412,(R (R Z7033 u70 70) u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R (R Z7231 u82 82) u92 92),Z141⟩,⟨Z1051,(R (R Z4907 u76 76) u90 90),Z1051,Z1051⟩,⟨Z2039,(R Z5563 u90 90),Z2039,Z2039⟩,⟨Z2899,Z6547,Z2899,Z2899⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3881,(R (R Z7401 u24 24) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1290,(R Z5051 u76 76),Z1290,Z1290⟩,⟨Z2237,(R Z5954 u70 70),Z2237,Z2237⟩,⟨(R u124 (R Z3122 u92 92) 124),Z6774,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨Z618,Z4298,(R (R Z7546 u24 24) u88 88),Z618⟩,⟨Z1499,(R (R Z5212 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6120,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z6945 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4568 u36 36) u100 100),Z7715,(R u15 Z761 15)⟩,⟨Z1712,(R (R Z5374 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,(R (R Z7084 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7153,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4700,(R Z7808 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5432,Z1817,Z1817⟩,⟨Z2783,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z211 1),Z3759,(R (R Z7268 u82 82) u110 110),(R u1 Z211 1)⟩,⟨Z1086,(R Z4948 u76 76),Z1086,Z1086⟩,⟨(R Z2105 u42 42),(R (R Z5668 u36 36) u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),Z6628,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,(R Z4078 u76 76),(R (R Z7499 u24 24) u88 88),Z455⟩,⟨Z1350,(R Z5102 u90 90),Z1350,Z1350⟩,⟨Z2341,Z6008,Z2341,Z2341⟩,⟨Z3185,(R Z6827 u92 92),Z3185,Z3185⟩⟩,⟨⟨Z678,(R Z4369 u90 90),(R Z7567 u92 92),Z678⟩,⟨Z1519,Z5263,Z1519,Z1519⟩,⟨(R u49 Z2547 49),Z6168,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R (R Z6976 u70 70) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7186 u82 82),(R u1 Z37 1)⟩,⟨Z961,Z4776,Z7852,Z961⟩,⟨(R u102 Z1953 102),Z5499,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2814 63),Z6423,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3800,(R Z7285 u82 82),Z300⟩,⟨(R Z1153 u24 24),(R (R Z4971 u76 76) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),Z5749,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 (R u106 Z3003 106) 124),Z6706,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4152 u36 36) u100 100),(R (R Z7515 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1396,Z5135,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6051 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,(R Z6893 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4420 u90 90),(R Z7642 u92 92),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1551 u90 90),Z5314,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2598 49),(R Z6209 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R Z7017 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z990,(R (R Z4849 u36 36) u100 100),Z990,Z990⟩,⟨Z2004,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2004,Z2004⟩,⟨Z2871,(R Z6490 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z354,Z3848,(R (R Z7319 u24 24) u88 88),Z354⟩,⟨Z1259,(R Z5009 u76 76),Z1259,Z1259⟩,⟨Z2204,(R (R Z5787 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u127 Z3063 127),Z6740,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,Z4250,(R (R Z7532 u24 24) u88 88),Z579⟩,⟨Z1478,Z5179,Z1478,Z1478⟩,⟨(R Z2503 u110 110),(R (R Z6087 u70 70) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3247 63),(R (R Z6912 u70 70) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4504,(R (R Z7683 u92 92) u110 110),(R u79 Z748 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5351,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6304 u92 92),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3433,(R (R Z7041 u82 82) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z153,Z3703,(R (R Z7235 u82 82) u92 92),Z153⟩,⟨Z1058,(R Z4916 u76 76),Z1058,Z1058⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5578 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2908 u88 88),Z6559,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3978,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u1 Z408 1)⟩,⟨Z1294,(R (R Z5063 u36 36) u100 100),Z1294,Z1294⟩,⟨Z2242,(R Z5962 u82 82),Z2242,Z2242⟩,⟨(R u63 Z3127 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4312,(R (R Z7550 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1503,(R Z5224 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6131,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4576 u36 36) u100 100),(R Z7719 u110 110),(R u15 Z765 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5379 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2732 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,(R (R Z7088 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z7160,(R u65 Z24 65)⟩,⟨Z887,Z4720,Z7818,Z887⟩,⟨(R Z1894 u38 38),(R (R Z5454 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,(R (R Z6392 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z7272 u82 82),(R u65 Z237 65)⟩,⟨Z1096,(R Z4953 u76 76),Z1096,Z1096⟩,⟨(R u106 Z2112 106),Z5704,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2958 113),(R Z6638 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R (R Z7503 u24 24) u88 88) u92 92),Z471⟩,⟨Z1364,(R Z5107 u90 90),Z1364,Z1364⟩,⟨(R Z2345 u110 110),Z6024,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3194,(R Z6852 u110 110),Z3194,Z3194⟩⟩,⟨⟨Z690,(R Z4374 u90 90),(R Z7577 u92 92),Z690⟩,⟨Z1530,(R (R Z5269 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2551 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,(R (R Z6981 u70 70) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z967,(R (R Z4789 u36 36) u100 100),Z967,Z967⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R (R Z5511 u36 36) u90 90) u100 100),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u127 Z2834 127),Z6438,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3817,(R (R Z7289 u82 82) u110 110),(R u15 Z309 15)⟩,⟨Z1171,(R (R Z4976 u76 76) u90 90),Z1171,Z1171⟩,⟨(R u106 Z2178 106),(R (R Z5764 u36 36) u100 100),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3030 63),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4188,(R (R Z7519 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1402,Z5143,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6062 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u110 110),(R (R Z6897 u70 70) u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z731 15),Z4448,(R (R Z7663 u92 92) u110 110),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5328 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,(R Z7024 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z7220 u82 82),(R u65 Z117 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4863 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2022,(R Z5541 u90 90),Z2022,Z2022⟩,⟨(R Z2883 u24 24),(R Z6518 u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),Z3866,(R (R Z7339 u92 92) u110 110),(R Z377 u24 24)⟩,⟨Z1277,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1277,Z1277⟩,⟨Z2217,Z5828,Z2217,Z2217⟩,⟨(R u124 Z3108 124),(R Z6753 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z584,Z4270,(R (R Z7537 u24 24) u88 88),Z584⟩,⟨Z1483,Z5195,Z1483,Z1483⟩,⟨(R u49 Z2510 49),(R Z6102 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4515 u36 36) u100 100),Z7692,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5359,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2682 124),Z6322,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3439,(R Z7047 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z173,Z3726,(R Z7243 u82 82),Z173⟩,⟨Z1065,(R (R Z4923 u76 76) u90 90),Z1065,Z1065⟩,⟨(R u102 Z2059 102),(R (R Z5598 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),Z4000,Z7412,(R u1 Z423 1)⟩,⟨Z1298,(R Z5074 u90 90),Z1298,Z1298⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R Z5976 u24 24) u88 88),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨(R u127 Z3151 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4320,(R (R Z7555 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1507,(R Z5231 u90 90),Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6140,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4580 u36 36) u100 100),(R Z7763 u110 110),(R u79 Z786 79)⟩,⟨Z1765,Z5408,Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R (R Z7092 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R (R Z7114 u92 92) u110 110),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4636,(R Z7778 u110 110),(R u79 Z794 79)⟩,⟨Z1808,(R Z5419 u90 90),Z1808,Z1808⟩,⟨Z2755,(R (R Z6374 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3742,(R Z7259 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1075,(R Z4936 u76 76),Z1075,Z1075⟩,⟨(R u102 Z2071 102),(R (R Z5616 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2927 49),Z6604,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4036,(R (R Z7490 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1304,Z5085,Z1304,Z1304⟩,⟨Z2295,Z5990,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4330 u36 36) u100 100),(R (R Z7560 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1512,Z5243,Z1512,Z1512⟩,⟨(R u113 Z2540 113),Z6150,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z29 65)⟩,⟨Z940,(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7827 u110 110),Z940⟩,⟨(R u102 Z1901 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2795 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z258,Z3771,(R Z7278 u82 82),Z258⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z4962 u76 76),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2125,(R (R Z5714 u36 36) u100 100),Z2125,Z2125⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z6659 u110 110),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4134 u90 90),(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R Z485 u42 42)⟩,⟨Z1387,(R Z5114 u90 90),Z1387,Z1387⟩,⟨Z2364,(R (R Z6035 u70 70) u82 82),Z2364,Z2364⟩,⟨Z3199,(R Z6874 u110 110),Z3199,Z3199⟩⟩,⟨⟨Z697,(R Z4399 u90 90),(R Z7608 u110 110),Z697⟩,⟨Z1541,(R (R Z5276 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u113 Z2573 113),(R Z6195 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,(R (R Z7005 u70 70) u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z63 65)⟩,⟨Z974,(R Z4815 u90 90),Z974,Z974⟩,⟨Z1977,(R Z5521 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6456 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3830,(R (R Z7311 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1181,(R Z4990 u76 76),Z1181,Z1181⟩,⟨(R u106 Z2186 106),(R (R Z5776 u36 36) u100 100),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6726 u70 70),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4210,(R (R Z7524 u24 24) u88 88),(R Z562 u76 76)⟩,⟨(R Z1418 u60 60),(R (R Z5151 u36 36) u100 100),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2476,(R Z6075 u70 70),Z2476,Z2476⟩,⟨(R Z3229 u110 110),(R (R (R Z6905 u70 70) u82 82) u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z741 15),Z4466,(R Z7672 u92 92),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5337 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6260,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R Z7030 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R (R Z7227 u82 82) u92 92),(R u65 Z129 65)⟩,⟨Z1025,Z4894,Z1025,Z1025⟩,⟨Z2029,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2029,Z2029⟩,⟨Z2891,Z6538,Z2891,Z2891⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3877,(R (R Z7398 u24 24) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1286 u90 90),(R Z5046 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,Z5863,Z2229,Z2229⟩,⟨(R u124 (R Z3119 u92 92) 124),(R Z6763 u82 82),(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨Z589,Z4290,(R (R (R Z7542 u24 24) u88 88) u110 110),Z589⟩,⟨Z1495,Z5204,Z1495,Z1495⟩,⟨(R u49 Z2518 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z6931 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z758,Z4550,Z7712,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5369,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u100 100),Z6348,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3458,(R (R Z7068 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,Z7137,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4692,(R Z7804 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5426 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2778 u38 38),(R (R Z6380 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3749,(R Z7265 u82 82),(R u1 Z199 1)⟩,⟨Z1083,(R Z4941 u76 76),Z1083,Z1083⟩,⟨Z2083,Z5659,Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6612,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4060 u76 76),(R (R Z7496 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1308,(R (R Z5092 u36 36) u100 100),Z1308,Z1308⟩,⟨Z2318,Z6000,Z2318,Z2318⟩,⟨Z3175,(R Z6819 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4357,(R (R Z7564 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1516,(R (R Z5248 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6163,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),(R Z6970 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z7182 u82 82),(R u65 Z34 65)⟩,⟨Z950,Z4764,Z7841,Z950⟩,⟨Z1911,(R (R Z5472 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u102 Z2799 102),Z6406,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3794,(R Z7282 u82 82),(R Z271 u38 38)⟩,⟨Z1141,(R (R Z4967 u76 76) u90 90),Z1141,Z1141⟩,⟨(R u106 Z2165 106),Z5743,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u124 (R u106 Z2994 106) 124),Z6684,(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨Z512,Z4140,(R (R Z7512 u24 24) u88 88),Z512⟩,⟨(R Z1392 u92 92),(R (R Z5128 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R Z6044 u70 70),Z2401,Z2401⟩,⟨Z3208,(R (R Z6884 u70 70) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4410 u90 90),(R Z7638 u92 92),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1548 u90 90),Z5309,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2595 49),(R Z6204 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3355,(R (R Z7012 u70 70) u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z88⟩,⟨Z984,(R Z4823 u90 90),Z984,Z984⟩,⟨Z1990,(R Z5527 u90 90),Z1990,Z1990⟩,⟨Z2855,(R Z6472 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u79 Z344 79)⟩,⟨Z1247,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1247,Z1247⟩,⟨Z2191,(R (R Z5782 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R Z6731 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z573,(R (R Z4216 u36 36) u100 100),(R (R Z7528 u24 24) u88 88),Z573⟩,⟨Z1469,(R (R Z5156 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2498,(R Z6080 u70 70),Z2498,Z2498⟩,⟨(R u63 Z3239 63),(R (R Z6909 u70 70) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4476 u36 36) u100 100),(R (R Z7678 u92 92) u110 110),(R u79 Z745 79)⟩,⟨Z1629,Z5347,Z1629,Z1629⟩,⟨(R Z2669 u60 60),(R (R Z6294 u24 24) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3417,(R Z7035 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3694,(R (R Z7232 u82 82) u92 92),Z146⟩,⟨Z1052,(R Z4908 u76 76),Z1052,Z1052⟩,⟨Z2040,(R Z5565 u90 90),Z2040,Z2040⟩,⟨Z2902,Z6548,Z2902,Z2902⟩⟩,⟨⟨(R Z404 u88 88),Z3882,(R (R Z7403 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1291,(R Z5053 u76 76),Z1291,Z1291⟩,⟨Z2238,(R Z5956 u70 70),Z2238,Z2238⟩,⟨(R u124 (R Z3123 u92 92) 124),Z6777,(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩,⟨⟨(R u15 Z619 15),Z4300,(R (R Z7547 u24 24) u88 88),(R u15 Z619 15)⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z6122 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4570 u36 36) u100 100),Z7716,(R u15 Z762 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5376 u36 36) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R (R (R Z6355 u24 24) u88 88) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R (R Z7085 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7154 u110 110),(R u65 Z21 65)⟩,⟨Z875,Z4706,(R Z7812 u110 110),Z875⟩,⟨Z1871,Z5435,Z1871,Z1871⟩,⟨(R u102 Z2787 102),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R Z7269 u82 82),(R u1 Z213 1)⟩,⟨Z1093,(R Z4949 u76 76),Z1093,Z1093⟩,⟨(R Z2107 u42 42),(R (R Z5669 u36 36) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),Z6630,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R (R (R Z4081 u36 36) u76 76) u100 100),(R (R Z7500 u24 24) u88 88),Z459⟩,⟨Z1355,(R Z5103 u90 90),Z1355,Z1355⟩,⟨(R Z2342 u110 110),Z6010,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3186,(R Z6828 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z680,(R Z4370 u90 90),(R Z7570 u92 92),Z680⟩,⟨Z1520,Z5264,Z1520,Z1520⟩,⟨(R u49 Z2548 49),(R Z6176 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R (R Z6977 u70 70) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7187 u82 82),(R u1 Z38 1)⟩,⟨Z964,Z4780,Z964,Z964⟩,⟨(R u102 Z1956 102),Z5503,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),Z6426,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3810,(R Z7286 u82 82),(R u15 Z302 15)⟩,⟨(R Z1154 u24 24),(R (R Z4973 u76 76) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2172 106),Z5751,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u124 (R u106 Z3005 106) 124),Z6712,(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4172,(R (R Z7516 u24 24) u88 88),(R u15 Z519 15)⟩,⟨Z1397,Z5137,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6054 u70 70) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,(R Z6894 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4426,(R Z7647 u92 92),(R (R Z723 u70 70) u110 110)⟩,⟨(R Z1552 u90 90),(R (R Z5317 u36 36) u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2610 49),(R Z6210 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,(R (R Z7018 u70 70) u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R (R Z7215 u82 82) u92 92),(R u1 Z104 1)⟩,⟨Z1006,Z4855,Z1006,Z1006⟩,⟨Z2009,(R Z5536 u90 90),Z2009,Z2009⟩,⟨Z2880,(R Z6492 u92 92),Z2880,Z2880⟩⟩,⟨⟨Z357,Z3849,Z7321,Z357⟩,⟨Z1260,(R Z5011 u76 76),Z1260,Z1260⟩,⟨Z2209,Z5823,Z2209,Z2209⟩,⟨(R u124 Z3099 124),Z6746,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z580,(R Z4258 u90 90),(R (R Z7533 u24 24) u88 88),Z580⟩,⟨Z1480,Z5187,Z1480,Z1480⟩,⟨(R Z2504 u110 110),(R Z6091 u70 70),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3248 127),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4510,(R (R Z7684 u92 92) u110 110),(R u79 Z749 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5352,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6310,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3434,(R Z7044 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3704,(R (R Z7236 u82 82) u92 92),Z158⟩,⟨Z1059,(R Z4917 u76 76),Z1059,Z1059⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5580 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2909 u88 88),Z6563,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3980,(R (R Z7408 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1295,Z5068,Z1295,Z1295⟩,⟨Z2249,Z5970,Z2249,Z2249⟩,⟨(R u63 Z3128 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4313 u90 90),(R (R Z7551 u24 24) u88 88),(R u15 Z631 15)⟩,⟨Z1504,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6132,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4577 u36 36) u100 100),(R Z7723 u110 110),(R u15 Z766 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5381 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,(R (R Z7089 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R Z7163 u110 110),(R u65 Z25 65)⟩,⟨Z888,Z4728,(R Z7819 u110 110),Z888⟩,⟨(R Z1896 u38 38),Z5456,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2791 102),(R (R Z6393 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R Z7273 u82 82),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),(R Z4954 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z5709 u36 36) u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2961,(R Z6639 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R Z481 u42 42),(R Z4106 u76 76),(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z481 u42 42)⟩,⟨Z1366,(R Z5109 u90 90),Z1366,Z1366⟩,⟨Z2347,Z6026,Z2347,Z2347⟩,⟨Z3195,Z6857,Z3195,Z3195⟩⟩,⟨⟨Z691,(R (R (R Z4381 u36 36) u90 90) u100 100),Z7581,Z691⟩,⟨Z1534,(R (R Z5271 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2568 113),(R Z6182 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3323,(R Z6985 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u1 Z42 1)⟩,⟨Z969,Z4795,Z969,Z969⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5515 u90 90),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u127 Z2837 127),Z6446,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7296,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R Z4978 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2182 106),(R (R Z5765 u36 36) u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3031 63),(R (R Z6719 u70 70) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4190,(R (R Z7520 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1405,Z5144,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6063 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,(R Z6898 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z732 15),Z4450,(R Z7665 u92 92),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5329 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6228 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,(R Z7025 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R Z7221 u82 82),(R u65 Z118 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4864 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2024,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2024,Z2024⟩,⟨(R Z2884 u24 24),(R Z6519 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3868,(R Z7341 u92 92),(R Z378 u24 24)⟩,⟨Z1280,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨Z2219,Z5829,Z2219,Z2219⟩,⟨(R u124 Z3109 124),(R Z6754 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z585,(R (R Z4273 u36 36) u100 100),(R (R Z7538 u24 24) u88 88),Z585⟩,⟨Z1490,Z5197,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R Z6103 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4516 u36 36) u100 100),(R Z7693 u110 110),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5360,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2684 124),Z6323,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3451,(R Z7048 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z179,Z3729,(R (R Z7244 u82 82) u110 110),Z179⟩,⟨Z1070,(R Z4926 u76 76),Z1070,Z1070⟩,⟨(R u102 Z2060 102),(R (R Z5609 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2914 49),Z6598,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4002,(R Z7423 u92 92),(R u1 Z424 1)⟩,⟨Z1299,(R (R Z5078 u36 36) u100 100),Z1299,Z1299⟩,⟨(R u106 Z2269 106),Z5978,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3152 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4324,(R (R Z7556 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1508,(R Z5232 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z6142,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4585 u36 36) u100 100),Z7766,(R u79 Z787 79)⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,(R (R Z7093 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7116 u92 92),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4648,(R Z7787 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5420 u90 90),Z1809,Z1809⟩,⟨Z2764,(R (R Z6375 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3745,(R Z7260 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z1076,(R Z4937 u76 76),Z1076,Z1076⟩,⟨(R u102 Z2072 102),Z5627,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2932 49),Z6607,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4048,(R (R Z7491 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1305,Z5087,Z1305,Z1305⟩,⟨Z2300,Z5992,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z6806 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4331 u36 36) u100 100),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u79 Z657 79)⟩,⟨Z1513,Z5244,Z1513,Z1513⟩,⟨Z2541,Z6151,Z2541,Z2541⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6963 u70 70),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R Z7177 u82 82),(R u65 Z30 65)⟩,⟨Z941,(R Z4747 u76 76),(R Z7829 u110 110),Z941⟩,⟨(R u102 Z1905 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2796 102),(R (R Z6400 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z261,Z3773,(R (R Z7279 u82 82) u110 110),Z261⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z4963 u76 76),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2128,(R (R Z5716 u36 36) u100 100),Z2128,Z2128⟩,⟨(R Z2990 u42 42),Z6668,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4135 u90 90),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u106 Z492 106)⟩,⟨(R Z1388 u92 92),Z5116,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6036 u70 70) u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3200,Z6875,Z3200,Z3200⟩⟩,⟨⟨Z703,(R Z4400 u90 90),(R Z7633 u92 92),Z703⟩,⟨Z1542,Z5288,Z1542,Z1542⟩,⟨(R u113 Z2575 113),(R Z6196 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,(R Z7008 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u65 Z65 65)⟩,⟨Z978,(R (R (R Z4816 u36 36) u90 90) u100 100),Z978,Z978⟩,⟨Z1978,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z6460 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R (R Z7313 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1235,(R Z4991 u76 76),Z1235,Z1235⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5778 u36 36) u100 100),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6727 u70 70) u110 110),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z567,(R (R Z4213 u36 36) u100 100),(R (R Z7525 u24 24) u88 88),Z567⟩,⟨Z1447,(R (R Z5152 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2477,(R Z6076 u70 70),Z2477,Z2477⟩,⟨(R u63 Z3234 63),(R (R Z6906 u70 70) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4468,(R (R Z7674 u92 92) u110 110),(R u79 Z742 79)⟩,⟨Z1606,(R Z5339 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6272,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R (R Z7031 u70 70) u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R (R Z7229 u82 82) u92 92),(R u65 Z130 65)⟩,⟨Z1046,(R Z4904 u76 76),Z1046,Z1046⟩,⟨Z2030,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2030,Z2030⟩,⟨Z2896,Z6539,Z2896,Z2896⟩⟩,⟨⟨(R Z401 u70 70),Z3879,(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z401 u70 70)⟩,⟨Z1287,(R Z5047 u76 76),Z1287,Z1287⟩,⟨Z2230,Z5865,Z2230,Z2230⟩,⟨(R u124 (R Z3120 u92 92) 124),(R (R Z6765 u24 24) u88 88),(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨Z590,Z4294,(R (R Z7544 u24 24) u88 88),Z590⟩,⟨Z1496,Z5207,Z1496,Z1496⟩,⟨(R u49 Z2524 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4558 u36 36) u100 100),Z7713,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5370,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R (R Z6350 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3460,(R (R Z7082 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,Z7142,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4696,Z7805,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5427 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2781,(R (R Z6382 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R Z7266 u82 82),(R u1 Z200 1)⟩,⟨Z1084,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1084,Z1084⟩,⟨Z2102,Z5660,Z2102,Z2102⟩,⟨(R u113 Z2946 113),(R Z6615 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4066 u76 76) u90 90),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u65 Z450 65)⟩,⟨Z1341,Z5099,Z1341,Z1341⟩,⟨Z2319,Z6004,Z2319,Z2319⟩,⟨Z3177,(R Z6824 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z671,Z4359,(R (R Z7565 u24 24) u88 88),Z671⟩,⟨Z1517,(R (R Z5258 u36 36) u100 100),Z1517,Z1517⟩,⟨(R u49 Z2545 49),Z6164,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),(R (R Z6971 u70 70) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7183 u82 82),Z35⟩,⟨Z951,(R Z4770 u90 90),Z7848,Z951⟩,⟨Z1923,Z5484,Z1923,Z1923⟩,⟨Z2801,Z6410,Z2801,Z2801⟩⟩,⟨⟨(R Z272 u38 38),Z3797,(R (R Z7283 u82 82) u110 110),(R Z272 u38 38)⟩,⟨Z1142,(R (R Z4968 u76 76) u90 90),Z1142,Z1142⟩,⟨(R u106 Z2166 106),Z5746,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2997 106),Z6688,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4142,(R (R Z7513 u24 24) u88 88),(R u15 Z513 15)⟩,⟨Z1393,Z5130,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3210,(R (R (R Z6887 u24 24) u70 70) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z720 u110 110),(R Z4412 u90 90),(R Z7640 u92 92),(R Z720 u110 110)⟩,⟨(R Z1549 u90 90),Z5311,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2596 49),(R Z6207 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,(R Z7015 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z90 1)⟩,⟨Z985,(R Z4825 u90 90),Z985,Z985⟩,⟨Z2001,(R Z5528 u90 90),Z2001,Z2001⟩,⟨Z2859,(R Z6482 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3843,(R (R Z7317 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1248,(R Z5007 u76 76),Z1248,Z1248⟩,⟨Z2193,(R (R Z5783 u36 36) u100 100),Z2193,Z2193⟩,⟨(R u127 Z3061 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z574,Z4230,(R (R Z7529 u24 24) u88 88),Z574⟩,⟨Z1470,Z5167,Z1470,Z1470⟩,⟨(R Z2501 u110 110),(R Z6081 u70 70),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u63 Z3241 63),(R (R Z6910 u70 70) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4484,(R Z7680 u92 92),(R u79 Z746 79)⟩,⟨(R Z1630 u24 24),Z5348,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u36 36),(R (R Z6295 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3418,(R Z7038 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z147,Z3697,(R (R Z7233 u82 82) u92 92),Z147⟩,⟨Z1053,(R Z4910 u76 76),Z1053,Z1053⟩,⟨Z2050,(R Z5576 u90 90),Z2050,Z2050⟩,⟨Z2906,(R Z6554 u110 110),Z2906,Z2906⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3885,(R (R Z7404 u24 24) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1292,(R Z5059 u90 90),Z1292,Z1292⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨Z3124,(R (R Z6793 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4302,(R (R (R Z7548 u24 24) u88 88) u110 110),(R u15 Z621 15)⟩,⟨Z1501,(R Z5222 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2528 113),(R Z6124 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4572 u36 36) u100 100),Z7717,(R u15 Z763 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5377 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2727 113),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R (R Z7086 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7155,(R u65 Z22 65)⟩,⟨Z885,Z4708,(R Z7814 u110 110),Z885⟩,⟨(R Z1892 u38 38),Z5443,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2788,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7270 u82 82),(R u65 Z232 65)⟩,⟨Z1094,(R Z4951 u76 76),Z1094,Z1094⟩,⟨(R Z2108 u42 42),(R (R Z5671 u36 36) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),Z6631,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z460,(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R (R Z7501 u24 24) u88 88) u92 92),Z460⟩,⟨Z1356,(R Z5104 u90 90),Z1356,Z1356⟩,⟨(R Z2343 u110 110),(R Z6014 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3189,(R Z6835 u110 110),Z3189,Z3189⟩⟩,⟨⟨Z688,(R Z4371 u90 90),(R Z7571 u92 92),Z688⟩,⟨Z1528,Z5265,Z1528,Z1528⟩,⟨(R u49 Z2549 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R (R (R Z6978 u70 70) u92 92) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z965,Z4781,Z965,Z965⟩,⟨(R u102 Z1962 102),(R Z5509 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2824 63),Z6430,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3813,(R (R Z7287 u82 82) u110 110),(R u15 Z305 15)⟩,⟨Z1167,(R (R Z4974 u76 76) u90 90),Z1167,Z1167⟩,⟨(R u106 Z2176 106),(R (R Z5762 u36 36) u100 100),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z3008 106),(R Z6713 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4176,(R (R Z7517 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1399,(R (R Z5138 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6056 u70 70) u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3218,(R Z6895 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4432 u36 36) u100 100),(R (R Z7656 u92 92) u110 110),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5323,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6212 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,(R Z7021 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7216 u82 82),(R u65 Z115 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z4860 u36 36) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2010,(R Z5537 u90 90),Z2010,Z2010⟩,⟨(R Z2881 u24 24),Z6503,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z366,Z3854,(R Z7332 u92 92),Z366⟩,⟨Z1273,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1273,Z1273⟩,⟨Z2211,Z5824,Z2211,Z2211⟩,⟨(R u124 Z3100 124),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z581,Z4262,(R (R Z7534 u24 24) u88 88),Z581⟩,⟨Z1481,Z5189,Z1481,Z1481⟩,⟨Z2505,(R Z6096 u70 70),Z2505,Z2505⟩,⟨(R u127 Z3249 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4513 u36 36) u100 100),(R Z7686 u92 92),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),(R (R Z5353 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u124 Z2678 124),Z6311,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3436,(R Z7045 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3706,(R (R Z7237 u82 82) u92 92),(R Z164 u36 36)⟩,⟨Z1063,(R Z4920 u76 76),Z1063,Z1063⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5581 u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2910 u88 88),Z6568,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3986,(R (R Z7409 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1296,Z5069,Z1296,Z1296⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),Z5972,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3137 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4315 u90 90),(R (R Z7552 u24 24) u88 88),(R u15 Z632 15)⟩,⟨Z1505,(R Z5229 u90 90),Z1505,Z1505⟩,⟨(R u113 Z2532 113),Z6136,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4578 u36 36) u100 100),Z7726,(R u15 Z767 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5393,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2738 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R (R Z7090 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,Z7165,(R u65 Z26 65)⟩,⟨Z889,(R Z4733 u76 76),Z7822,Z889⟩,⟨Z1897,Z5459,Z1897,Z1897⟩,⟨Z2792,(R (R Z6394 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R (R Z7274 u82 82) u110 110),(R u65 Z239 65)⟩,⟨Z1111,(R Z4955 u76 76),Z1111,Z1111⟩,⟨(R u106 Z2115 106),(R (R Z5711 u36 36) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2965,Z6647,Z2965,Z2965⟩⟩,⟨⟨(R Z482 u42 42),Z4122,(R (R (R Z7505 u24 24) u88 88) u92 92),(R Z482 u42 42)⟩,⟨Z1367,(R Z5110 u90 90),Z1367,Z1367⟩,⟨Z2351,Z6028,Z2351,Z2351⟩,⟨Z3196,(R Z6859 u110 110),Z3196,Z3196⟩⟩,⟨⟨Z692,(R (R (R Z4382 u36 36) u90 90) u100 100),Z7583,Z692⟩,⟨Z1535,(R (R Z5272 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2569 113),(R Z6184 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z6987 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z970,(R (R Z4803 u36 36) u100 100),Z970,Z970⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z5516 u90 90),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u127 Z2840 127),Z6448,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3826,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5767 u36 36) u100 100),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u63 Z3036 63),(R Z6720 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4197 u90 90),(R (R Z7521 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1406,Z5145,Z1406,Z1406⟩,⟨Z2454,(R Z6064 u70 70),Z2454,Z2454⟩,⟨(R Z3226 u110 110),(R (R Z6901 u70 70) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z734 15),Z4452,(R Z7666 u92 92),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6232 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z7026 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R Z7222 u82 82),(R u65 Z126 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4865 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2025,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2025,Z2025⟩,⟨(R Z2885 u24 24),Z6534,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z3873,(R Z7349 u110 110),(R Z379 u24 24)⟩,⟨(R Z1282 u90 90),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨(R u124 Z3111 124),(R Z6757 u82 82),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z586,(R (R Z4274 u36 36) u100 100),(R (R Z7539 u24 24) u88 88),Z586⟩,⟨Z1491,(R (R Z5198 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2512 49),(R Z6104 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3253 127),(R (R Z6920 u70 70) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4530,Z7698,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5362,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,Z6332,Z2686,Z2686⟩,⟨Z3452,(R (R Z7049 u82 82) u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3733,(R Z7245 u82 82),(R Z188 u76 76)⟩,⟨Z1071,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1071,Z1071⟩,⟨Z2065,(R (R Z5611 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u49 Z2917 49),Z6600,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4006,(R Z7426 u92 92),(R u1 Z426 1)⟩,⟨Z1301,Z5080,Z1301,Z1301⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5980,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u127 Z3153 127),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4325,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u79 Z646 79)⟩,⟨Z1509,(R Z5234 u90 90),Z1509,Z1509⟩,⟨(R u113 Z2536 113),Z6143,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4587 u36 36) u100 100),Z7767,(R u79 Z788 79)⟩,⟨(R Z1786 u36 36),Z5412,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,(R (R Z7094 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37182 ok37182)
