import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s33729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 765693305882492948) (lf 57349)) (node (lf 88255274378863047984037892) (lf 7895909104260166680592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 102258876825644) (lf 5973286983) (lf 5973286983)) (node (lf 7315742763) (lf 990882084351082532) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 3449251) (lf 9002812838871671652388) (lf 900799099506311300)) (node (lf 1425552) (lf 100059182366744) (lf 1425552) (lf 1425552)) (node (lf 62127843434569) (lf 1135030263480287284) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105585) (lf 105015709139000) (lf 2105585) (lf 2105585))) (node (node (lf 12013756563) (lf 95668450738216) (lf 8707773021182350671910) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 123155771621404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1008923977697640520) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 1098993770618060882) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 927843788759089210) (lf 8707773031077955321912) (lf 121506572230805)) (node (lf 68723570860085) (lf 119852807585832) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474265) (lf 1062954524547579912) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105597) (lf 801715505831755784) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1335435) (lf 3178821) (lf 9002839851673342902292) (lf 1335435)) (node (lf 100617059360903) (lf 6715425569931664982032) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435877294091) (lf 1080973869248479276) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930637) (lf 1004418176765280294) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758505099) (lf 89619861864464) (lf 9002857874867945439268) (lf 13758505099)) (node (lf 102816619585683) (lf 1080962874132037656) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361377491) (lf 123157785083962) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 1004418178241675324) (lf 2007157) (lf 2007157))) (node (node (lf 98966046916740) (lf 119859854393384) (lf 8707691958588081111082) (lf 98966046916740)) (node (lf 101717107859607) (lf 1008901984511967260) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 1080987069562355788) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 1099008064269221996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 131952334995520) (lf 891816085681651772) (lf 270351)) (node (lf 95509714816837451367415836) (lf 100059853537320) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990885) (lf 1004403881905946644) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 7748479262460251439112) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3490127) (lf 1062930883168305172) (lf 1351813)) (node (lf 58827026571307) (lf 8043699229632225706000) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058123378647646346) (lf 1135039055815114796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135039063399416036) (lf 909832139498405930) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956875) (lf 13086752792) (lf 1098968476817162276) (lf 9731956875)) (node (lf 64324987412517) (lf 918844280247222296) (lf 64324987412517) (lf 64324987412517)) (node (lf 679957) (lf 927851479636181056) (lf 679957) (lf 679957)) (node (lf 2023639) (lf 990900776048754758) (lf 2023639) (lf 2023639))) (node (node (lf 48929945329673) (lf 113262784528428) (lf 1098971775352045610) (lf 48929945329673)) (node (lf 31339772715033) (lf 1080949679992602652) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369947) (lf 1080987070501879898) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 9002677715489687502856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826971) (lf 1080976071694614604) (lf 9003002003250161090620) (lf 1826971)) (node (lf 1564855) (lf 927851479636181032) (lf 1564855) (lf 1564855)) (node (lf 893029) (lf 972858889748545556) (lf 893029) (lf 893029)) (node (lf 3490077) (lf 972852292208951304) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3318163) (lf 7305658340891777351716) (lf 1122313)) (node (lf 1351139265865949226) (lf 900805692213133336) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 129757137707210) (lf 9297996781644673400884) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040911023) (lf 1004406082942500914) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 89620667007004) (lf 8707628905994274553894) (lf 9731956873)) (node (lf 134702591025331) (lf 1080977167783411736) (lf 134702591025331) (lf 134702591025331)) (node (lf 103366625961301253300994070) (lf 1080981565829988416) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007225) (lf 1098989367538212938) (lf 2007225) (lf 2007225))) (node (node (lf 12550643867) (lf 1080959579020197934) (lf 9003001997752602951730) (lf 12550643867)) (node (lf 138001394393243) (lf 8855364982673246896156) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890863261) (lf 860278797419986952) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105583) (lf 7305658325498614562824) (lf 2105583) (lf 2105583))) (node (node (lf 15100813457) (lf 131956429316208) (lf 1098997064119550032) (lf 15100813457)) (node (lf 12027736546106405347334) (lf 900815587817930796) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892519) (lf 1004400584444756004) (lf 1892519) (lf 1892519)) (node (lf 3162411) (lf 7305649324896429572116) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 6936777493816350752788) (lf 155659)) (node (lf 125356406513826) (lf 79167790317584) (lf 125356406513826) (lf 125356406513826)) (node (lf 48933166964745) (lf 123157785034796) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 1098983323445657636) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3391869) (lf 828752496758816804) (lf 1138699)) (node (lf 16107552912) (lf 112155286667288) (lf 16107552912) (lf 16107552912)) (node (lf 44535388905489) (lf 900819985864589366) (lf 44535388905489) (lf 44535388905489)) (node (lf 8255332403) (lf 972878680957845560) (lf 8255332403) (lf 8255332403))) (node (node (lf 29138736029715) (lf 102265520603176) (lf 1098969576328790054) (lf 29138736029715)) (node (lf 9002857884217955877012) (lf 810733698323677212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 1080987069293920328) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 990910671653404760) (lf 2072701) (lf 2072701))) (node (node (lf 10805813397) (lf 1135009371618508858) (lf 990893079265935416) (lf 10805813397)) (node (lf 35738221977645) (lf 900815587817930792) (lf 35738221977645) (lf 35738221977645)) (node (lf 9445746397716005191840) (lf 860277698713649172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105569) (lf 6936804508817045258248) (lf 2105569) (lf 2105569)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7748479269057321205780) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 837748699823554576) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328519691929477130) (lf 1080976068271767596) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 110016824881924623630630956) (lf 990896932522786854) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13758603409) (lf 123156242235408) (lf 8707755005684329529380) (lf 13758603409)) (node (lf 8929043885775664726162) (lf 918834384642424856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970954113218) (lf 1008916280176607290) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980549875) (lf 990895278490615868) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691192343) (lf 131954482479144) (lf 846770193803214890) (lf 3691192343)) (node (lf 135801968320663) (lf 8855247889082935050268) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 8855401038958056620110) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067049149) (lf 6124985639985762959368) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778267) (lf 918844286085726280) (lf 7748542341442337062972) (lf 778267)) (node (lf 139100905971869) (lf 1080963973643681832) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990887) (lf 891817739512496148) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 9002857859474782650376) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 8707809040083765051412) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 1008919575892967440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132727140427) (lf 9297996778346138517550) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135039063399366860) (lf 972882534281707562) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745222795) (lf 113260637044760) (lf 8117540260117842952228) (lf 11745222795)) (node (lf 64325524332597) (lf 123158724673560) (lf 64325524332597) (lf 64325524332597)) (node (lf 6241853461) (lf 1135017065582231616) (lf 6241853461) (lf 6241853461)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 15033720876) (lf 828760193340211250) (lf 48932092846089)) (node (lf 35737953443865) (lf 7896107269240841109532) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605853) (lf 105015977697340) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 6789140484234552836104) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 123159128072270) (lf 990900775847329862) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 123158993141800) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 827429) (lf 1004423673115541524) (lf 827429) (lf 827429)) (node (lf 3490079) (lf 8117513223126915891208) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666164741) (lf 3178861) (lf 8707610890496253411364) (lf 22541666164741)) (node (lf 61026049810471) (lf 1080949679992307736) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 123157382430772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946257) (lf 1004418177570586674) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805715081) (lf 89620667170844) (lf 828753596270444582) (lf 10805715081)) (node (lf 134702322573477) (lf 1135024762163740696) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 138553498501184) (lf 135804250415315) (lf 135804250415315)) (node (lf 1777849) (lf 122610042732624) (lf 1777849) (lf 1777849))) (node (node (lf 12550627467) (lf 123157383241780) (lf 846777890384609336) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1008926173768138780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008927827197264028) (lf 1004403881100640264) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056431) (lf 8117315064743311228936) (lf 2056431) (lf 2056431))) (node (node (lf 319523) (lf 79167790186512) (lf 8117540285406610391122) (lf 319523)) (node (lf 113812943986823) (lf 98960341893164) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 846766896274964516) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 7969732111551181389844) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 6936804515414115024916) (lf 1204357)) (node (lf 1368103) (lf 123154966315024) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 112155286831148) (lf 48933703852041) (lf 48933703852041)) (node (lf 16846250187) (lf 860285396503117862) (lf 16846250187) (lf 16846250187))) (node (node (lf 1269899) (lf 3383707) (lf 8707691955289546227748) (lf 1269899)) (node (lf 92484965266054652776169490) (lf 138546786959384) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12396576851988690042896) (lf 1135007169977516086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662547) (lf 1062954527768805432) (lf 16443662547) (lf 16443662547))) (node (node (lf 3556974613) (lf 109962102112296) (lf 9003001991155533185062) (lf 3556974613)) (node (lf 30239992635415) (lf 900805692213264412) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 1008919579919499340) (lf 15101272265) (lf 15101272265)) (node (lf 68727329366109) (lf 1098997069152944216) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832378013) (lf 113260637044800) (lf 8117513249515194957880) (lf 14832378013)) (node (lf 68723839311917) (lf 900818886352863272) (lf 68723839311917) (lf 68723839311917)) (node (lf 876645) (lf 1004393986301149204) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 7748461248061741924360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 73733) (lf 3227975) (lf 891794095449096212) (lf 73733)) (node (lf 31338833174565) (lf 981863889644290064) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813212455051) (lf 981902372551442476) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016824881924623227781164) (lf 1098983323579875366) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 112159850840196) (lf 10939072536) (lf 7969903257133114802212) (lf 112159850840196)) (node (lf 33538930286643) (lf 963872580610506776) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 9298077849736501100602) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 1098983325056270396) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 100066497314860) (lf 891806190077001770) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 7379535384781250838556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407790235) (lf 1080987069696573518) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653501) (lf 6936642379230459625480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319067) (lf 981894683016511560) (lf 990895278289190972) (lf 1319067)) (node (lf 138551150198940) (lf 123157785034792) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 909808494965243924) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 8117459179931387346952) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 9002983966861419020308) (lf 11208302727)) (node (lf 1053937981793255562) (lf 1008926172962832400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241787981) (lf 1008923975952810030) (lf 6241787981) (lf 6241787981)) (node (lf 7449731119) (lf 1004423674591936554) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 119857706909720) (lf 9003001990056021557284) (lf 13892968591)) (node (lf 33538661720085) (lf 963882476215304216) (lf 33538661720085) (lf 33538661720085)) (node (lf 958557) (lf 1080976068271767616) (lf 958557) (lf 958557)) (node (lf 16577896665) (lf 972888583004946506) (lf 16577896665) (lf 16577896665))) (node (node (lf 84628054252200188107210760) (lf 810743601377476654) (lf 8707709977384637136946) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 7600977378459460927516) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492372788972978204) (lf 120959097626716) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007735) (lf 738665111048454152) (lf 1007735) (lf 1007735))) (node (node (lf 2214830105) (lf 123159664943190) (lf 972888576092667978) (lf 2214830105)) (node (lf 1663171) (lf 981902372551442472) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1098983322371915796) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 8707836055084459556872) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 765702101975515172) (lf 40134926082057)) (node (lf 11745452175) (lf 4295295000) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 7600977391653600460852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242064) (lf 990896933328093234) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3422773267) (lf 927831143905607708) (lf 8707691956389057855526) (lf 3422773267)) (node (lf 134702859493557) (lf 138553498501144) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 8043699260418551283784) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 972892981051457618) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 900827140072210486) (lf 8707709980683172020280) (lf 1286173)) (node (lf 9224227823600260169882) (lf 98959536521256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 122604673957896) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 6936741458422261956616) (lf 2023647) (lf 2023647))) (node (node (lf 1368227) (lf 981863889643962384) (lf 9003074072938827055186) (lf 1368227)) (node (lf 118211393151111) (lf 963869282075574316) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892553) (lf 90166329475108) (lf 1892553) (lf 1892553)) (node (lf 3408175) (lf 6789149498030877360148) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 7748461254658811691028) (lf 1204359)) (node (lf 56628540203047) (lf 900799095143497744) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270217) (lf 138546787123244) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 891817740720455718) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 107212047581200) (lf 846766895268331556) (lf 11476885643)) (node (lf 102816619602099) (lf 900818886352863256) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 1008926175512969270) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 105015977574460) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516339626117) (lf 113260637044776) (lf 7305739408983605051434) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 981870486713892892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 8855401037858544992332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419804) (lf 1062972122370768988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730837) (lf 119857706909760) (lf 9002983986652628320312) (lf 121508719730837)) (node (lf 68723570810909) (lf 981883680853491752) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 860285395295158292) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 9002839845076273135624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3293515) (lf 9002920916466635718676) (lf 1122437)) (node (lf 1333096278779019300) (lf 8043681215233716191248) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 129207314768011) (lf 123159932780588) (lf 129207314768011) (lf 129207314768011)) (node (lf 132507057823949) (lf 860288695306485802) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 95668450738200) (lf 945846087204864036) (lf 1171471)) (node (lf 33538661834789) (lf 117653516058648) (lf 33538661834789) (lf 33538661834789)) (node (lf 761939) (lf 8855419042361449857082) (lf 761939) (lf 761939)) (node (lf 7986798679) (lf 945864779774967878) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 109962102112300) (lf 8707773023381373927466) (lf 963870385950048390)) (node (lf 31339772813353) (lf 9297996768450533867548) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029609626) (lf 9298140915524447191126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 7748299118475156291592) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826977) (lf 1135017070347386952) (lf 9002956967253887303740) (lf 1826977)) (node (lf 516155) (lf 15032909864) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 945860935041040404) (lf 1597603) (lf 1597603)) (node (lf 3490073) (lf 7969903241739952013320) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 6272640672762163413028) (lf 11208417415)) (node (lf 59926403964965) (lf 1135030261064368144) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629963) (lf 7379517383576880857140) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194287) (lf 1098971775352168490) (lf 16175194287) (lf 16175194287))) (node (node (lf 1225023081257508878) (lf 131954482479128) (lf 7305676356389798494246) (lf 1225023081257508878)) (node (lf 93091568025198314593337364) (lf 1135019264605519896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 123159127375936) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 1004423676739420234) (lf 2105589) (lf 2105589))) (node (node (lf 3959644171) (lf 900827139535339566) (lf 1098976173398556722) (lf 3959644171)) (node (lf 103916399648923) (lf 9298077833243826683932) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 1004384089891045384) (lf 139103053766861) (lf 139103053766861)) (node (lf 909407) (lf 9002749773083725561864) (lf 909407) (lf 909407))) (node (node (lf 4362346521) (lf 123159933378650) (lf 1062964968028782672) (lf 4362346521)) (node (lf 1630279) (lf 1080983764853276712) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1004393987374891044) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 6125057704176870785044) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3539313) (lf 6789203550022498926628) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 15032713240) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 8043744285419708792884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 1098983324385181746) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 1080953531236483100) (lf 8707709970787567370278) (lf 12013707411)) (node (lf 103915996881045) (lf 85766202261532) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 8043708267617806041160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 990907373118521426) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020038606868) (lf 1135007172595253302) (lf 8707755016679445807160) (lf 10478164998020038606868)) (node (lf 35738222026781) (lf 109955994976296) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 972852292678778888) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 7969759126551875895304) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 29140078370853) (lf 6862891436130552741904) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 837769590141796396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974473) (lf 972882533879054372) (lf 1974473) (lf 1974473)) (node (lf 3162419) (lf 8707610881700160389140) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 8117333085738890510356) (lf 90117)) (node (lf 88255274414891845003001860) (lf 8043483056850111528976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528713) (lf 900822184887795756) (lf 4899528713) (lf 4899528713)) (node (lf 7181262891) (lf 1004423674189283364) (lf 7181262891) (lf 7181262891))) (node (node (lf 109960357789828) (lf 3187075) (lf 6936804524210208047140) (lf 109960357789828)) (node (lf 1966254) (lf 102258474057752) (lf 1966254) (lf 1966254)) (node (lf 44535523123217) (lf 837769590544482358) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 945860937456959544) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 107214061027368) (lf 945847186716491814) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1080949679992406044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401673) (lf 9298122893429356281928) (lf 5973401673) (lf 5973401673)) (node (lf 16846250171) (lf 1098993765584724050) (lf 16846250171) (lf 16846250171))) (node (node (lf 12684861595) (lf 981886984287633466) (lf 9002920936257845018680) (lf 12684861595)) (node (lf 33539064438813) (lf 15032746024) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961569) (lf 1062924286098661384) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050865) (lf 7969795155348894924808) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3195205) (lf 7305757411287486660628) (lf 1597579)) (node (lf 127005875364007) (lf 810727102059282448) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063703115) (lf 1135017065582231596) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 68727060930605) (lf 972882534013272102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758603403) (lf 107212047908880) (lf 891802891542118436) (lf 13758603403)) (node (lf 133603213631667) (lf 1135006070465789976) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953375891) (lf 1080966172667019322) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389566565) (lf 972882535489667132) (lf 8389566565) (lf 8389566565))) (node (node (lf 810733704834072708) (lf 15033720872) (lf 9002839863767970807850) (lf 810733704834072708)) (node (lf 135802102669479) (lf 6862999529118679597084) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 1135030265090900044) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 1099008059235991647) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 131954482479168) (lf 7969885255928744820796) (lf 778273)) (node (lf 103916399665309) (lf 900819985864507432) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876163) (lf 860290892853379092) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 7969840191345168711688) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 1098959680724140052) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1008918476381323280) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 6715425586424339398702) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218402152652) (lf 105014769614890) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956871) (lf 109964249595928) (lf 7969939285930133831716) (lf 9731956871)) (node (lf 64324987412501) (lf 927851479636181016) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852417045) (lf 963880277192015936) (lf 7852417045) (lf 7852417045)) (node (lf 2023607) (lf 1004423676470984774) (lf 2023607) (lf 2023607))) (node (node (lf 48932092846101) (lf 117658683621420) (lf 8707836073776157229098) (lf 48932092846101)) (node (lf 35737953542185) (lf 1134992876326354972) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869853) (lf 1135030266030424154) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 6125057697579801018376) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237135) (lf 1135019267223158860) (lf 7748542346939895201862) (lf 1237135)) (node (lf 1564847) (lf 123158724673576) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1004421474092253204) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 990866690986868744) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 747687703466000420) (lf 13745036271623)) (node (lf 1351139265865949220) (lf 918820090991050776) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1695823) (lf 900818886352961588) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1004411580500721714) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715081) (lf 783715955829489692) (lf 9002776811174164250662) (lf 10805715081)) (node (lf 103915996995733) (lf 981902372551442456) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 123159932780608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443449529) (lf 1099000918181838922) (lf 16443449529) (lf 16443449529))) (node (node (lf 14698127515) (lf 1135002774548742190) (lf 9003074055346641010738) (lf 14698127515)) (node (lf 102816351084699) (lf 8043744272225569259548) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 747672311309844488) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 7453232278088559411208) (lf 2105567) (lf 2105567))) (node (node (lf 123156108116112) (lf 138553498820732) (lf 1062970465587003472) (lf 123156108116112)) (node (lf 12027736550504451858438) (lf 123156979630124) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911047) (lf 860288694903832612) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 7453223277486374420500) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 9518673074317735018500) (lf 3473723) (lf 7748434233061047418900) (lf 9518673074317735018500)) (node (lf 125355399856260) (lf 810727101253877776) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973352521) (lf 1080966172666970156) (lf 5973352521) (lf 5973352521)) (node (lf 15906726059) (lf 1098968476817285156) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885902347) (lf 3416479) (lf 7748461263454904713252) (lf 2885902347)) (node (lf 1966224) (lf 117653515894808) (lf 1966224) (lf 1966224)) (node (lf 62127843418129) (lf 918834384642506806) (lf 62127843418129) (lf 62127843418129)) (node (lf 7718199347) (lf 1004421476508172344) (lf 7718199347) (lf 7718199347))) (node (node (lf 3556941843) (lf 107214866432040) (lf 9002956955159259398182) (lf 3556941843)) (node (lf 9002857885867424645268) (lf 819740897712635932) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 1135030264822464584) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727732084845) (lf 1004423677678944344) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638229) (lf 109964249595968) (lf 1062950674377605176) (lf 103914654638229)) (node (lf 35738221977629) (lf 819754091852234792) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564941984) (lf 738671709124853780) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 7305739390291907379208) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3342661) (lf 7969840197942238478356) (lf 1089541)) (node (lf 1035923583015338118) (lf 1008908580776525840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519692063694858) (lf 1135019264605519916) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 110016382146554406048989228) (lf 1004423674323501094) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758603397) (lf 1080971122617221136) (lf 9002902910864219226148) (lf 13758603397)) (node (lf 8929061900174174208146) (lf 123157516566552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 981902380672499858) (lf 8855337977568157040698) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662517) (lf 1004423675799896124) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838675991) (lf 138549404860456) (lf 7969840210036866383914) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 9297969746852769595420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 9298122896727891165262) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 6272559592575707807752) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778263) (lf 927851487487967304) (lf 8117477222917199183932) (lf 778263)) (node (lf 103916332548252) (lf 1135007169977434152) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892547) (lf 891794096455729172) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 891787498379329544) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 9002956945263654748180) (lf 4765048839)) (node (lf 129205167055019) (lf 8043744265628499492880) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162635) (lf 7527172397661583638574) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 972870984376451114) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 113262784528408) (lf 8707836070477622345764) (lf 13892706443)) (node (lf 31339638464533) (lf 1080973869248479256) (lf 31339638464533) (lf 31339638464533)) (node (lf 958553) (lf 927853678659469376) (lf 958553) (lf 958553)) (node (lf 16577781943) (lf 122609103142986) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 15033983020) (lf 7969822200036403380274) (lf 84626873552489231146975240)) (node (lf 12416639157) (lf 1008916278163341340) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 115461539487826) (lf 8389369933) (lf 8389369933)) (node (lf 1056887) (lf 6936714436824497684488) (lf 1056887) (lf 1056887))) (node (node (lf 1826959) (lf 123159128334414) (lf 1062958370958999622) (lf 1826959)) (node (lf 11806492703664705601568) (lf 1080976068271767592) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941733) (lf 1062954525352886292) (lf 1941733) (lf 1941733)) (node (lf 3178789) (lf 8707809033486695284744) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 9002758795676143108132) (lf 22541666230281)) (node (lf 11142328850567594852366) (lf 2953117720) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717255) (lf 1135006070465888308) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186193) (lf 972882534818578482) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1812111379) (lf 107212853215260) (lf 7748461264554416341030) (lf 1812111379)) (node (lf 134702322573461) (lf 123159932780568) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 1135039055815114816) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760913395896) (lf 122610311200848) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14698111115) (lf 1080971125033140276) (lf 7748479288848530505784) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 1080987066341130268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520860) (lf 860290892048072712) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 8707610875103090622472) (lf 2056415) (lf 2056415))) (node (node (lf 352291) (lf 810727101253746704) (lf 8707836095766389784658) (lf 352291)) (node (lf 127008023060679) (lf 900818886352863276) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1004406082002976804) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 8117306064141126238228) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 7305739396888977145876) (lf 1335429)) (node (lf 30239724216359) (lf 810727101253910544) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 117653516058668) (lf 14564270279) (lf 14564270279)) (node (lf 16846250155) (lf 860288695038050342) (lf 16846250155) (lf 16846250155))) (node (node (lf 1400971) (lf 3408255) (lf 9002839860469435924516) (lf 1400971)) (node (lf 92487031319406406334308386) (lf 123156979630104) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 101553901283135817486237712) (lf 7896107283534492270646) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443662515) (lf 1098979471933562936) (lf 16443662515) (lf 16443662515))) (node (node (lf 3557007381) (lf 109964249595944) (lf 6936777505910978658346) (lf 3557007381)) (node (lf 65424633258023) (lf 918820090991181852) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159866687688) (lf 9298086866831360507980) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329366077) (lf 1098997064119607384) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719763613) (lf 113262784528448) (lf 9002956965054864048184) (lf 121508719763613)) (node (lf 68723839311901) (lf 918833285130780712) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 860280997248581652) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7969822176946659196936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 7748524305053594992660) (lf 2483200005)) (node (lf 22542605918217) (lf 123154966511632) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 123159664312364) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091627) (lf 1098969576328912934) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112160656195722) (lf 13086556184) (lf 8117477209723059650596) (lf 112160656195722)) (node (lf 31339638579237) (lf 123157785034776) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241853523) (lf 1008919578711539770) (lf 6241853523) (lf 6241853523)) (node (lf 16443547829) (lf 1098981670956818492) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 102265520603180) (lf 7748524317148222898218) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 7527109337371195686940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1135030265225117774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 7305577260705321746440) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319063) (lf 123158725419080) (lf 1062952873400860732) (lf 1319063)) (node (lf 138551150149788) (lf 1135009369000722472) (lf 138551150149788) (lf 138551150149788)) (node (lf 1925283) (lf 1004413777510744084) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 8707754990291166740488) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 8707854076080038838292) (lf 13355786375)) (node (lf 1053944578863022218) (lf 8855419019271705673744) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315529805) (lf 1008926174976098350) (lf 7315529805) (lf 7315529805)) (node (lf 16175194347) (lf 1062954526829281322) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 119859854393368) (lf 9003074047650059616292) (lf 1187857)) (node (lf 64325524299813) (lf 981896874993221656) (lf 64325524299813) (lf 64325524299813)) (node (lf 761877) (lf 1135019264605519936) (lf 761877) (lf 761877)) (node (lf 16577896633) (lf 972888576562495562) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269787) (lf 837765199141748782) (lf 9002857882564526833714) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 7896125283639350624284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977997) (lf 134153237332063) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 7969732104954111623176) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 123159665205334) (lf 990902974870585418) (lf 2214830097)) (node (lf 1728707) (lf 123159664312360) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1098959680724262932) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 9002983960264349253640) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 7969759141945038684196) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 109955994943512) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 7896125296833490157620) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723024) (lf 1004423675128807474) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 9002839861568947552294) (lf 5570453523)) (node (lf 101716973625493) (lf 1135039055815114776) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1008918480139419720) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 972892974609006674) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164982626875818004) (lf 981884785264377910) (lf 9002857885863061717048) (lf 10478164982626875818004)) (node (lf 1548349) (lf 100059182366760) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 945860934235734024) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 7305676339897124077576) (lf 2023615) (lf 2023615))) (node (node (lf 1400995) (lf 123154966183952) (lf 9003002018643323879512) (lf 1400995)) (node (lf 8486466157489772093634) (lf 123157382332460) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974501) (lf 945860936114782244) (lf 1974501) (lf 1974501)) (node (lf 3440943) (lf 6936723450620822208532) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 7969822183543728963604) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 123154966347792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760746303624) (lf 918844280247222316) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129722712109) (lf 909832139229970470) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624369291) (lf 734172510832263184) (lf 7969840206738331500580) (lf 13624369291)) (node (lf 100617462112403) (lf 918833285130780696) (lf 100617462112403) (lf 100617462112403)) (node (lf 6107619411) (lf 900822184887844922) (lf 6107619411) (lf 6107619411)) (node (lf 16846315699) (lf 122608163618876) (lf 16846315699) (lf 16846315699))) (node (node (lf 810733704834072708) (lf 113262784528424) (lf 828755795293700138) (lf 810733704834072708)) (node (lf 101717107957927) (lf 123155771654172) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 9298122895628379537484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 1098999268176199772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832607389) (lf 119859854393408) (lf 8707854095871248138296) (lf 14832607389)) (node (lf 68723570745373) (lf 123157382332456) (lf 68723570745373) (lf 68723570745373)) (node (lf 13060808272824844976162) (lf 1004400583371014164) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3326211) (lf 7305757404690416893960) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 945837291111841812) (lf 10000343173)) (node (lf 1333096278779019272) (lf 1008916277358034960) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8634058124478226456770) (lf 1080983764853276716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091597) (lf 860290894329774122) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154255887) (lf 100066497314840) (lf 972867685371740196) (lf 3154255887)) (node (lf 33538661834773) (lf 15032909848) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852499027) (lf 1080987068354396218) (lf 7852499027) (lf 7852499027)) (node (lf 7986667575) (lf 1004418178912763974) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 109964249595948) (lf 972870983906623530) (lf 13745439023113)) (node (lf 31339772813337) (lf 900805692213428252) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 1080987070233444438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 7969660047360073564168) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269911) (lf 963882481382768716) (lf 8707836083671761879100) (lf 1269911)) (node (lf 516151) (lf 131948912050216) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 945837291984273428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 8707773004689676255240) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 6567788577942053109796) (lf 13355901063)) (node (lf 59927477723179) (lf 85764591550488) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832738507) (lf 7896026217641687826484) (lf 14832738507) (lf 14832738507)) (node (lf 16040943823) (lf 1099000916034355242) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728584) (lf 138549404860440) (lf 7453250308979743342630) (lf 10035389081661512728584)) (node (lf 93091568025198314593222676) (lf 963883575726948376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 1080977167783411776) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248985305) (lf 1062960575552520266) (lf 17248985305) (lf 17248985305))) (node (node (lf 6107389979) (lf 918829992434565166) (lf 9002956961756329164850) (lf 6107389979)) (node (lf 138001394393267) (lf 7896134290838605381660) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 860277697908342792) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 6272640657369000624136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 1080983768276009050) (lf 1098993765584617552) (lf 4362346513)) (node (lf 47834058006599) (lf 131956428636200) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958119) (lf 860280998322323492) (lf 1958119) (lf 1958119)) (node (lf 3375401) (lf 6567779561946705330196) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 6936777502612443775012) (lf 110510650499207)) (node (lf 131403384938639) (lf 131948911853592) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 1008923976355463220) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974511) (lf 1099000916571226162) (lf 1974511) (lf 1974511))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 891803991053746214) (lf 14161191059)) (node (lf 134702859460773) (lf 900805692213231644) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 1008919579651063880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 1004423677276291154) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164998020239958036) (lf 102265520652346) (lf 9002902921859335503928) (lf 10478164998020239958036)) (node (lf 68723839311931) (lf 112155286667304) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 1004421473286946824) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 8707628889501600137224) (lf 8658067569) (lf 8658067569))) (node (node (lf 55528357437477) (lf 702640711002193936) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 100059853537324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131956832239816) (lf 972867685841567780) (lf 131956832239816) (lf 131956832239816)) (node (lf 3227955) (lf 9002758786880050085908) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 9002776801278559600660) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1008892088101863440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 918836583665713196) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 1062954526426628132) (lf 16040960235) (lf 16040960235))) (node (node (lf 109960827576454) (lf 3219847) (lf 7305739405685070168100) (lf 109960827576454)) (node (lf 16107552912) (lf 4295327768) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434513) (lf 1008908583326662710) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 1004418177973239864) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 107214463729704) (lf 972868784883367974) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 1134992876326158364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401625) (lf 1008926176720928840) (lf 5973401625) (lf 5973401625)) (node (lf 16846119099) (lf 1099000918718709842) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345243) (lf 123157785894970) (lf 945857082321141816) (lf 14832345243)) (node (lf 68723570860077) (lf 131948911886376) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942040) (lf 1098953083654496264) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050849) (lf 8707664918298619166728) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3227973) (lf 7453331363877431509012) (lf 1335443)) (node (lf 127005338427527) (lf 7379508356586416799760) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175256455500821782538) (lf 927853678659469356) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129722466349) (lf 972868785353195558) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10537279621) (lf 900827137522073616) (lf 7748524313849688014884) (lf 10537279621)) (node (lf 6863008549520194945170) (lf 100059853537304) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605092909203) (lf 1135009369000771642) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389566517) (lf 1004421476776607804) (lf 8389566517) (lf 8389566517))) (node (node (lf 98966516703364) (lf 15033983016) (lf 7305757423382114566186) (lf 98966516703364)) (node (lf 100617327796375) (lf 810733699129049116) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 8043744299713359953998) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 1099008066416705644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 138549404860480) (lf 8707755018878469062716) (lf 221207)) (node (lf 139100906021045) (lf 918834384642424872) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876131) (lf 846758100181942292) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 8117414143935113560072) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3178833) (lf 7969939277134040809492) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 7896134284241535614992) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1679437) (lf 6862999539014284247086) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416012) (lf 945860936517435434) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11745239183) (lf 112161125400600) (lf 8117513238520078680100) (lf 11745239183)) (node (lf 33538930286629) (lf 963880277192015896) (lf 33538930286629) (lf 33538930286629)) (node (lf 761945) (lf 123158724673600) (lf 761945) (lf 761945)) (node (lf 16577880279) (lf 1062958370959122502) (lf 16577880279) (lf 16577880279))) (node (node (lf 48930482233353) (lf 117660831105068) (lf 8707854088174666743850) (lf 48930482233353)) (node (lf 35737953542169) (lf 7527172387765978988572) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605901) (lf 1135039062526099568) (lf 68725718605901) (lf 68725718605901)) (node (lf 9335178535360133824700) (lf 6272631650169745866760) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564823) (lf 963883580894396494) (lf 945864778902536262) (lf 1564823)) (node (lf 11806208975238779568160) (lf 1080973869248479272) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 958565) (lf 990896931314827284) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 1062924286098538504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666164743) (lf 3162467) (lf 7969741127546529169444) (lf 22541666164743)) (node (lf 1433647) (lf 963856087935844376) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 918833285130879028) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 1004413779524010034) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187977) (lf 819744752848519196) (lf 9002812839971183280166) (lf 1187977)) (node (lf 134702859460787) (lf 123159664312344) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038939215052822) (lf 1080983764853276736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105561) (lf 122609640030288) (lf 2105561) (lf 2105561))) (node (node (lf 12550627475) (lf 819754099167117364) (lf 7305757431078695960632) (lf 12550627475)) (node (lf 138001260109995) (lf 1008923974744850460) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053652125) (lf 860280996443275272) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105535) (lf 747672310303211528) (lf 2105535) (lf 2105535))) (node (node (lf 1335331) (lf 1135039058432458864) (lf 1098999263142838352) (lf 1335331)) (node (lf 118211393167559) (lf 819754091852234796) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 1004403882979688484) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 738671708118220820) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 7969795161945964691476) (lf 1106053)) (node (lf 1026919682161262724) (lf 819734300642836496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416009) (lf 1135009369000722476) (lf 5436416009) (lf 5436416009)) (node (lf 16040943819) (lf 1099000915631702052) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3506557) (lf 7969822192339821985828) (lf 5033517067)) (node (lf 1466419) (lf 15032746008) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 123157516648502) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 990893079467360312) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 10939269160) (lf 8707836071577133973542) (lf 29139004497941)) (node (lf 1499191) (lf 837755296490553372) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 7896134317226884448332) (lf 15101272279) (lf 15101272279)) (node (lf 68727732019261) (lf 1062968272133914712) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506840682645) (lf 112161125400640) (lf 1098979471933440056) (lf 121506840682645)) (node (lf 68723839311925) (lf 837768490630152232) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564909216) (lf 1004392886789505044) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 7453313342881852227592) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 8707709960891962720276) (lf 1409359877)) (node (lf 1035927981061849222) (lf 9297996761853464100880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 123159127375916) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824881924623630434348) (lf 1062954526560845862) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 85771571773572) (lf 1134996725959720976) (lf 909817290051633188) (lf 85771571773572)) (node (lf 8929061901273685835922) (lf 1080963973643681816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089988771729391762) (lf 9298059835337991585850) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664576181) (lf 1062954528037240892) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838921751) (lf 95668450738220) (lf 8117414162626811232298) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 6863008536317934354460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1008926177123582030) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719037) (lf 6567707497755597504520) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778255) (lf 963880284506996808) (lf 8707773033276978577468) (lf 778255)) (node (lf 138551150198964) (lf 102258876825640) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892515) (lf 1004411578487455764) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 7748524298456525225992) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 8117540251321749930004) (lf 9597689991)) (node (lf 837765199679471754) (lf 1008923973939544080) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755211) (lf 1008916279371300910) (lf 6241755211) (lf 6241755211)) (node (lf 7584211023) (lf 990896932791222314) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 117658683621400) (lf 9002983975657512042532) (lf 11745222791)) (node (lf 64325255864357) (lf 1135017065582231576) (lf 64325255864357) (lf 64325255864357)) (node (lf 729109) (lf 963882476215304256) (lf 729109) (lf 729109)) (node (lf 16577650871) (lf 945866978798223434) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054144109948558278664) (lf 131952334995500) (lf 8117396152626348228658) (lf 84628054144109948558278664)) (node (lf 12416630964) (lf 8855337961075482624028) (lf 12416630964) (lf 12416630964)) (node (lf 6241755165) (lf 118760074371160) (lf 6241755165) (lf 6241755165)) (node (lf 1056879) (lf 7305649318299359805448) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1135020366734786638) (lf 1098987168514834502) (lf 8191210140627507527822)) (node (lf 11806492703664705568800) (lf 1135019264605519912) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 1062930883168428052) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 9002956938666584981512) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 6789167521225479897124) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 98959536488472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 1008916279773954100) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723052) (lf 972875382422962226) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 7969822193439333613606) (lf 3422724115)) (node (lf 103916265447589) (lf 1080983764853276696) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 7600977402648716738632) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 129755190755408) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 837769597188259894) (lf 7969840217733447778360) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 1135030261869674524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763637916) (lf 891787499385962504) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056383) (lf 9002758780282980319240) (lf 2056383) (lf 2056383))) (node (node (lf 417827) (lf 918813493921251344) (lf 9002984000946279481426) (lf 417827)) (node (lf 118210990497927) (lf 918833285130780716) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974503) (lf 891802892548751396) (lf 1974503) (lf 1974503)) (node (lf 3457325) (lf 9002749779680795328532) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 7453313349478921994260) (lf 1597573)) (node (lf 56628003282983) (lf 837748699420786704) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125705) (lf 15032909868) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772246187) (lf 828753597277077542) (lf 15772246187) (lf 15772246187))) (node (node (lf 1663115) (lf 3506559) (lf 7305757420083579682852) (lf 1663115)) (node (lf 92487031301390908245950482) (lf 819754091852234776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716465226540220432) (lf 7896134305132256542774) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577880275) (lf 1099000916973879352) (lf 16577880275) (lf 16577880275))) (node (node (lf 83417800140907063963435012) (lf 112161125400616) (lf 9002812842170206535722) (lf 83417800140907063963435012)) (node (lf 93694038668630720082395158) (lf 927827290380140572) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 8043744298613848326220) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 1099000919121363032) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684861589) (lf 117658683621440) (lf 8117540271112959230008) (lf 12684861589)) (node (lf 33538661785629) (lf 927840484519739432) (lf 33538661785629) (lf 33538661785629)) (node (lf 876647) (lf 765693306889125908) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 8117396129536604045320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 172037) (lf 3195211) (lf 9002902902068126203924) (lf 172037)) (node (lf 31338833174537) (lf 1134986279256588304) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 1080981565829988396) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873101) (lf 1099000915765919782) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112160656146564) (lf 10939105304) (lf 8707773020082839044132) (lf 112160656146564)) (node (lf 31339638579221) (lf 109955995140120) (lf 31339638579221) (lf 31339638579221)) (node (lf 729171) (lf 8043744288718243676218) (lf 729171) (lf 729171)) (node (lf 139104664461493) (lf 1099000917242314812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642887) (lf 10939269164) (lf 8707755008982864412714) (lf 14429642887)) (node (lf 1515577) (lf 1008908581581832220) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1008926177660452950) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 7453151213295266594824) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 123158725681224) (lf 1098981670956695612) (lf 1319055)) (node (lf 1564735) (lf 109955995140136) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 105013293219860) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 9002902895471056437256) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 9003001981259928535060) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 9298140877041540218896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625501773) (lf 6863008549512073887796) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194343) (lf 1062942977796333610) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784712) (lf 15033720856) (lf 6789167522324991524902) (lf 1224996691971784712)) (node (lf 64325524299797) (lf 123158993141784) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852498965) (lf 963883575726948416) (lf 7852498965) (lf 7852498965)) (node (lf 2023641) (lf 1004421477716131914) (lf 2023641) (lf 2023641))) (node (node (lf 3959660571) (lf 95668450885678) (lf 9002920932959310135346) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 1008918477186629660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 860268901815189512) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 8117306057544056471560) (lf 1007711) (lf 1007711))) (node (node (lf 4362346525) (lf 1080981571400237142) (lf 1062960569982255178) (lf 4362346525)) (node (lf 630857) (lf 1080981565829988392) (lf 630857) (lf 630857)) (node (lf 16443547813) (lf 1099000914557960212) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 9003001974662858768392) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 8117333094534983532580) (lf 79791760533807327459983364)) (node (lf 11745419407) (lf 112155286634520) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 1008918478797242420) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200706640) (lf 1062954527366152242) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10134659219) (lf 981874339434151964) (lf 7453331373773036159014) (lf 10134659219)) (node (lf 134702591025317) (lf 85764860084252) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 8855355999663247949896) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 1004421478253002834) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 123157517459510) (lf 891813886658396216) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 102258474057768) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 945830694914506760) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 7453250292487068925960) (lf 1958111) (lf 1958111))) (node (node (lf 1466531) (lf 1134986279256260624) (lf 9003074076237361938520) (lf 1466531)) (node (lf 7896134315035445444742) (lf 1080962874132037676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112393) (lf 945846088077295652) (lf 16175112393) (lf 16175112393)) (node (lf 3457327) (lf 7748380189865518874644) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 8117396136133673811988) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1080943082922672144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 981894675969933356) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 105014501179430) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624500363) (lf 107212047712272) (lf 8117414159328276348964) (lf 13624500363)) (node (lf 133602945179827) (lf 963869282075574296) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026183699) (lf 918836583665762362) (lf 63228026183699) (lf 63228026183699)) (node (lf 16309182643) (lf 945860937725395004) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 117660831105064) (lf 7969822195638356869162) (lf 85771907383428)) (node (lf 101717107957911) (lf 1080949679992438812) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 1008926176989364300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 1098999263142862940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939732) (lf 15033720896) (lf 9003002001051137835064) (lf 8117414157133615939732)) (node (lf 95507501207548606221221916) (lf 1080962874132037672) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892581) (lf 860288693830090772) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 7453331357280361742344) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 972858889278717972) (lf 11074084997)) (node (lf 1400875) (lf 9298059812248247402512) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 131956428636204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127590605) (lf 846770194809847850) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5301739535) (lf 102265520603160) (lf 990882084149657636) (lf 5301739535)) (node (lf 64325524299827) (lf 131948912050200) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241804309) (lf 1135030263882940474) (lf 6241804309) (lf 6241804309)) (node (lf 2023667) (lf 972886377539240006) (lf 2023667) (lf 2023667))) (node (node (lf 18143619751945) (lf 112161125400620) (lf 990885382684540970) (lf 18143619751945)) (node (lf 35737953558569) (lf 918820090991345692) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 1135030265761988694) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 8117233999950018412552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 981896879892283468) (lf 9002983988851651575868) (lf 1269903)) (node (lf 516143) (lf 138546787123240) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 9002920909869565952008) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 6789149506826970382372) (lf 13356032135)) (node (lf 59927477723173) (lf 85764859985944) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480331) (lf 837768491032854580) (lf 15906480331) (lf 15906480331)) (node (lf 16040943791) (lf 1004403883919212594) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023081257508872) (lf 89620666974236) (lf 765703201487142950) (lf 1225023081257508872)) (node (lf 103916265447603) (lf 981897974504865816) (lf 103916265447603) (lf 103916265447603)) (node (lf 65426915254343) (lf 981902372551442496) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985273) (lf 1062960569982378058) (lf 17248985273) (lf 17248985273))) (node (node (lf 10537361555) (lf 981880387217866798) (lf 8117540267814424346674) (lf 10537361555)) (node (lf 103916399583387) (lf 8043708243428550230044) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 738665112055087112) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 6789149491433807593480) (lf 2105595) (lf 2105595))) (node (node (lf 10805813393) (lf 1135026963804553306) (lf 990910671452045392) (lf 10805813393)) (node (lf 12027736550504854519879) (lf 138553498501160) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 2023655) (lf 765702102982148132) (lf 2023655) (lf 2023655)) (node (lf 3424553) (lf 6789140490831622602772) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79174032212100) (lf 3309941) (lf 801730898994544676) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 138546786926616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1008926175378751540) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248952557) (lf 1004406083345154104) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013723795) (lf 10939105320) (lf 8707755006783841157158) (lf 12013723795)) (node (lf 134702859460757) (lf 918820090991149084) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 9298086864632337252424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 1062964968028889170) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361557) (lf 107214866481210) (lf 909828285167910968) (lf 10537361557)) (node (lf 33539064504365) (lf 113254932512808) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 990866691188293640) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 9002776794681489833992) (lf 8658067521) (lf 8658067521))) (node (node (lf 88253503491431971867082756) (lf 7526974222785304559632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 123157516566572) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1004421475165995044) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 6789167512429386874900) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 6789203541226405904404) (lf 90119)) (node (lf 98967120789636) (lf 9297861653864642740240) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535120453641) (lf 981886979388424236) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 1062939679261450276) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960827576452) (lf 3375485) (lf 7453313358275015016484) (lf 109960827576452)) (node (lf 16107552912) (lf 109955994976280) (lf 16107552912) (lf 16107552912)) (node (lf 62127843418185) (lf 9297996782744185028662) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852679219) (lf 972882535221231672) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 107214597963816) (lf 1062940778772955174) (lf 1220629)) (node (lf 9002839869819446395028) (lf 783712100156801052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 8855419050058031251528) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298289549712696230074) (lf 990910678095855704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730843) (lf 1080966176089964602) (lf 972878680488017976) (lf 121508719730843)) (node (lf 68723570860061) (lf 138546786959400) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764448) (lf 1099000913752653832) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105585) (lf 9002812823478508863496) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597587) (lf 3260741) (lf 846758099175309332) (lf 1597587)) (node (lf 819750800901554310) (lf 1008905282241593360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094859710474) (lf 123158993141804) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 68726792233005) (lf 1004421475300212774) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758505093) (lf 918823943845543952) (lf 7969885242734605287460) (lf 13758505093)) (node (lf 8929061901273753084066) (lf 900819985864507416) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361344659) (lf 7527172404258653405242) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936101522781798452) (lf 990896933999181884) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 131952334995496) (lf 7453331375972059414570) (lf 1237015)) (node (lf 135801968418983) (lf 1008905283046899740) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1008923978100293710) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 6051198663690790535176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221199) (lf 138551552344128) (lf 909830484191166524) (lf 221199)) (node (lf 139100906021021) (lf 123157516566568) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1004406080929234964) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 8707709954294892953608) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 8117513229723985657876) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 8043708236831480463376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448843) (lf 1008908582789791790) (lf 5436448843) (lf 5436448843)) (node (lf 1135037413930598604) (lf 1004418177033715754) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13892722831) (lf 112163272884248) (lf 9002956954059747770404) (lf 13892722831)) (node (lf 33538930286613) (lf 981894675969933336) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852499033) (lf 1080973869248479296) (lf 7852499033) (lf 7852499033)) (node (lf 16577880247) (lf 1098987168514957382) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092911641) (lf 119857706909740) (lf 6936804531906789441586) (lf 48932092911641)) (node (lf 31339638497305) (lf 7600959364060951412764) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398229021) (lf 105013293342740) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872510601273245884) (lf 6567779555349635563528) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826967) (lf 981897979403911246) (lf 972886377069412422) (lf 1826967)) (node (lf 11806492703664705601592) (lf 927853678659469352) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 990873288258060308) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 1098953083654373384) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271621) (lf 3342691) (lf 8117315080136474017828) (lf 13745036271621)) (node (lf 25841409253391) (lf 123155771523096) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 963869282075672628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 122607492530226) (lf 1974385) (lf 1974385))) (node (node (lf 1319057) (lf 837759151358033948) (lf 6936804525309719674918) (lf 1319057)) (node (lf 99517816152213) (lf 1080981565829988376) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 131956428636224) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105529) (lf 118760074313808) (lf 2105529) (lf 2105529))) (node (node (lf 14698111123) (lf 900827139937992756) (lf 7453331383668640809016) (lf 14698111123)) (node (lf 138001260109979) (lf 8855401011470265925660) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520908) (lf 860288693024784392) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056439) (lf 7969741112153366380552) (lf 2056439) (lf 2056439))) (node (node (lf 303139) (lf 79167521751056) (lf 1099008059235991632) (lf 303139)) (node (lf 127007486189767) (lf 837768490630152236) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 860290893927120932) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 7748371182666264117268) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 9002812830075578630164) (lf 1138821)) (node (lf 1026919682161262724) (lf 918813493921382416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286921) (lf 109955995140140) (lf 5973286921) (lf 5973286921)) (node (lf 16040943787) (lf 860280998456541222) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171595) (lf 3539325) (lf 8117396144929766834212) (lf 1171595)) (node (lf 32439284441139) (lf 131948911886360) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716465226540220488) (lf 1080963973643763766) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16846332147) (lf 1004423675531460664) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946361877) (lf 13086752808) (lf 9002983976757023670310) (lf 1946361877)) (node (lf 31339772796967) (lf 85766202294300) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 8043708269816829296716) (lf 14564384969) (lf 14564384969)) (node (lf 70926889492573) (lf 1062968266563772504) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12684894365) (lf 112163272884288) (lf 7969939296925250109496) (lf 12684894365)) (node (lf 35738221912093) (lf 98960341893160) (lf 35738221912093) (lf 35738221912093)) (node (lf 843877) (lf 860278798225293332) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 828737103596027912) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 9002857866071852417044) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 963849490866372624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 1080977167783411756) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824868412175078228012) (lf 1062940778773078054) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918820095555354756) (lf 89620666875928) (lf 7748542328248197529636) (lf 918820095555354756)) (node (lf 1482805) (lf 1135007169977434136) (lf 1482805) (lf 1482805)) (node (lf 1089990970752647314) (lf 7896125300132025040954) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549861) (lf 1062952873400983612) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159251) (lf 98966985670700) (lf 8707709972986590625834) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 837755296893321244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 9298140911126400680014) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224653533) (lf 6789068426640514777096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572614215221262) (lf 981894680869027912) (lf 972880879511273532) (lf 86441664369572614215221262)) (node (lf 1135011022429913244) (lf 900822184887795752) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990891) (lf 909832138022010900) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 7969885227341442498568) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 8707836061681529323540) (lf 10134560903)) (node (lf 1053944579064422562) (lf 9298122862643030704144) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315497035) (lf 1008919577906233390) (lf 7315497035) (lf 7315497035)) (node (lf 7584210991) (lf 990885382885965866) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 117660831105048) (lf 8707854084876131860516) (lf 13892706439)) (node (lf 64325255864341) (lf 927853678659469336) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852466197) (lf 123158993141824) (lf 7852466197) (lf 7852466197)) (node (lf 2023669) (lf 1004418179181199434) (lf 2023669) (lf 2023669))) (node (node (lf 84628054252200188107210772) (lf 138549404860460) (lf 9002839868166017318962) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 9298059818845317169180) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 122610311200831) (lf 8389369885) (lf 8389369885)) (node (lf 1056863) (lf 7453223270889304653832) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 981902379597906006) (lf 8707836089169320017990) (lf 1318945)) (node (lf 1630403) (lf 123159127375912) (lf 1630403) (lf 1630403)) (node (lf 1876133) (lf 1062972117538930708) (lf 1876133) (lf 1876133)) (node (lf 3227941) (lf 8117540244724680163336) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 6936741473815424745508) (lf 40134926016521)) (node (lf 11745452199) (lf 100059182333976) (lf 11745452199) (lf 11745452199)) (node (lf 131405532684431) (lf 9298059832039456702516) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662171728) (lf 1004421476105519154) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5570207763) (lf 918823944650850332) (lf 8117396146029278461990) (lf 5570207763)) (node (lf 103916265447573) (lf 131956428636184) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 7896125307828606435400) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 134155384815696) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 100066497396790) (lf 8117414170323392626744) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 95660598984744) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232406172) (lf 909801897895477256) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2023663) (lf 6789167505832317108232) (lf 2023663) (lf 2023663))) (node (node (lf 1351843) (lf 963849490866044944) (lf 9003002015344788996178) (lf 1351843)) (node (lf 127008023109831) (lf 927840484519739436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175128777) (lf 1004411579561197604) (lf 16175128777) (lf 16175128777)) (node (lf 3359023) (lf 6272640663966070390804) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 828743700665794580) (lf 1138823)) (node (lf 56628540153895) (lf 79169132527632) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512009) (lf 131948912050220) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 860290894061338662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3539327) (lf 7453331372673524531236) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 98960341893144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396716465226405969936) (lf 1008923976489680950) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577880243) (lf 1004411581171810364) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 112163272884264) (lf 6936804527508742930474) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 963856087935975452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1008923977966075980) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 1062970465587028060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832345237) (lf 117660831105088) (lf 8707836081472738623544) (lf 14832345237)) (node (lf 68723570810925) (lf 963869282075574312) (lf 68723570810925) (lf 68723570810925)) (node (lf 942183) (lf 1004396185324437524) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8707691939896383438856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 303109) (lf 3244363) (lf 7748542319452104507412) (lf 303109)) (node (lf 31338833158153) (lf 7527172381168909221904) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416439435) (lf 1135024762163740716) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639757) (lf 1004400584847409194) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112160656195716) (lf 13086588952) (lf 9002920925262728740900) (lf 112160656195716)) (node (lf 64325255864371) (lf 112155286831128) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973368853) (lf 1008923976758116410) (lf 5973368853) (lf 5973368853)) (node (lf 1135041812513980596) (lf 122608834707526) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429905047) (lf 13086752812) (lf 9002902914162754109482) (lf 14429905047)) (node (lf 35737953558581) (lf 8855274910680699322396) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 8855419057754612645974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 666607517010395144) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564833) (lf 1080973874818842696) (lf 7969939299124273365052) (lf 1564833)) (node (lf 532543) (lf 112155286831144) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 122605479264276) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 909801896888844296) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 9003074038853966594068) (lf 13355835527)) (node (lf 33538124898341) (lf 1080987065535823888) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315628109) (lf 819754092523339828) (lf 7315628109) (lf 7315628109)) (node (lf 16175194319) (lf 1098983323848310826) (lf 16175194319) (lf 16175194319))) (node (node (lf 1225023080250851336) (lf 15033983000) (lf 6936741474914936373286) (lf 1225023080250851336)) (node (lf 64324987297813) (lf 1080976068271767576) (lf 64324987297813) (lf 64324987297813)) (node (lf 958485) (lf 981897974504865856) (lf 958485) (lf 958485)) (node (lf 2023609) (lf 990902975072010314) (lf 2023609) (lf 2023609))) (node (node (lf 6107144219) (lf 107214061174830) (lf 972875381953134642) (lf 6107144219)) (node (lf 103916399648939) (lf 8855355975473992138780) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 666607518017028104) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 8707601867903835865096) (lf 974959) (lf 974959))) (node (node (lf 2214797329) (lf 1135024766928781398) (lf 972892974139195472) (lf 2214797329)) (node (lf 1459221259950292996) (lf 123159932780584) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1892455) (lf 860278799299035172) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 9003074032256896827400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 8707628904894762926116) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 117653515862040) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 1008919578308886580) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194349) (lf 1062972119552196658) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 123156242333724) (lf 846767994779959334) (lf 10403094675)) (node (lf 134702591025301) (lf 810733698323644444) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 7896134315027861192776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 990907379560972370) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164998020239958042) (lf 123158390030390) (lf 7969885253729721565240) (lf 10478164998020239958042)) (node (lf 35738222026797) (lf 4295327784) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 1004418174752014344) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 765686708812726280) (lf 1958079) (lf 1958079))) (node (node (lf 1351717) (lf 702640709660016656) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1135006070465789996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876169) (lf 1004418176631062564) (lf 1876169) (lf 1876169)) (node (lf 3506479) (lf 7969741118750436147220) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 8707691946493453205524) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1134986279256424464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 123158724673580) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722662957) (lf 945860936248999974) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10537279627) (lf 837759150552727568) (lf 8707709969688055742500) (lf 10537279627)) (node (lf 133603213615283) (lf 123157382332440) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668972421138) (lf 963872580610555962) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 9224480056519836713138) (lf 945859282216828988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966516703378) (lf 119857706909736) (lf 8117396148228301717546) (lf 98966516703378)) (node (lf 135802102669491) (lf 1134992876326191132) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 8855419052257054507084) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672121417788) (lf 1099000919389798492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 15033983040) (lf 9003074058645175894072) (lf 270363)) (node (lf 95509714830349899919687724) (lf 1135006070465789992) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1925349) (lf 828743701672427540) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 846751502105542664) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3457359) (lf 990873288056635412) (lf 1220741)) (node (lf 32438747504683) (lf 7896125277042280857616) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 138553498501164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368016167116) (lf 891817740988891178) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301985295) (lf 10939269144) (lf 1062939679261327396) (lf 5301985295)) (node (lf 29140480991253) (lf 138546787123224) (lf 29140480991253) (lf 29140480991253)) (node (lf 958547) (lf 918844280247222336) (lf 958547) (lf 958547)) (node (lf 2023655) (lf 1004421477447696454) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 113260637044780) (lf 1062942977796210730) (lf 31337759285257)) (node (lf 35737953558553) (lf 123155771818012) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869901) (lf 9298239994716249522262) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345131196) (lf 8707529810309797806088) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564827) (lf 123158993854540) (lf 8707854098070271393852) (lf 1564827)) (node (lf 1564859) (lf 918844280247222312) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 972882532805312532) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 945830694042075144) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 6936723459416915230756) (lf 7305658333200028598407)) (node (lf 11068532865973856059428) (lf 85766202163224) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906611405) (lf 1008908583192444980) (lf 15906611405) (lf 15906611405)) (node (lf 16040911055) (lf 860290894866645042) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187983) (lf 85764860043292) (lf 7969759143044550311974) (lf 1187983)) (node (lf 101716973740181) (lf 123159127375896) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 123159664312384) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007257) (lf 1098989372571549770) (lf 2007257) (lf 2007257))) (node (node (lf 10537361547) (lf 123156980588590) (lf 9002983983354093436978) (lf 10537361547)) (node (lf 138001394393259) (lf 1008919576698273820) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218701) (lf 1004392885984198664) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105591) (lf 6936723444023752441864) (lf 2105591) (lf 2105591))) (node (node (lf 15100813469) (lf 131956429054064) (lf 1062968266563715152) (lf 15100813469)) (node (lf 12027664488512367419398) (lf 1135039055815114792) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1892551) (lf 860285396368900132) (lf 1892551) (lf 1892551)) (node (lf 3506473) (lf 6936714443421567451156) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900799099506311300) (lf 3252619) (lf 7969795170742057713700) (lf 900799099506311300)) (node (lf 16174669969) (lf 98959536521240) (lf 16174669969) (lf 16174669969)) (node (lf 44535523155985) (lf 1080987067951743028) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974509) (lf 909832140437930040) (lf 1974509) (lf 1974509))) (node (node (lf 14161207443) (lf 13086588968) (lf 909818389563260966) (lf 14161207443)) (node (lf 134702322458773) (lf 981870486713860124) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 8043744296414825070664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 1062972121699680338) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 918836589504331834) (lf 7969903268128231079992) (lf 103914386186389)) (node (lf 33539064504349) (lf 117653515894824) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1004423672310235144) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 6936777487219280986120) (lf 8657969217) (lf 8657969217))) (node (node (lf 88255274414894044227608610) (lf 7600761199080276983824) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5436416071) (lf 1080963973643681836) (lf 5436416071) (lf 5436416071)) (node (lf 7315742795) (lf 990896932388569124) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 6936741465019331723284) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p33729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2975c26f049d4ba613b867b05054b9e82a84c123dd4b963af87670e7912b634e84aca5c715f436483eb09f9442e7fd84c1221512b608284aca5c31e0c91792cb0b754b7e1e886150b754b7601f8086a5b716ac00e822c86db0efc1b652d981f612ba96bc015003a01f296ac03b023a4b4e00c807ca5a31d843028742a59f014411652cd8af615f425452cb8bd217943bc429583da0a52964c3d301f612b2963c6fb06d94b169628fe709723faa962c4d309824312917c783245d4b0e1e984aca5832a9c19e8ab4a57f174c10547a190c21e8295ec91b11960d244c948c7918e0d244c752bb8076020a95cc3cf0826177c1fb52b783e2178411452b5817609b21b7c3bf06dd4ace1df86fb06dd4ac630a809d04a54abe330865d0b7516363c5858ca55b1dec38e48398c0620e4955c1eb011a0922107c1ef041d20a64308828a5531a0433d8778841f01041074fc99f9212fc7ea52a78b4e16a438352a58b3e168438352118bd64842951c11302e94a862e585e1016d08963b68769044a09f223ac579018e11d243ac87710ea19ca94fc64f077a02ec13545458ef61bbc31085450e3e19c494ec889111621ca94dc77d079108360f782ff04194a6622985c107ad4a5e41787caa52b02dc3c08778a5270f3c2bf857d07f54a4636b86e70ef14a3e04682468ff3220c3fc528da51a188c3128d22a51b309c3108c3e841b010c106528b8b8217148f35289820a12c218bc3bb062d01d601883d700ea1e3e3c78822a50f00c41eb422b83e2017413b822aa50b0c6c9085283812a10f2940c57d0c9200a40ae81cca4ff204c3f7c8910fdd1ef644587bc816f1bdc37a85ba816702cc00780b6a4fb07c4115527b812a10fa908c1f1242149e6308843f0876008437e85baa4ef08cc85f4fb79f8a113c7db5261834e036283ac57f01a241d292fc0950881494e2e586090c85493e2e7924d8082082a924c03f245600a2923c3bf0e0648be3298778a31f1a7408282a890d3166c434862e99170d241a08c8a90d7176402583e28f9b08cc100879f80ee1e663e6878f910a1e7a1aec5bd0b9e42340f380370f1e0d7493b820486bb16f42e7908d0b96465c2e69199006e1e3c3cc916d24923a1c7458259248e48bc92f911d21da08cc7c9803906ba20ce072807c8f33079c3cac2d304ba08123c7c5cb232e494c2e691990fa61e64414879522da49e48a5868724ee1f2c3c788330ff2173c2e59197211a00dc0f385bd0b4a168c2d0859f07ae498492684bf249e463c8bf84af0bfe14542148009011a0a5c88e834f04a51e563e7879510d6173c84685cd2332172c8cb85bd0e26097493d862f249e17fc8bf527b8b9a46642e59197089e493c8bf52798b9a466426b901b05c600fc0ca9261024549de2e785cd211a466415782d705a60b0480d916d229649d607c9274a493173c846803703ce17348cc85cb232e16f42d2859f0402080c12c9247249148be2d2859f04b2491c917911ca4eb00fc0ca811aa4e711948c352718df61de2937c7830e7949b692b87cea4d7213c44887b0a49f135c26884bf203646548c780fb249d49a64168820a49f168c2d084bf249d21a6434888310c9497e2d2859f04b2497a933c03924cb0394058526383ce0b4c12b8204a4c3135c80d84bf01f6463a92fc25322394976056817d031207321aec04f009a003492a835d0399496e1eb862f24b3209492bc87f10d549560c780e30159492612e82c124aa44723f0d2490fc14956129916d06ae452a926c3fd2499494e2299186a4a31b3409b832ea49b493426b84d1097e406c8ca918f24a245dc1ff9186a4a3008c2d0801f095e05ac256859d002e003c7438e8b07ee13cc06581cd031a0472927d18f0a4212ba926c5cd2331492e419924991062082923c25901264472922c017001e0202921c197023919f633e86770ef149062e382d7040948fe366813709f51ebe3e8886f0f5d48f636786d90ef148ee20c808484131be429b41258b9e082208fc1250022047a043c09301590216043800d010948e62bc858ca46f1b54318c6e50ef118b62f0832100b208b22c8c6310b2218b291ad22b023548ce919902f05ea4042919c2fb05da4082918c093245f09bc128522d8236007c91580e7015948ae07b80f5039941d633184748e8f096c83a47458e8a1d743a3520983ea0bac90452298afe11d2913c26f0509489633385faa447220c419482d8f1e20b2417c8830fc11ff600f81228f271e4c41a47978f2e1ff23c9c793105d081e0f782f3040d20e621388390fcd4886419888310d11f6644287d8a43f03e409148398f3220e2105c1ef04151f5e44187d68ff707bc2e7820a8fc71fec43f87e2a43b07bc107521983de486290dc0fb024548662e7820e8f5321dc3d44649826204d401446458c92167c3225217826604bc01452158df2058c29b52138176036a908c05d0459483e2bd842d08e90f2e1db83caa41b131425c918ea417115c7e1520981f21a4c154520782be058c2205205a33a0b4c847520389a212e48c9420183ce08028a3d203228e481485082b322a5480e90182c905620b148405205856e0b3483d5147a28e480e90182bd05a641e2901d0930572453a8a3d083228e0b048b95201890234428ffc48908f629228fec48708fa33ea8fdc05500b207328fcc03f024547de25a84c5208d) (ReplayFast.packedGroup 6 0xdb29c3c5d5041d4e161f48476a707096489453818cfe19129bfc55f0b1505ce0878172a6fb077c2b09366a6f70f2c0bb93798f82206a93cc62124f14c6e3c2931a854308841508028a5030294940536982aa4da20aec15d02be00a29b4c38726d14dde34892c8a6eb0734192827ca567058495953738ebe1d9c3a144678ca2119a34bc6970ef14dc6328826aa4f302ec3279278a6df05541bc8176a6770e4c99d536d847a4a7a9b5c15526d31bc41aa53678f16162a9b2c60b049d4d8e3be936187964d7e38f935d90ce20529adc23f06a94d660b1932ca6af1e142af930ca6ab1f5441553538f7205429a8d21706614d3e05f8468a69b1c1429d534b821e053a9a4c03f015d4d1e3df87b5029d4d163e1888ea687056c3798354a4c349840bb5341833e0d5299fc5e124f94cf60958150a6771df41e547b38f66053299cc5d3041d4cde0b18538a66b1934233533380de036a998c5eb07f12236408888ca65f02a4145532d885a14e2995d26d0c5d4ca62169074a61321c43f78807261209aa993c1df0ac2162a992c16d0e0a14e233ac10f02e919be33a874d0cdd4c8e0ea93218efe0f2a98fc5570b154c763d5881aa637158c98553198fda206298bc8150795483e063920ea62b05540bb5313812a02d2988c64d07b611a2987c81d10f14c360f0858a8f671ef43d9530b83be162a3dcc7b910354c260d38354a60f4a6c040530582ae1bbc97fc49b0a354bc641e87a4a5df194413652cf8bc24b3a975c0db24c619ca970c6ef0a354ad60ef819b0b154a860ef9238a433010c90c529b809a013c0e6528f835e1f1293cc0d90ce2498e3d68878a4bb195c23b5255807202b4920c01700f948c61f284fca45f02f406d522d900e0d4a909c1050d3a0aaa44bc00d0032048a44ac1f125c1224e01f922c84f70f0c13d4891807e4972445c1f125fd1f3601787cc911315cc97848858dee48ba41cc08d1071220e0f892ea91030ef495a487f83e24a8243dc3b7253521de301928e90df00cc92048638b8e498a430c03924a9216e1e89278903f07cc918429183da0a420fec1e703f90f361db83cc84d70ef4135424583d60912124c1eb0491091e0f582468777076c909431987760c6210fc1e9043d08760f4821c843707a410d426d877a09b218ac3bb0629080e0f3820283ff079c0ff424383d6090a102c1e704090a5e0f68296852707b414943c9876e0f221e3c3b7078d0f161db83c48a3b15cc28e44678aee119a28cc5730a31207640f881c8f5b207c3d641af90c606ba3e0c8630f81210643188409023218c42d47ab90c61eaa3dcc8630f71002e408800a8fab20443ea47a390221e8a400c8111001212e430884a907f21dc41f47f590ee1fd23f6c8770fd9200e440880290a7220442948679116222242bc88b10ad202644588088fd7222c3f5479591221e5242ac89110a9213e448884e907b224441e48079122201a432c86f10f5217e437885e901f21bc407484990fe212241bc87f106d211e44288468b37220c2cd478d91061e323adc8970eb51f26449875a8f8b22543ad459b90ca166a3cdc8670b3506be3e481ae8f2b1f140d7400b8f36002a3c8c79100151e363c6800a8b7f079c2df879486a70ee41a9435587720d5228fc5730a3d146e2b9851a89c715d427144e18aea1382272c57509c911a62bb8468a403121c90051f7899a47da96fc3bf25dd08262bd82088b1b15e42c652d18ed24b42967c1f1259d4b660f992dea58f0efc96352ab87a64b62942c5eb2509089630192aa819b0334112528387a24a0a944c69d2511497e1e8925e824b07bc092527b87a249ea90ac55d2429081e021820684fb0f0c13e44798afe11e2126c1f3049909460f98250849f07cc12745338af614ca221c3d1088510f61e8843c88770f4421d44738afe11ca238c57f08e111de2bf8476865b0f04196433187820cc2199c3c1066512a61e984a886e30efc1b8436b877e0daa1b4c3bf06d108b60f8822c845307c4114422f83e208ba129c1f304a50a960fa82a4855307d415444b187a612c2255c3d30955089e0f8822687f30f3c1fc44ff8afa13fa27ec57d09f913ee2be84fa86570f04195432f87820cba156c1f505590a9e0fa82a6855707d4155425583e609521fdc3cf07f50fde1e783f687e70f3c1f943f5879e0fd221fc3d1087d11061e88440895f0f4c25744f78afa13da27cc57d09f116262bc8588a41f195c907453b8af614ea29bc57b0a6d14d62bd85348a7315ec29c520787a2481a2c3c5790b0d16162bc85848b1715e42c552fb879e4bea96dc5d324994b361e992cca56307cc95845b98b724b6a106c5d5041948fe2be923ea31f07d48c7525187824942316c1f10c594c0e0cc811e8f6b22043da530189ae424a97fc5e1045908ae2f5822aa5fb188c7cb47c78f8e06ba885cff71ff6133488747dd91021f72402c881100921f6414887c9feb3fd4885427b8ef209ec0e652fb80ba17ac1fd52f9819a032401452f7802a168c10552c18b56007493e5045899612fc26b9044991332249608a73067e2e8a960c3492581322655a8c8906822ed2256c3d309593fde26584d71fed3fd625f84d71fe94bd60f785e10ff6003411652f383aa0de40aa81748f87207c3e152f182b61bcc24d851aa5df1bec1b546558caa194c2dd4ce199c2126c67252ed8076)) (q (ReplayFast.packedGroup 6 0x379c15d8c43077e0f041e194091bb62e361a88c45171a31526f9c2e117f2321c90d8de71bc6377ca0e82bd1c121b8c6fc803f096a13146f98dff01f6065c091541d877e321c6f382e11bbe2fe490d94091bb60d441e08c5518860f0c6228b8d84262e3290dd41d1b12378c17b8e09007e486aa0ecde3020e0c2437184cd1bf1490e22d942090030a5c400879a9ac30e4c6064c8785c22fe46f18c871be6358417782f11b12135c7044c87896a12fc6fc86e31c11320e17e83ae97f32fe492183bf19063624269941c99070efc0ca83b097f3490c6ef8c43061e0efc1e08de72812376c1a88c83190e0e445fc52439bbe0cd49218de7285a0ac4621830f077e0f04a1bcc5518ae0ddc5f2542d8d620c0a921d2431be650b41d486b1066a0c1ca1ac03f286303ec08e542da48637cc6b0c3bf1ac237fc0cd83aa9ac3134c6c4803f1ac1490e25f84b91c121ce46ff521b897e13446f98dff01f6490a596c3bf0782320c6438393165935860ca921a85c3504c170924f1be650b4a188e0905d63582a18c2e12826493ca185433888a02d2a18c4bf1be550be33f8642a83b50746ff542da8260efc1e093b11ac237caa15c7d7043935862608d8885c317241708d609def004400f80b09d0718043154d9d87262eb2170cef728260b846dc942b282636e425a8d738dbe36fa170cc4305c208c4069803728260b2c10187d30f42509c26080e51ae50b8677b8d9d28260b842608e8285c3504c17086e9099a3c442618ef09b3b504c6dc8d9d05c250ae25f8dd085c30efc1e0869305c20a9aa14d409188608cc1e180e50506359433f82591b01509e023813f00e53c0633f82869def0f0407c9209282600fc780803f097e13449218ef69e033c0425c92431e35375e22e8dd6a8170f0ca05526da4da18aaa12c04908ca20b41f047938f26109aa0ac69125855016101935507ad4e6e0ca80b49c1f0efc1e083c3049e383c1264e318b3a169c3214e2981f20ab2711c60924f52e3e29084a897172e3c5c54e1f877e0f0c30a809d04a9310e70b8c429c3b180c2134e1b8b8e0b041014e19a3fe33ec23f8a3a9c2f0f041e192b69c1f169c00b822e9baf182492f4d8f802e02ba6b0c3c30501310e6b08e291886114470e4c43a49e375c01b85c91ac238a4a0a8d8f18860abc26284b909a2388c70f8e3105fa1a4470b93f5280a386410287d310520f5c1ff8e1c9ac350546c7924f1bae310c1578e0f1c3a172401b82050fa620a46b0939b1c3a50546c784471c3600fc0cb9312a737111470e8e0f282a363c9278dd718860abc2e48037040a1f4c4148d6187ae0ff41ff840d1c324e6c6b05423a6f205d2a10c52124bd5056a0a84d71c6138b602983f88853023430184289c1f493c6eb83bf280a502470b8e0f04b238b4a0fc73b283b066c1d8541b83360efca0cc7390761505e1c38c00a82b133436f8e22a8270efc1e09411820a1a74156540f8cfe0a0a002c003000a09243f18296a80b493c6eb825d04ae5012a06c5d50415502e0728280a8130efc1e193fea80f010c3fd54059c5a383c9b2c3bf07864d92a01c195075550061bc8c60a7f3065c8fc53f78d221cd435b4b23964a2c8c1bd8b2aa7eb139c9644e1389ce104c2ef83f89c2303ec0904c439c2638449fa8c429c274fe46eb83c127ee310e1e083c31c26310c1df8c5517ca08fc70793ff812609329fcd3871c62486426b8d8e9c270f041a693f9171e384a9fec69125552e3e5c7833d06822a5a5c7ca6d067e2e3a9fdc3c106994fe69fa8e1107824fe46eb93f785664fda9fcd3f51c220f049fc8e31056e4fda9fcd3f51c220f041068d8f056a4fde1a68e12a7eb0efc1e082a7054a4ec42d086930022363c90e8e3105ae375a9f9cd0919f6121451d53f1a6aa080234bc69b0d2d1c7e378871ea7df405c8c682d721114fb60e98176a7d71e2c98646738c9e123433953e983c216329f3c1bb0a75119e05f8466a7cb00bc11b85c7059a4f8e03c87998f32080a9f0c16d0e0a14da9efc7890dd5030606080c300514f763c48588a6ff1e149bf53dba63a0f321a9c1550de20d4a2c4c1df0b114f660f09238a7af1aec0968318a6d70e6c11f936aa7ab485c014829b065d492604981f324914f4e7cb8141203d4a369e9928d18794f4e9468d450c4e34829e8c13709fd03fe08180ff03994f3e5488621151d2bce3128af2a55b1bbc2a092aca79b07641c6877d068a0f229e5c3bf02c207329c2c0cf0cae4e129e4c16106dd4f1e0b184330a714e36128865b27194f1633180d108ed0c5e0968316a6870ddc11f9342a7870d541e593c1901220529dfc093277d4c6698c8260a77f182c12852b3874e4aca3a6c23f06ee09843f487ed0fde2064135874d07954b1e0b092c6a547055c2a192a2a4c3074c3d587c124c14ef601c80aca777011c10f53b980da05429dbc61304a54ed6377871ea68f4d1c0bd53a5a74a05d29d9c12f06554ec607c82a4a75f04dc27e53ad87a60f4429a43178d760c5a9d5c42d27554bc697880daa7571d743b08539275306f491453a7a68a05da9d2c7c110194e8e9a2871ca74300fc056539f837a14e29cec1df26cd4e6e02992baa73348ac090539780764a6c0145395a37a135c815539380764e4694d807ca71f1ed440b83cca71b1854914532d8df24cb29c5cfa721f208cc84f538982da) (ReplayFast.packedGroup 6 0x5841b852bba0d6135c7ec41238086066417c8122886310c40658472882b014c20a92baa75f1b349d7549b8bb617743bc4d738bc235caa4bc5572739523ea4b8d04a7e7523c9f9549982c614daa4bca51090634b2a4ac2cb059e3d62a49c05b07e9524620683ff1f5d523ea478483091a34c2a47ca490902295aa46c6050b9616eaa45c5e307ed52263bb876f0afa04d427e948780ae07328ffd1ff1486120c6885485a90a295c2438a42a90b12342448d20a90733642418cc4a903342c2848af08187077406181cca8ff1a5c155547d8afe031c0e648cf83b2053a466c8cd119e16eaa3dc457089e46aa52fca5f0226043c54b4a5f94be04445924f839ea63e0c15c8fa2a8f30a3c16c54778c9a21d2a3ac65b0b754eae2a9842d2756162c0d881b50a721da491454738c461dec3385471817a12143268468a8df026c2948440a8db024c129546b8ec21da439e536f83aa4dbaa34c6870529519e16b82c31bc151969418ed4a8c70f5c94380371abd51860ca92dc8bab175417d820ea8b3182ca2c545f8596080aa2ed45d1bc20b44730545d857e0aec6f5486f83ce21bc94b8876a8b711f45e753718baa4dc2264c4c9097a3bd2a0dc57d0afe506aa2cc7370c81515e0ca93a0a8ab00f41055453807203940405451832a047aa27c31b055200643ec544d85be3b7aa25c09304a15126305881ea88f39cc93a8eaaa83f0654a0f5445a88a0acc1628e60a88b39f415c8e5ca7c7011c9f1544380a2510601c8832a87f15ec2bf8095088550f61a2814f0f720f22a06c041281950ee079868b100150e600f800f02391f3602387cca86f0abc08f542d88ca4cc2a14c7f905255086177811e9e5b06642bc857b1e59507e17783b29caf15e42bd8e56a83b182c129541b9bb24bec6f7449d8f1a12742cd54198af215f42894e278afa15fc71392fb1d7d502e39b8eaaa7ef15e42bd85431a394f463058640a6f71a4c07c82eb055509262e48248980f1a4c6034e4d88b239329b8c2f5041d4d8622d9282a663012c2ec83e0a52715f42bd84ab259a00642d49292a51f066c39f528984ca034c14052718af615fc90dc09d0c2a110a7a3c69305553cb639c856a9e43005c0564f1b8afa15ec72f4edf81f20482758c0bf26e13a9e3bf83c690eb21d440c4e9da6ba1c72748c57d0af639c273fc691259939c607d84aa9cbf0f4c9444e578e7606642b54e4d8af615fc722c609087538ee02983f48b131e142b185889c731c140b6836e9bff1df437793609bbf01749984ddb8f0649c26e5c78926193716025821c9b7317ec32b92909b6b17843ec4daf9b5e0b041618f269b5f3cb416b8f469b53177c1fb4da38a2216326cec6f90a65366630586429b271b242dd4d898c2a11026b9c26f24f931166228d558f0e1de262ac1630a7531163608512980f0d5c1554b8d874e0aaa3ecc31b04591e463ec87908d6b1d9c3af85938d6a1cfa134c6cd27a1092601b820483ff03cc15c829704d20812002c0050b2607fc3e5882f0ff20922002c293000a1e5c3e881fc8f8b00fc091879b803e02d2344c6910c531484955424985260a442cc800904910e7e2e48037190d0e761df941e84d31fe43e5424384862fe417083bf04d2366426984d71ce20e7473c426984d2134c26884c51ae63742134c39f04d2133426b86291e361b7c783462989ae13340cd941b1e221ba41df8307075509a66218dc5283609a46e886290466502c6aa4629899636fc25f8db90b9200dc62182030c521f2c2ca85d70bb2488c6d4841309ce0fcc1fc8463003212ac28a85211b5e023421546298b9200dc62181e90d0e0b0425f82031b721f2c2cd85fd0c06490c6d7451f83aa4dea1dac1d50efe4dea1cfd409077e364c26984d71c9a395c1cec19b283109a616082bf1ba1090e5fc82e1048609a4a048e3a84d3368c26b8eb1099a3a8c1348ead006e172472f82bf190e1f3c92b82590c020e7c384839d0dc60c021cfc62f08a63a621cec4d71d62130474e86910623173435b42699b4609a426084d309ae3a747538ddb1d6109a618086e10611099e22785ff0c5d090e5fc82e1171a0c0418482431b3213343718e6a848700dc2e482af190e1f3c92b87d1101e1f2c3fc882f0faa315412182571889090e622835104ce0914121859900120a5a133c351044a36bc1348dcb0c02099c1248009052109a61df845d0e1a36d4602873508a23712133cc4304320c4c188826704d20d446a381e9076a1804124879b01161a241ce8629073e0e843bf81d5251d0e76621821306a2362428f839c8e1b174422e86090c8d147e3be8c4304320c4c1348351044a36bc6a381e9077e0ed430087170e1a09243cd8dc50f8a022c34588111b72147c2908c069b130efc6ce4c55806e17241578c870f961fe441780ed18aa095c1a88291052e16641228c4304260efc5ba4c55a812133462a4c878786080c102942905012e365c68d9909ae39e426686df1cd52e3662183bf07820ae45c68c450982135c26984cd190e0c3ca1b4c879bbe172401b83bf190e362412e85ff089e08143e792570c5e2f9c6f9c37b17d1377e9b28e571c8a39346edc5d127ed36267908e910dc63c32643cc871c3e3b7c76886e31cfd321e72b8e3918ab1b8c7244c45a812364a5c6c2b918860efc1e083c317192fe61708ddf17f2321c90d8df31b12))) (q (q (ReplayFast.packedGroup 6 0x577e3bf81a4abbb02840539216a357114422391aaabb70f3c20d55d983b2075453355c1ab820dec1c98b34ab8332f41bc8b6c946b570415646ad8d5a4aba514c381146927ee0e6801902dd27e6aaf8306843f012c10f46758a9e19d21c0c9f913f60e1c514437f86fe0e045a155d78aae4cda0bdc10d02f527e61bd839313f1575623f8d30aba7181431f55d1ab8200a2ae7c18f03c5573608284aea39b47342018fc6ab9700e403f54838362162a519d483146557267a98407214d571e0098021015d571638b83a09b1f00346c755b39f8256cc8c355398ed21dbca9c55c39592120456f55c18eee1dd407e951cab7f2cfc650838719d10c560948314ab7b0dec59855bb8bc60feaadcc0c708e556de23e8b5eab6b0164ad051c7a9223f0420191c6ab6704fc81e55b18bc60fca649c12b0252324aaa1d5532a8556be1ba838b071a2ce2ac0cabb03a22cfa8eed1d7097247720bdc38b2b024de40bd55ad99ce336423e8cceab571704a5d55a18eee1da43ba87612b4156a6306843e91db262c476838b12cd569e048808f0399569602b83f6ab47183c128409981320732ad0d2cb045d567e8fa82cd219556760be80b4ab3700942db84aeab33183493d5597801a005c05a5595826e55441995593807e02d400f811cab23158c9f547958f2a1ec2ac7c01707ed06961c7810f0a8606929a3c10f0a9a4d1aac6c47d083e4752ac5c1d1269556263b487610e7e117c3a05033893640ca951c38b2545561e2ed85faab0b006c1fb558381f24fe2ac0c1d507160f223cac1570f2955fe2b183a90e8555f62d485af0cc906960e881a5079155ee08781d90726153c43d81a5902e206c3da87c1034955ce0d984fa928b0f4c1e7826912894e2614f9388912b1ddc3b487750ede195444a81f303ea55caabcc32f065a04cc93e5573aae60ccaabbc50d275d50ee0f6943aaaeb14449ec557383760dc2ab8c6050c8155be0b083a305320db2ab6c1f103ea0cb20d2c1a5029d55ae3b4876107521cfaab4c575260a1bbc3e4c8570f91559e2a793a586a60e1c0aa93a4aacb18143215311817e4c42a3ac65f28e9558e58e839318812a2e2818a8aa09312d48245561802a008c05a555f8eee1dd4aaed22b0239556e1cc8b0eaab305b41d85557807e0472aaac4fb09ee04d41fb555387a60f3c27b555183ea0f4c34e85ba916b22d445b85ba929725244a585baaa9f003400b818501690a7614e832eaa9b0b54866554b858641faaa3c7610ede551aaa4c05b0665551e355954586961baa379c6f302b6146aaa1c64909f955062508568a38b126c8e2553f82c612baa9ec3a70e7d549e27e952709ed54ee04b8250aa7314ec0dd84fea68b1bbc0ab871d268a05d2a9bc8090f8d54d660f8c2d08f6309aa99c393163554c62ae9336aa5f04dc199412d825a138a594c10f02222ca2a96c10f02222c22a71c45f0c8936be6d794e296432c843318b5eaa57126c271552983ba51f2612c481090e3092a93c131095d54960dd8332aa47043c467531587064c52a90c7b9119d1e662aa853880e71e64039550daa1a3f12a8fc48119b1547608081ccaa33031ca8c551b890230b2a8cc091012a51f42778472aa2f1c5c389919ca97f52fc3e55515826e0cc2a89c0370405544600c807eaa1f0e9c3a153f1806e4fc2a86c403239537162ec8dc4aa173e3c2019174aa1344c42018f76a9c30404a70550783aa0e4c43d550590ae2052a81c0ff095d4fc69f894a2a74f055c9d393b4aa033dac20190fca9ff04340a54daf83ee36bc7a082bf1f0d53f61ab830682f305e40cf817a8b271da43b08592834b06940ba54fba9ce0174331948aa9f3066c1d954f780b208b25d4ca7b17760cfc5d454d981225362a7ac19b08c153ce23080b0a9e3484c1994cd38c46334aa77c5590e7953aea7594ed8816103c7a854eb9ea6103485d54e99eae103485f50b3a16642d422690cea9cf017493e54d580b253525e6c6230c4a2f32a72c0472975538e6d78f58a9a353447a844ef80b613bc1fc54e186b20aaaa6fc00f002e020a790c00d1e4141f686082b720f953761a28b76a9b7484420d54d9830602b2a6bc44f250d046e01f811aa9ab0c8411654d38122060c05a50ab9eb2100c85554d18806428aa66cb7d299a2de2a67c4eb039953361ed8b7ea997188460c54c987b61392a63c111029d53160cd80b28237065408d94c3803e02b29a3c1d1268d530607f84b0a167113c22b90b2981b2c7c1bc8c0ca97f03bc3c654bb806252eaa5ec41700a636a2a5dc0770f1f1e3c94354b988b649eaa5bd4b7071a0dd460654b798020e0460c54b596ee2e1c1bd8b74a967024c05854b1832e1f12a57cb851796189c5ef4bad977a0e145d654ad80a60fdaa55cbdf07222eea57ccbbd07362be2a54cb8715ea0e4c5bb5477891a51da0ffc68b03fd0a860fa82a0a4b7170492d5427846a509aa46c5db2919529e07293bca8bf00cca2f4ddb877e376a9fdc2f727f5099e2e08266a623120498853058a864c12a51c5c9294552961c79322a7ef15349fb4353870e0d4a98fc1df263d4f1e2ad93c6a677075499d532d8ab24cb29acc55b26b121de0f58876807b00f43fd525d818e497290ac57b2429528e01b83d6a9435284a51898906f223eaa51c37b0726239aa50c97b134a0e1c474549f83ea07cca4ec3ad0766) (ReplayFast.packedGroup 6 0x8d4a67510f80ca1da43b086b10e791eee35887ba9f6f3edc22384531f7543ae22391009643179493e47bb80ca55acac981a50a221da43b080650e7e55ac991873d0a1e47149269597097a0e941b983fd055e034c3748301051a12b414185690a7a1da4132865d0cc652e429d81530f764a2c4378f3915c32bec57047bbab5a1eec5908b5508fa2daa570cff5008e52ec57090bf089e42b257dc5c9216d12f62f2827724f901968e2924d034a0ff438482af0ec21dbcab2844526ae02a422f84bd2bb6106c35886eb2b120d2c16e82ef06e64844991861901a60194a468683221e21f488885c919b643aa032c64b15f60194887d10f222213447aa510fa94617244138865221e3f4c2628fd4a21f1a9c26884cb0d0e4572032c065221e44442e2887d00ea1a1c83f81411fb5444686684c521a121f62e286a710fa4a1a887c2331fee43ae88784c52221019603288d495f7249caf3890c897b4714ab2845f014e02840549357088a181430c924d034a0ff415780d30c962bec07380df0bb61ac437495892abe0dcc1839551249657440228f39258a1724a5d8cdb046e43bc7f884bd21d5492e99195fd133d48b6279853aa3fb135c2609192a38b17dc0d250e98eee1dd400b801900b6565c0e6855902dd42de66d8ff49fc743c412c90d49e733f8c79c84bf1e813f8e26b84c11f9933d626090c699b708ccb094cc788a656aa3cdc0110f3532ae925842695c3111c7f184d7216d2b2e119961093f7176c4fcc5cb0bf519e608e83088ce32efc5e2847d178106963bb87690eea1dbc95481a48b273e4c846823321d9069692780e70ce22bec05380a1015219e49ab80df0ed21d843b78ae113f6176c2fd86b10b42168c2c9873d074a1564a8189f92aaa1bac19a81a5151734042828ac8834b2f0c5658c1f1a122d2c6628d05159247c433581a493f72b8433880a7014202a433c935701ce037c3b487610ede32ac1d2828304e6198413b85fb0d6216842d1873d0ab2540c4fc94892aaa471c4fd840b2a1927ee2848a8a93f31ba44fd89f900be04d428949f9aba227e265cc481179d27ee3bb8775257213bc4fd4cab8ed21d8460dc6b10e7d2b8633182828ce31dbc33887690eee1dd49544a3586f2580243ad1fd19e51ab64d989bf090e277a338c6710cf21da43b0864b0ede1ab414182730cc61ac4375956b0e7e0bb4acb8373291628d46848b4b10ea3312565cfc1217608cc8824a35a38e102ca868a352bea21d458d4a358a122a3a356c67105061974330866324f61ab2437ccab15c11ab633c80e701be1da43b086b12ad61cf4aa7922c8ce319e407380df0ec24f6443782830c9614043b0858b0cc619c4abf95612c0e1ab439c83a506e609dc33085550ede564c374924f0bf60c1c2d08a350662049c5658c1b195632e423e8cbf997e0d245604cb999820d245614cab9956585c7a84cab846a08dc8314c1b95c232ac6788b45183632fcaef8ac0995711f45a3934715852b86874908904663e3a565ccc715960d245704671977e2f145bc86250ce1309632d925f2b712b865a68cf5159630846558383268d21be3b080e70b16155429e93d90a0219e4abf80df05060994139865d0cc2198c13b925f2c0e5584aa786ad06e60e9439c924f0dd21434ac99609238a21bc6128ae1090e12046658349159d2b8666d834915ae11ec5704c25ac1a540465c8c25090e12043358ccb159e06946874cb999b607541e2881b0f8205dc9b78cb8aa0354047cb8233212121bea6895092a1a21bc11b961784623d92437d18d202e21bc8be51c5978e5434a668b7f238a2e025e3d617090e12045e3561787aa2f2a33cc6792c2a18f4b0b86790505585e33085faac2b19e4b02c6052bb3172c321548987e6522cb0295d90a4a522257dc277050519c65da8bc517822efc5bc847d0ce221e440e94a517864c6c57d554f8eee1dd4277948b2a9e0732b09c0470f3d5846023960f8b861e7aaf8cfe9027e42323cfc02f0f3e080a8ddc257237547c6af884b5099647c2af8d1f5097e47aaae8c1f52ba15766a459605003212baae6c049008e43f234ec69d2b990c061808739060d300e6018b3eab033dbc12c8f48a99f170401892872b5620ac02480470faa080c83050fb8092011c87d46ad8ed21d8439f85930d5948b63bb87750ede144c2b4922d299e54e2598cb311676303c1c18c9a8ccb183c3325323abb2560243ad5f10efe21d4991560dac1a121c2408b50ac1b2d5c23d8b60aa1b5424a86825929a1582e3f78eb0980732841c18c1496632cc41c7837918052cc65888377166158060aa851ea45b06ec28985690a4a13fa3ddc51f02ee1d243bf87bb245a32ea65cc157197133961d2836e99c30de41c78c0499b7334466d8ce519c2580420f9036993b0e0c64e56098eee1dd4af1c0ff09552cdeaf18b1d06ee2cdab03c013004202d2abfc7690ec255fab02c76f0bc65554ad851fda3fa3422b01c1d911a9540e3bb87752a05411e25f9046ac032af40878b40aa3f3314a8f8ce6abff03fc34f55fdabce2782afdc465135557e63bf83ccabef17249f846718efe19c2afaccc507aa333aaf9c0f9023957c690091fd19e557be7b8840d22515786af08b3506ee2c6aaf6c77f0cd957ae0a09010abd31ac437555e78efe19b4af2d30f2641578e1c78379181557861c783791811)) (q (ReplayFast.packedGroup 6 0x55760718dd307fa103420583ff1b0a3c4c76385df1c5a139ca14c4c11e0549de3c585849d67361476381fd80920f7a071c5770aea493c70585c901c6361420681fd1d8e01241ef882d10423acc9434d538aee354a0feceb303fa49dc7894eb3888e3acc77041fda49e382c0718d8503fa38cc02e83cf03e210342bb857329462084911803f285200a40448095084a3b82a14c0fb096a3c0a93bd24f1c16038c6c281fd1c6610342098ddf0dd23a4c286823717853ace22884531e3a3c8c2a8c03f032e49da071c55101c600ec9278e0b0aee528c4108823105a211c24880d300fa15dc2ba804500a60f7c7634d53a946217eb21849081c700ec6a98571088a114422984471e3a3c8c77081970c12025493d80af018e038caae48278aee591a2a8c40b07fe3c4c20a8ec683fb103411985c903fa034c2a8882727e115462068827280a0abc2a84827888a1144a1480b28aa31724018857307ae209c42f811b1d660e5412b83971cb2154496e9429832e3c720fec5c9081a08cc0238cdb29760abc222845129623c72002c231061e07f400287cb0b3250a2b2fc48518ed386670c8cf2acbb1aa43579474acb70f043618778acb307e431190909b1302746c4565180ba5942b2bc5f30bda16ea8fdc013004202c2117d1fb045d5956505806d14d9594e54c806b144959462f583f6947b28f40358accac9f01c403789ea8d931b2427e53b786be4edab26c697054d592e34c86950ef1431625f90c4ac93134426b8feaac8f528cb21848eac8b0bb40924a37958228dc0358bbe892f125cb21c84910495906347868d0ef158fe0e9839b02ed58f637d8370ac771bbc2a08718ac73076cb1bc39107954cce0ed8483266558d608b811925f14bbe0ed837707953a2e05f92ee9d0f3a2c74381cca4d7043c282814f24d6138ab19c1750f7a20541e252638d7e1af42dd4673891a1dfc1dd92630ce558c6305946cac5f0f6427253db83b64f6ab16c1db017a1dfc326848525d558ae360962987ca48c40e18476ac4f076c03593dba7b6036a9dcc1d727711ee63dc95f8ac4b1d2c1e656238be217dc05b56218f021cf2b0fc3e5278958760108440ac3717e40638657245249742bf81dd01520294b0f87fb0afe195cb0e87830cfe586ab0fc7730bce587c903925f039a585c90a561f8ece1e0c30486cf251e1cf2b0ec783110a1de437c925eac371db41218197032a1d0ab0cd14b23320b04846426383f2098ab0bc4f300b60fe2b09c6c109f958461d193c8ac1b1e242888584ac13169c2d784af00320fdab00c609088557fe2f38778abfb07c413e55f58026006c04055f38ac24f721fac05707e957860ed83ca8f5f4df414241158066080c3d78114abbf0f442d885a30c821182addd5bb08e1574634884a8ab0b16b4ac24939927224ec01455c1810201340298476ab7f0fccaddc3f900ae48a26f9cbe71be62fdaacac053010153c63038640a78717bc2fa80b6a64304dc9d7923f278e53c2420c5f30bda02da3fbc377047e1dfc32787f704d606840d393c28fef1fc43f7880910260d540cf932088cf3ac423388410fed55fe3c49238aaeb181c948556b81522242555c349067a2aaaaafd5c12b7d553e5eb8bdd0a922c02a13cd0b198a0e4c5a5402d805a509aa1ac1972869339637d8ce48f331be43cc429d8d8e0a729c4c70527114d3e328934eaa631e24aba55158df254c2a73c6cd2a294f1e2f594e6a58f1c049e34801874e4b1a0f6c1ed100136e62bf8db8a6eb0f0c9ba5279891649e2aa2c6630cae0a0aaa0c349182153ee2f294fa93f719dc4fd550980220064041531388b64c4aa81c47d1391540611d87dd102d10ee306843a99c330446708b12a9b7479c26b9040a99f565491f548ba08a133425a904aa3c340f426b91e0a403480423d8d20a913121c5ed447ba40211ec698545b82a250963dc83c4969b58345a654058b9200dca024cf59fce33d47f64fe7897e135c7f3535597b64d1ea2d8bc880cb0394032528b8a862f5a93bc09508ba02d2925c76127b12d365a38b4d08fa2d128f8c10f083e40de24d9036a1e743ccafc4c8f991a0d0455d4abd991e0d0455e51c585324b7a8aec50517a5176e2ed85cf0bf52e9653a8bb7067e2e92888d15d212244447ab515da2ba44441188f6aa2bb3e5c11990f0a22308dc11a9068a21f441c93b8fc49807578460150f3a61e57b2874cbb916020e3c5c150af80e20542852c10f25e538760468e1c9f9b3f347a084cd1fa53f3626b84cb1e75306e59b8c1695f7134425c8fcc8eeb08dc11990f280cb01943bb87690eea1dbc9544ae1808e0124830487da04212fc80c47bb84924d54a514685861657cc18141a586160c6c18440658ec201943b48c1b0d620ea41d291c500ca1a143dd81a50ec24f6492683fd055e1da43b7873d0dd60b7417795db083621f405080a70ab20a0c3b087690e7a034c06280e721d22b8401285b7095e47c48228f391fea2b2c86384b521992b863bb87690eea1dbc01495ff255d21f6b0395972ac2106c14187690ede198c95795bb2a821a7a3ddc1a529b61ac43b0876f2a891a1635887bb221e116c2ac81a5014e02a40328445238a49341fe8709055e4ba420986e90a1e0a0c06980c501ce557cb048f3915f644442e2887d15c24a1c2cb868510de20848529425215d444684990d320d6) (q (ReplayFast.packedGroup 6 0x15442ba85771a4e14446e58adb19ee2914036846c8aa315d42bb8631085a2f4469389c5053e0f443c485111b964c7c67b8a4516b612342a78d290aa234aa5e8c50d0c6210b4219829f0002038c2bb857113921b945e88d511aea12fc77c4d7587a214ac2508e0a9aab031c23b4631853e0f7c2b9850d0c62338a657c5731a0a15dc6968d41091a294406385fb2b0e36ea318c29f07be15cc28686e915d62f443188e8c97a31344071463186922f5a2a8c7870c76210439e446da47635f21efc0e30aee15cc2b885751a4a34d41ef8d370cae1e2c2c581b7097e134477c964b09510f7e2b985751a6a14446e58cff091a292a14fc5730aea154414f83df1a6a15842af8b631a722b8c08785730aea34d4571851119fe14040d181ab17a201c40a687b5102e4cec66e43df8aee15d42a9842d1a4d0a7e14f85f9053e11b4290841908260ff42bb85750c6235d475c803100920f7c41688212532494c77e4631897e038a236c29f0aa215cc2ba85111a690a7e2a885770ae615d42368581053e34546928cff090e122469b925d149516062bb85751a2e349c6808487091234ec92e8a4c853f149c290846d0aa214f400080e30aee15d42c085550aae0a7c31883d519ed18c62a8846d0a420004071853d0a4e16042aa8557053e10d431886570c7e114c6c246318ae211dc0e486d50ef10a7e1e885770ae215d468689bb1a362d4c21a86a518e6498c568810f053e51d423b81c90ef10a7e0d185750d3e0a3414f93a5195d11b62a885730aea18c468b846d1a2918c62a883d10aee15d46fa85210a4e38bc2368d271a0211ac3188d55090e34ea6aac57513a200042b892631aa918c631880e288db14a4290855101c615c42c18e5508da177c2778631039939562ef83f29c5f169c21a83f29beb15442bb85730ae215d46928d3508d6160492f85a70c220fe4006924f26261b540cb82430ef136ee2ef84768aa315446fa845b24bd352e26b8dba8aa314342a84631897e352a2a8ce55086e038c0008df51c5e149c290857109ae12fc6dd8d4b0aa23bf422989bf0c61395607180011bea49ec717c5270a420f442bb857108b2154c2ac842d139234cc26b84bf0d4a3bf46a58dbb18ee211438986e51d3e526c171869f0b75382ea4d85ba9bf7004c012811c8c6300fc1e888450c9213fc23586309beb18246fa8521086610d46fd84530aee14346884dfb9b0a038a6c1c3ff081a3b14a5e8d829beb18247058df501c614342b484d7032e37326face0b1bf637d2705c5770ae610bc2868d2c9bf714342b98d1d0c4a30e26fac6090c2215dc2b9850d1a8234b421785670ad21e0c9474ded84de4f1a001c5770ae6000a6c9d47508e211dc04a80cf005135be3c485849aaf35e42678d569adb371c2678f089abb131c26a8dc0909318242dd4831909220c210eced7043a3b32173c2e71dbd354e2bb8573011a180c21548718aee15cc2ba8d3507ca34b242fc65708e921163628d92906b0fcca568d7909ce35d2413c847106916f600c811c892315cc2ad85611a09123e007807c884b02540584003906220b441b8821084a000c1eb421da86a36c20fec03b286100060718d6d0b3e00042e585cf0b7a20840fe9223043a360c2298e0b097e35bc9218d74843b14f441188471042488c3eb8577097e0874229848f0921108e0cb93a0843b167c3ac85770ae606b43a78ee1108a209c789866d084a108c4388007011a16543f78e5504d6207c7178233043916f62de885f00624a1c25f92991089217e6c18d5d006e4a620fec1fd09a235f20fec821105a16842bb8575097e132c26884d71e123be46e393f503fa3b02247c48f00a7034c6a9400181c635b40008053008a173c42f85770aea134426b84bf1bda208441683df1cb23ae26f6c453294638046c594351be9000600092ed0b9e37b426b8d8a9bdb217c2298001104e354e333828a90bf000477084bf108a528c410882d0b96217c97684d71b99217e2bb8575008a014c1ef8ec4908b114478e400181a616842bb85750996134426b84bf10be114c6a98491108a211c4168823253200041ef85cf1bda362c6fa93f51bf5217e06985bd0aee3c0c78e885f07ad3c76223859f0b963c4e78b8edd24863bf2781c0371dc3172c2e78e069d8f039491d4eb380a235ca6e9d509023935b61fe85a50b4616842ce8571081a102c1ff8d6d1af23af46a694bd00a612fc779961709ae13446e092ab1e1200ec07d85250052032c0e6818d286135b62d0859d1ba635b425f8d7509ce0fe4749c0192585374e6e98e59097e3ae272cc4d109ae3b04a1a8daa9ba7167471684e7097e135c20a8dba9b0b12fc77e40e39b0a038c6e9845108a6111c78e8f231dc2182492194289c67023c04a92289c1715dc2b985ff084536160718dd31b0a13347894d8581c6374c01a955d1b0a528c94c8e0b25b63c8a6c2cd852aba15dc2ba8821105a104c20c8eb29b0b038c6e980352aba3c0c7898ec70b7a0f5c41587d50b96173c7918e0b0dd23a4ca2f8231059608dc71982491b0a01446b982591cb13c0e07184cd1ba53b1e0718dd31d8e134c78e4ec781c6374caae84c11e0615dc2b985752cc22084411882d108e123c33396472cc63b1c2738d010aa633fab31c5770aea0f742eb85faacc3038c6e9955d006a4a64791845f2c8f15d4679850d19dd) (ReplayFast.packedGroup 6 0x17ec3c387792cb62f5c1e18c431932084c629447b8ae606ac2bb86fd1a5910c62b981ab1a0a15dc69683d3000210c434f8476886315cc4ec85771a5a15d469a814d0002070c06386c909fa29443b786c5091211c42dd842f1a3906ae2b985771a5a21c49e28c53029a15d469a93af1932000407181ab1a3a10c46a0848b14a2031c23b876f09fa56d45eb821309963892218c5770ae634b42ba8d350cae58aa0d5c5730aee34b443893c518a615d469a93af193227641e984310356070c324813508ee568420d803b17ae0a7e1098ff683571b24918876f0d8a11c421785ba829b15dc2b98575053e05340d58d351a5a41d423d84e708e256e432b828488f70a7c0a685770ae606ac696907508f648a406382808c6312fc6a5447b8ae605340d5829f0aea34d42bb8d2d07be21c432b8001195d0f7e23884730ede070c27f41ab853e11ec0d583df0826160e23884730ed206f429d43df88f60a7c2c18471053e11ec2c189952b720f4c0a680010cae0f7c2ac8551094251d44ef88a9091626fa2a8c5750aa234ea2c1c413035515462ba95b9132a29342ac848b1a2d0f7e1e981ab08f6053414f800101c615d428789d11a7a51d43528c7b082615d483a95b908e629340e180cf0aea2b9462886e908320a745e98b21192e01ac1098d62835711ec0a6829f000215d40d5855107a6160c3188d3d13c60f7a318c47b053e05340d585510b06195c1e980010c6226542ac85810d5a0f7a318c29f08f605340d585510b06195c2ba84e71a0234ec2438d170ab227ec23045838aea48a423881bd018e139c5268d3d1a0212249968d168aa306ac23d814d053e00042c18551079e28149148631037a278c37c853a940b11ec37ec0010d3f195cac345838b0615d469e8d010df2156429d8d17037a121c91486571a7506ae0a68513053e2b9c3d98001029a11ec51785010aa20f3c34f92290c62031c4d989851152122446a89bf0356156c47b469f853e11ec573855109da0f3c3d9814d0002068c3b48c550dfa26cc5a58ca928ea1a7c564828d021e559a37ec001029a11ec14f8a2f0a7a2b9c3d98551079e13b43b48c550dfa1c242b7853b07e214042468a051456261447b81ab11a928ae0b3816b079e029c01446fd8cae1da40d189df19762daca3a86fd15dd28163b481a311522814515947513e61bf634f810f0df92b9e000829f029a11ec1e9851309ce128423895b90cae51d44d988a9091a277a51fc4712b72195c526848d1a7528be2c1899509ce144a4cac47108e61da49cf45838a6614d43b493a888f7053414f80010aee15d469389c913961b0423d85830a6614d423681bb0bbe13fa2c1c5750aee053469385831a66143c23d8adf053e14042508577264a32cc67d89cb139206ac5af93370e02595c90080a927e506ae2a781aa88f715dc0a685751a4e160c6998adf0a1e33ec4e589c90a0200042b8853d08f6128429189950ab62d7c0d58cb3077e28bc372949b0bf528be32a8c44932b05342bb829f0f7e038a0d5c10f035511ee29e8577029a15d469385831a662b7c2878cfb053e140423d855b16be043c3d981ab19651ece0b6934c835706a40d181ab070e05d420687b288f705342bb85751a4e160c2878cfb1396272414f80010ade344423d8c550bda11b22c1c577029a038c14f858310bf15643dfc21d1a211e661ea8cfa8b071be42998539037e15d42bb8d27094213a437c89cb139215c4372873d291a1de21efc4a128e9053614f850d0a220f7c0a687990aee15d46818d2b2756346c24384891a7e217c527414d8f120f7c98f850d053e14042bb8575029a06c40d981b50b0614e429a87670ed212b43749229065e2b6c5ad8cd5192a0cfcabd414d87be14443c4850d053e15dc2ba858b0aa605345688ac515b6121c2448ae710be27ba0a6c29f0a1a14443c483df263e162c2a9814d0aee15d45a98b4916b6121c2448b6710be28020a6c3df0aa6038c352850d053e15d40a6821d18e50536000851107be154c286829f0a02038c2bb8575029a0dcc1c38393193e26546618cd5132e33349c4848928ea11d4517414d821e06a40d181ab0aea19d43df87b5029a103410e8cee87bf1444286829f0ae606a40d1874f0aea33fc5718a3f1a2a0f7c2b0855f16c634e466e83930cea1ef498b47998f0a1e62522c4511dad28fe2ba85730aee349424384891a6e217c52547998aaa520c3cc49c5816e1de210ec451097e111c26b821c8dfb0a349d2463188e248a427383ef037a11b429d4551aa7211c2236c6fd0e0216ea21bc65724510a7e21b850d00020f4421b846d0aa20a7c07185771a2215cc68e89bf0c62139c25184a11b26135c268803f1b8d18c625f84d11df11546228829f01c6114c78b84bf053e10dc23680011df218246eb8d510ae213a4295867d0c8510de236829f07a2000407185730aea15443188d171a6a274421a8437138a135c22884bf1b8e3be422980fb1e2e00fc01493850c852716318857508da345c1ea8d00937701ac5e946318a221544236829f07a2038c2b985710aea135c31889bb1a2a33bc21a87890daa162c98681b7147e123468c86572cae1bf43bc46318ae615d43c4858b261a077c1ea8cff169210dc2a693491b8d1546236829f0aee15d468685750aee349c3c48511261a33dc2448a4488db18c42168bd1053e))))) (q (q (q (ReplayFast.packedGroup 6 0x15d4001843b02d60f944e883e702ce0f4c00080e30ae20724237829f25921a542488c7b0d4a4a5469e4491853e000c0658575087605ac1f289d102ce0f4c1f480fb0052010c23785710392041c000817307ce11b4071814d087206f429c853d095a06a40d1811916ca2b949488bd30606337c1a483732c650a7e000814d02e610ec001816707a6031c248816b07ca038c20b85751aae26ec572416b82ce0f4c00180e3029a05cc21c9075087600042b885750836265423884730a4a1dbc3bb8657036a070c06592310aa227446288d3d28ea1a942538c7b272e551c5e992cf053e325a0b3c0e3029a05cc21c80030b06038c0a681730872000c318843b000215d41e783e507d20f9c4e8846d0a7605ac0b3803f005112462ba88a9149a0f942508a04800705cc0a680e3000610e626584bf09a23bcc2908f08800715dc071814d08761d640d180031a6617e46988bcf15be10e419a8cd921e6188c61644398aee33641a484cb1d1110ce1cd8c2c800715d42bb8d2702e610e44e489cb08760534001841b0bbe000425085bb01c610cc3df44398aee00040a68173000610ec20d85df0aea349c4e489cb08da14ec0dd81fc8007038c000814d02e610ec2bb89cb139215d46938571297a160400184f909ee18c40dd81b3038a04c4422853b08724e5a001c039000205cc21d85770b0215d469384a11396272424881bb0c92000c29c84390be216ea2c0c577139627242f8846c800715d42bb8d27139627242488649026a038c0a6817308764ebc25185210b0234cc35185f129ee01f404f857715be10ec1fe814d01c615d45af811d043a043c7fb8db11b56000c435458182e6038c2bb885e892305342ba85772c26349a219c4330ab218dc230443b829a15dc21d8cfb138e177c2bb843b19f615d4693814d092213c6360955489231264205840d106910ee0b9814d00021d642b881a30e9e10ec1e98581094221c44d99475140a13c41f7846d0b7610d483a9229189a06f40e480c70a721de451d87871a12122c6798491265a3314a1395e72bc2186440986170fde4db2502d47508e211dc21a81c30d9216ea438c14d10e2271e20583ff1d7921c621d81730b0212841e9800107de271c216843510e216ea4e3c40b0b020fbc21d84f102e60f4c0a680010ae235342068d790d3e48a406385fb0f0e1de4afa846c8b0305cc0a685751a02160421689c71407177c50149c78aea28fa2c0c5750b02340221dc1730aea10ec68089c7085a16062c085df029a280e71689f1881610346bc49c782e600044e3853b037a1a7c91449c782e615d421d89d113a600043b4846d0bbe11c221dc173029a06ac21d876f09eb1da423593e709f510ee0a681ab07de0f3c0b980010876070c914842d09ea11b44d9887187aa26fa27ac14d035610ec27a83ef0ae207143bc80010f0e17ea21dc14d03f906ae27c84f703861dbc23b417382e606ac0a680e30ae615d469a86c109ee2bac4388d050a1212fc7794173829a15cc2ba8173138e10ec69c49c7835605344e2d57f0d8255ca1e4d35f079126f69bc83c88dfb58742dd4173829a06ac98d87850b0a4f6491c853d0abe06cc0b981fd8d8213ea0b9c1b5036206ac0a680e30aee15cc0d481a30e9e15d46928cdd16c6292c68a8ae3091634dc0b986570f7a48a440a8d89208a047c6728c3125de32d20d5c14d0ae615d40d581fd0dfa34e498d8785095616149ec8011003e157c05746fd829a06ac0fe843b8f1210c62ba857319ba4a845b1839308621ef440a933a886315cc2ba8ae30352068c33a41fd829a06ac0fe85770ae606a40d1847b07ca13c466b84311a5e55fc3c493df03be161456e833516ba14f408783932c6510c62b9857703fa038c000814d035610c423d83e5138e13c41e985710f0a02dc2c292390abe06dc68787790876087223dd57f0366584a218c5a9086248e43af84a907d6549a218c5770ae615d40d981b525c634941f3865f08ed07f60d5814d03fa1e2495084310ada1612218c57303fa05340d584a508621e2491c81b707a615dc2b8857508f633fc67c89af0d82195c420877888f715cc0fe814d035611ec25284310f1248e40db80010dfa15dc2b98d0f0912291a37ec3d30ae615c432b964b08ee12a41ea84f107de26f44e244318dfa341c2188cf08dfb1bf4529848714811bf6244848d1a3d07f60d5814d03fa12963c493d883fb06ac0a68d6f035611ec0a680010aee15cc2b88561094a48e40db89f10dfa2b745ae8a4714061424087806d1b8207f46bc46fd8cae1bf24f8c1ab029a12942af856108f600042b98a0313e22bb45028509010a35e2501d239036e06cc2bb85730ae215d467f8cf90d82584c37e93df07de1da46dc49f1829a15cc2ba848d14aa292c5188a0313e21b0428493df066a55ea502cd0714a601b457646fd87a6592c23b9229095212bc1f7842f004a16ea252c789035511ee0a681b52afd10c62458a388357053400080e30aee15cc2ba8d351a5a06ac682843107e20fbc278847b0dfa072406380cb14a212346a084a5002212bc2b887872c9512962b989d90aea34d41e985710052129408280fb0b7635744428d6d1a8615ac0cd86a518fa1fec18446fd8ae606ac68286fd07aa347237ec5770ae634b423d92290aea34d421884f107de06ac4ec83d3000215c421785bb0d32) (ReplayFast.packedGroup 6 0x15dc5af86a10eaa06a40d1874f021e1b845e781731a661ac463b811f068e367a0b9c433035503360068da88157000c2bb80cd01c633ec2b98d2d0156156c688855d1a6614f400086a10eb21d543a78cd90bf234c43108719253a57b2071c003087503362bb80030ae634b4055855b1a221e642bb80030aea143c69340ab8002000c2bb85731a5a10c40b1817301c630b4066861908c206b412c825d01564ac47278e3d032a134c6ca40ab8aea15dc69389cb1392028c05586490ae634b496384310ae21c149f084a307ba0a7c1d383a30d6d0a7e75484d31b4906b62ba85771a4e27242b98d2d13964b1c05180ab0c92058c2b8829f0e0a4f8425183dd035a4e1c2ea82e906d906b60d68e0087bb0efc05580a32ad6065497c953b27910a7e2bb8c2d256249347008ddd04b637a40ca81ad89a6362a066c5770006272400085731a5a10c40b989cb02c6038c96385bb035a49342bb8c2d0156028c2b98d2d258e058c4e589c90aea349c703845d266e14d499284a31966094c0148ddd019a08fc62740e382e615dc00189cb139215cc69680011a220a7c22380e30b4e49ec52240e388da038c29c41ad8002000c2bb85731a5a10c40b18173139627242ba8d27034606b422292c7014602ac2dd8c2d07ba117499b8535264a128c65982530052033466c874d189d0f760018d830bae15d42bb8d2719f6528c1f588211d8a20b41ee446fa90a11ba21cc1e10b0d000e00180010eca1d843ae8571247910c6347869129310fbe0b6870506d9000e1f780030aea2b9400183ef0ae615d469a800108622d942488c7b0222127c69e921526ee351c21c449f8aea0fbc0018001092231ec24f83971865127e384857507de000c000849118f604442188b650ae634d40b986b70d1e1a4424f93592932195cae98d171a7618846e681991d5d127e2b8868f0d225904a4c8d4703323522248c5750ae634d4350875503461d3c3588d3d19be124424f888f103a21ec250c34917a5127e38e871b0a7a152c30c8d17085a1182248c5751a7a0e4461944318aea10c466f44398aea27444e985731a6a15c437c965d2cb61de464b86d30676367a218c10f02e215d44e889d30ae634d43aa85710352068c3a784391a7a1be4b2e86b118f6047c1a28d471b3e1b4c3bc43ef800600042b981a30e9e15d41f785110b0a4a849ec853d092210c45718cdd16c634e43588c7902f70d140bd44918a7a000c00086a10eaa06a43a7857527561554248849f14ca2ae44f7839327464fb224fc00300021d540d481a30e9e15d421c8b531402122c2fc8b66892315d468d8a4f091617e469f44398d4206ac1c9839b18250fbe001800107de1b7c98f80010d421d540d481a30e9e15d42c285550872330c5a48ac51a0611ae1c981aa8873280c4e343ef800615cc2ba8cff15c614240a692a127b22d8c525810f00da370496a8d788007000c0da81c30392031c1f78439000215cc2b88a5108d634142468d410cae590436f846b0d8213ec25780110cae57044f8446b8d82143c91843ef800606d41f784398a1a48e21f7c439000611ac36083ee88df33cc51d848b1a110fbe06381c9038615c43bc8491079e0fbc1f2800108de1734236449189fe14ac238446f937e26cc24488a888d710e4216847107de0f941e78003275607242b880012c82033c06381c30d821de438086df09f6148c23085d12b9616ec4f889b28873000c0e180010ede11bc36f84fc853f11442298f168357153c9d186748007000c0a6c6df0001000e00085730aea000c14f876f0cb6198c0a686830d261a440d584fb07ca11ac0d992391a0a2bac2848ed31de639b4079849f109a20dc6a9944b1c9505363b795532a4e0f941f88001029a1734a3a429f800600042b8922908ee0a7c1f283ef07e205342e6800107a215c42dd8611085e10e491c81b7247910e62b98d051a3a27c424480e514a105362b98013135e27644f893d900fd038e1e885d11091000e000857101c648a423b83d1085a10d41f283ef02e6000c0a6829f0b7610e433f86ac8873161429089c4853f590434884388007038c0b9845308ee0fc41f783e5245210d421683d1000215c414f80030b76124421cc68d038a13ea001c013000626fc4d493e900fe27c214fc3d10d2214842dd8585137d0876360877882e71734000414d9e1e12d42628efd0a423c5a071c0010b9a00040a686910ede554c32d865f01c616ea0b3c453088e3b720a6c76f09ea06aa071c65b0cbe1dbc0f894cf01c611140a693d92542571a0a6c1f10cc600044af897511aa1b84491834104263852071c76901c606ec0d99239137e10b4916847281c7195c3b7923100064eac4d989df091a27c407288a8800726fc4e089a927b21234453400181c600040a681730006059c14f9239036a087421c922908e60f9434f449188da1de491486c5086a16ea10ec003029a0a7c0b985850aaa154c950816701c61b049ef8335043a15dc5678d1319962d44265957a843b038c0a681730872087221dc9c7297a27c21f3c7610ebe58a214fc7890005059e0018789000605340b985850aa64a840718167087208740d481a30aea33345a98ad107264cec9bc867482cf000c0a681730b0a15542a993d90aea293c68d848b091234fc2fc8d02800705cc0a680e3000610e40b39545245105aea8a811e82cf)) (q (ReplayFast.packedGroup 6 0xdc09182050f9e495c0fb824300123c4410c874d0351086612c870904323a8c1a8871703fe08947838ef10d123b4210cc3bf1905048e0fb824300123c440e281c9036e06fc15993fb1d0d002600494091c91002610c8ea3024637e401b84d71b7e134478384bf1de203eca098e6b0e321a1c2e08c4303d2180412c82050f9620bc3fc859b04ce51a40048247042a0f045b94267988607140e481b7037e0c3c74382ef27f108660918df9006e135c6df84d11e0e12fc77880fb282639ac38c86870d42170430c8c4303d21db41df876507860dcc389825d0b7e1cfc3e587cf0ff2495c1338ed11c3e392430083510526166c10c8c48824712fc77894131cd6135c6df80fb09a23c1c3508619188607143b681c90eca06dc0df81230e7e3a8ca0493f9032e392417983511d0e0c3c596471985820af438c8df88e9b114c773471982463a8a386d24f1bf11a8e25f84d11de21484783468d8d2e0ab2335c27524f919a61ac82ac88eb078404a84750ec21ddc32f951927b106860ee819c81bb0f9420d40d781ae068406e466195de2b5423e8ade8c6306ec1b6462f8efa055c2a4851e8baf076c05e92f128e102662ce85a90d6d025e126809701310a4e34383510525161e29184a88b0747f443e45818d3a09a22bbc98f131a00a22b8c1d9271d156e8d5947b23651546aa28d548a7716cc2d2864689eb13d4615837b180913d61c883771961138e3118dfe89bb554c27d81cd01f6030224fc465093d129e2d885a30c7d12460f995fc891f4ebc9e394e688d70f04097951d08771b0c19744338866413c26091ea88671334824429f83b2076c4f941a98c0218ba084c1091c06173c10781091c0606a478f82ff1cfe37242608efa821304242198eea82130a7c6bf84910b92042494393f1105608dc3ea8e8f04920abc3708f1f05ae0b4c16094471b9110ce2bd857f088a111c9418ed8853f03942358eeb0afe52f476185c9006e04246a785790afa15c42bd829f1db249c4a1f92831bae39442fe84451e32496c1eb882524ae3a0c333866b0cd24fcc20c8f0b0866293452884db09ba1bbc3e48518886704242bc857f090a30b214fc46b1dd615fca5e84e31d85082600b848e8353135c25f829f1b9104267758209094e35fc08484331e3213d412e8eab03523b64227857d0afe118421d81f9046608dc7158e8f25f60bc4761846518e113d602280471ae638aa21dc1a91db210cc78c844f08d6501415784a71afe09747558109041256ac069811b1dee372415f8c071ce510ce08493bf04ca06a476c84a71afe11ac2e48037041209bc7158eeb0466011c223843b250e208441587d70f46086c03c833b0dc23a3a084c1a91db2129c6bf846b0b9200dc0f3857d0afe394412c8257011a180c78c8eab1dd6111c24f928708ca20844158ec30f464bec7158433008e10eca5d80790f1a0abc0698109023637220d4c20924e2394412c81a90e1a3c62253c57f094e52f476144a788d615ec77584a71e32375c76c84e3888e1194a518821105a488c9988e2b0bc2014493e8e1d04de3942253c0390c320964728927101260394a79449187fa15f42bf84031caa3b0a235c57f1dd60ffc2068ec3297a35fa104cf1f0412394412c82571e323aac23582af05ae0b046e492751ce511ae728857b1bae3b64301808d1dd63c7c2be857f08d638ac97d8ec308ca124401c80e500a202041fe849f888e32aca5144919dd615ec6eb8ed908ca171c0fb8d7f080e111c655946288d715ec6eb8ed91dd610cc21dc57d0afe111ca0283fd07fe10347618e3b1afd10ce1198d7f07d719fc1eec0e50515082678f84d704110a7e7488efa84133c7c2e382091b920a7c30585cb0cfe190c222860b0126065440f94a727423bac7158d7f01a6011c119840d29750a7e1048dc924e2024c01f819508c202d2104c76b0ec63aac3a0825d1e3206b630581ab8b9619fc32041a984b2095ca058f188347068c80784bf2015068e26b84c122b505ce0b181df0aae06720b3c6c109ed05363a587490936138c28d885710a1038e3ca814e81570f0c330877880070b949284001829a02ac00180010d421d542bb85730352068c3a780e319ae05cc0b38d2f035655fa0b3c0ab000600042bb85730abe1cd4687928302cd06ae56e81df08d62d720b9cd6f0155038e00085cd01560f7407180030aee15d40b9957f036606ac5ad92e3168d06ae05581ad0006000435087550aee06a40d1874f03564b8c67e8cc108d62b0a0d5c0ab035a000c00086a10eaa15dc0d481a30e9e15d414f417381560f740d6800300021d542bb81a903461d3c2ba8173035633541048b5a87bb155c9ee42099a561a8410441ab80021a34348868f0b5e000c27d81bb0a7652e429b4173815606b400180010d421d542bb81a903461d3cabf81df02e6273447888c908d626420b9c5750e9e068c0d485770eaa000400180ab02e60f4c0d6846d035616ea0d6c7850aaa16120d5c5750e9e068c0d485770eaa000400180ab02e655fc0db86a10ae21e242c285210aa606ac0d681670c0a1de4360829f99aa34ac104c46b15b506b66658d1308d62b3a0d5c0ab0f12077c0f081b7000615dc2b8857516b627fc5a886c109161de43298b6082e755fc0ef81b10d4205cc4e28cd51a562b6c2358b5a82e7155410440ab800600042bb80ab15be) (q (ReplayFast.packedGroup 6 0x205c4528ea7136a4fa44db48c780d6230a460cf531147576c4b3891303f224ea439c5a3002a487242cc5c129ad20fe2e482008f1f1e3c03c48398ece1d7437547c78f0257a23e1c8c7122d15de28b8428843f176410f454587a6411426fd051098247b21efc3df133d129e1e783d12b710f7e25383df134e009c00a83cf07a20f4c9ab87850a8a263c4cd84df13164f6428595b92636230408e8997132647c447544df87be269c253935707fa1f0a253c29105120f7c4d3801d002a009c01184df0aee129c2af899e894f0f7c4d3801d002a009c01184df0aee18ec25344df89be267a33ac5012915137e22289f307bf267c26f88eb0e120f7c2b089c6894f0f4423043df87be137c475890f13361c244c786751346188425389a30ef60a444ab83cf07a256e493c88a2894f129c4d1898f07a256344c9467589be23ac0ef87c687bf137c47581df0cea0f7c3e3cda30f850f7e26f88eb0cea263c487899b0e120f3c1e883d31346129c310958d13260f7cadc89971146126c24591d88ceb23040eb80a91145137e4cf88730522255c1e783d1126e268c3d689970cea266c26f930511462164a98883f131656e498889928ceb1e242a989d089bf055c2b981d30522255c05d864f0ef621cc22283bd079e0f441e99305093655a442c88570cea1f1c3fa883f070e137c94f947123860e6c41c493790e627fc4608533132605c40138015079e0f4c9f593e92a62154c286898b023a266c4cb810f07b640ca439c1712ac114ce1e783d113950a464398291134e27344be8533134611e44c985a30b620f3c1e889370762190431191a5235a11948d949cd92fa21cc14889a70a66268c3bd88eb07a20f4c3d9899b0a9224dc31193a703a223024bec29110e6269c475839b126d14ce13f853290e70a444758479132614cc013801507a20f4c4cf93570f0a263c2a2899b083e1f0c9ec850b118204744cb810f206d1f0e4c783d5131515162aa87c2852314cc13f8533126e0a444d389a308f2264c2d185b10c820f441e985450f66266c054898f0c460f44ac64545926e269c4d1877b0c9a25f41c280a9131e11f4a39854510e6266c43389cd0a7a1c7a148c53307a254544cd893708f2264c13f89a3052202a44c786252b190a462d185b10152190a133c29104cd2866191822c92ef0f3c1e98129025625dc13489d28e3f188c38f4a058b4616ac2fd4a03889e474a3e1c3d107a6367233ac85d0f8619d446049f393e6269a500c6c12aa514ce2998023002a02c2299c533133e27fe9be8023002a02b24f9c023002a4c6c057490f8aae2732421c5110e191eb6360850d2aa514ce23c8993134619344518485017a14cc4d3877b121e27fc97545338f5a14cc4cd47ada5ae228c48789a308f2264c24280bd133e27cc99a88430f5a036c4ffc1d7118127ce013801d0046005420f85770abe0f4c7df84b91f8514ce1e883d30df214cc2aa899e88f3198c1e783d101a211e2487c8a3118201ac48749f1879e0f4432b847893df0074a2949e9a3d212fc8f9474793d21d1c86749e984ae09748a249d1a9064eb24e6c1632759272e32b8470938f4df4aef49bb853210ea4d7c699095126a6a7e830a932b0e4c0e248c9838a56bca0048a78a9e2d52447d18d21820b148da487d90fa0b4c133487d90fa3fb415e8fda90fb0aec16a908090e31de4295829290c7590c249485fa08613048ed484d868a0cec5d048498c0a181c3bc48378d9a533a41ad0511fd20b04806480f859a0b148de47e5965229a40898aa08f9f065c9ee4105820a48fa3e4c44f22f91efe3c492a083fb04c40fe47998d521abc2dd4797a72a1e5626684cb205d0e661cc8ca48eb304c427d47558eaa413c26590568eab133426b91f48e9f0944126861306d91d3622e8e228e33461c22991968e1b1e142af85848d4754c403e4689818e10da2ead099046e3e7a2dfc7890a1a4f622cdc59b0b7e282403889e88b7f01bc0368a6a8b372de450c806b150d14a6366952e8a4f148434e43a187ca35521cec52902dd0bfe308852708810bce2f99262813b027430a82508527592c257429185820b4c16b900884cf099c15f82d122a5099e81782b9201d086698e80d683ff15249d341c98b3e16bc35b41c5964656bc1bf8b2e82473184635837717ed002612e8bf6800b002478692db04ce001412182fd043100161488df9024639ac75182b900123c3413385d1006e172462181c5039206dc0df83c304864efc724835104ae07fc0028ef11d0e1a4417b86b6852337e40918e6b1d460ae413380370b9200247868c43038a07240db81bf07861c2412193bf190e39243e8835104ae203c0ff800507423bc4743817101f60bdc8fc42679e2237e40048f0d04ce3a8c1ce84d11e0d099e0048f0d07864efc72481231cd600dc12b886306a21f2c41782251da21a8c6eb4219877e500a091d4131de2048c25f8f108247504c77883bf26f60862004c3bf00123c440918e6b28264dec7788219898236fa091c0091e22502472482190fca1e5c0918df904ce0abc9c342678baa3a8c1a88c43038a07240db81bf270e0bfc17a8dbf1d0e03b418782908247086441787cb281239242e0803704b2048c10242198e1a502472485c103ee00dc12c8243024608143e8880f043205c40ca81971d463c1c1a895c48433502472482590b82) (ReplayFast.packedGroup 6 0x489400a401d8a66005433385a30b56235c28885fa802b02042fc8081004e036c011806904da007400a808308f109b603f83cf12e2229492e827f1356256405f8651042609b43f9880527ae26b43d689b48103281401388ab2a622782013c0d325ae009c2fc8027015e0f442dc402781a6008c00e8069002a0204013847912e104b63d48544804f02bc00a801d01a602042dc80db004601a42d5822d00fe16240968f5d0426256414886df004d04b60578015003a034c04085b90dc60f7c013c0af002a0074069808100fe009c1e981db136a1eb446189ad1926054435d8f390f620474427890f025a26c22c4c023002a0074069808108f302bc2dc807f079e1ba43e140db804601a449489070b62227423c891301b6120c2c440db922622cc03f80af02524ee40eb87b70f52036c91780b913e2246a2d8c995079e497448d80af003a005404185b90dd223b2011c0af00c216e401185110bf2278223cc5f91251008e03484790b6a2814481801d0b5608b413f807f004e008c2d88015122625c44ac821325ee24e4128905d0cfe3f8a2dac0af00c2228a23cc5b511662264461406980d20054057801d08f2020c451c6e90b7116d62da88a500d6244a2dac07100da22722a2c819078911e62fc806907be0d2c1e783d304d201fc05788d913aa25ac0ec812b07a216e42a280610712516a034c53300d228141e8c51113c101a61ef80690b6a15cc960847925ae0f3c1e982690bf2228c1e888b700e222660378898916f01fc1e787c38f863e2a1e8c8c3135a04ac1e845b5a5ae0f3c1e9826900fe16d42d185b10b56049c0e189f10bf2228c1e888cd1132232c461806f11a50f460ec83d100e201ac45243d180fe02bc1e783d11f163e340a887b70f521f0c4d58465245e2292451d2d700fe0f3c459889d1226228c475406980d20f3c92e807f003a005445b894511fe25042fc8083127601c446940698bf2005400e808325ee034c03f80230b6209fc33f825125821a8c4818913118644444378069092f114c24b92989207100c03f83cf081a45d2476c07f079e0f447c58f8d08ca3e3a475c06d1f15234e1ed8f8a8f870ffc7c746a3ab023e5a299c0af11d9095635d812c80ff095403f85b50b4616c42d583cf25ee1a8c45988d70f5a14cc46688cb07b61f0c11a806f046e226447590608f8709542d885ab00fe168c2da88d70f5a2334351853311960f6c1fe8015003a020c1e783d31f5a126c1ea84b911a61f0c2a98fb090770ff42fd46a384aa0ff450245898a66246a12ac07f015e007400a82551186144435185b8894f1cd4323425591ae01fe03f85892a620954489834907bd09562c4807f2a62168c2d585fb015e24842dc858900fe129c3d6883b004616c413f825507be0d2436f890b1146240c482823f11fd2486072807fa5ae02bc2dc807f0a2216261ef8349124901fe140801d002a01fc1e7847905220cfc1a492bd0b122274489848307b601b47d5491d8ed21d02482c3cf07a644cc25f913690770f7c19f8349120e0f7c1a28349120a24741ef8349069e265c41d491d879e0f4c13483df06920f443d980af01a6266c2318921123a4b5c2dc89250a22244c451806d09363eb24cdc3df068a0d241a7899b107624124cdc4791235265e44e827f0b4616ac2fd8995aa6224922b9c6c30661038e2b980e28f1f00c43c740e3821e038a41dd2c112160a6441d49938ece1d022a3c1570a8e0e3c28f497d83b257e2096c49b0259259e25f904292970a641824589879e0f4c48e8269120d02be2808a01015e14042c489d327ba02bc013801507a604748fb4589815e14046b78966815f252c2c48967015d252e2c4894b015d23ce1c9862e8b13140450040af87be25f405789d713a6157c2c440af93a623cc1c9877d0b6216ac2d185b5119a076429e8501004e008c00a83d3023a043c8228509268a26b44e795310aa602ba2c4c5010b125582345c4cb096a464a079c68b01e5263e1ed934e9297252c28285031185252e28095311295262e25a91b892fb14043df89d292cf141446b4957a84657824a5c3cf25ae106a49bc77d078d245e0e0877891db16e407292d690770cd411247e38b92544a112c6c3065903ce0798351052e1f8c1124545a5ee1512215c16106d1002e005883b085515162a283fd13de16e2475c27f2581232616982d120a123064ca88c88a8b23042da85a30b6216ac47585450b12252a2a2c5b50b461adc01380150a8923ae2dc8023294d231e8a582c123311516090854491830abc2da85a30b6216ac1e783d1118242c485390bb08ca250423884730ec206d491c894a9183008c00a85b904921f4c41494a3088a4992451c91d07b6246a439c5ff089e18aa2dcc3cf238e16e2318c299065a0cac3b386308b73576c2d1887312e216e492685a32bb616ac2fd867f1146244c013801d004616c400a88c300d6229413f893912b2094410990df20ca0964886487390e6228e1e88fb9079e3ebcaed85a30b5617ec29995fb1f8121ce43992f70696576c4518913079e0f448bf91770b264b0423c92731355228e48985a30b560f3c1e882372162429c2fd90bb0a6657ea439d5db10e6228c4608967118e576c46183471225231e1e98873218612fc46383df12ce0e3447689b90b1226d2463c87307a6430c4b383df09820b6c4898803118e)))) (q (q (ReplayFast.packedGroup 6 0x226e0ba81ef0b6607c40f9905f21ae09640d590f888934a2405c441fabc222a21a9c77d2bc24cec44d417591a60d4c451841f02e252844a788cb126a24cc4a4877d26760754378815527d6206c40a853d0aa61f0440888670e3a05d44a384c30a35107e1a980b904ca0a0c470937d12910d4e2248353083a02e413288d3050624f44a38689083e24fa469c0b904ca0a02224c93506a6228c05c8265129e23f449982810a7624f43be837b11a611242258a35237e25242ab88e091a707bc0f890f7213208cc0728f9e86a725241a988a3126a253c470893306f607d40f880b911fa234c10989310a52250c1328283002a16dc01285a50b6616b43c5937d263e12bc37e8947093646a2469c015017209942db85a50b6607c42d690f505064df4a4b86fc919b580c1e543539292253c4518171294202e413281f503de24d4499877d26761bc440d8813102a1f04403886706a6232c14093eb0a7a4bcc38e810705861a84184892e919702e413282829147253c0fa81f306d2058447088a3072624d2451c1f503e60da40b0807f114624d2461d0d704b2417a45cc0b903de07c40f990f9213e44bc072823f1f4e08cc48448b783ea07c40f9836b06d21d9ca9248b3a1ae417c12c90f8914b02e40f881f3047e0e1486b47c380fa1b6e0f781f31ee23d2c12c867f1f4d12460f781f103e6435c119906e88ab02e40f98385047e3dc21e8c23520c90b6e1a581ff83ea07c411240d981a60a2a05cc0b907a2248a05cc3d103fe07d40f881f305b6196413e80b9037a070c22a86db129226740ed80d90f52206424889e32c7a26141bb83c5066a0cf419589748f73478c85e825922791b6e0ff82db04fe0f44454445583fe0b6c13f83d1115207fc16d83d108aa272424185f913651566b1e83aa89231df4b1c42db83fe0b6c45287c3116616cc2d2828b018a1244321855901ca581c3dc819b0dc251ac36d48b385b60f444df48a587a226fc1e889df07a207fc22a95028f870b6c2d981ff0516156406284910ed21d842d2864307a21b8439f80e5251a1ee60f781f1221d15660f781f109c7039443742db85160f442d285b309c60b6c32089df03fe0f442ac894907a2188c4f145598f72156405487c28f7301fc328c0a9076115660f781f1213e43e411980e51f4d0b6e271807f03fe031424887690ec20f44032855901520eac3a086a1133a07fc06284910ede0f440fa81f113be0b6c19a8343067a0cb44b242db83fe1f0c1e88ea7102e200c328894912d207e416d465187a223dc4b4810d11a9193eaf6930f1d4d138e0ff83d101521f0c32784e31339193e4ec854311ed138e1e889df07a21dfc4ec88ab11ed0f460ff85a50b660f4432787b926ae0784062864109221d849869327247214f42a987c309c6039432888a5134224d431189a4914b229447c89e50c5e276a452c77f114a23ec4ee88ab82ae147a452c62311472384317894689c72374493890d11fa24ac48f81d509c5008e0ed877f00451f0e1b987c3113a24d4474838312f5227644e88e106f224ca44ec377071e239a44cc1db2bf11fce49a89a5070a25ea3e1c1f503e60da41b581bd0ed212423dcc3d103fe193c14547af8b4a16b42fd464f8042004c13f937d01590f460ff83d10c9d1eb63c4858a8e3f070c13e43d187a247ea371c37b2bc10f462d98455004210fc2d2827f018a124432187610ed2581c07295d726364f641e886510db71b6c4a6862713c91b6e3128621129d19460f781f10dd244421e8c5b3004210fc4938919123e0f44ac6464f83fe16942d991fb04fe03144c689c10922190c48a87610ed224f40f781f103e6581c07292b526364f244e184f50c464e2a2dcc3492c4d11560688663092107fe14181ff08aa581c0cd939d12bd07fe2dc84550c7e193c0ff807f0761193e00980210c7e1944056463f81520a022dcc95503b222e20ffc96312ba2554327892d03fe188c4b086db0c5e238a0ffc9550efa193c0ff88e301521ebc4af445588aa3c0422a85a50b6650bc4af89550c7e238c0ea84550c32193c2d285b30b724d5c4b186411bfe4fac2a9895c8c7f11542d9863f0b4a190429d86dba6fa257a31fd31b12bd1156140863f0c9e07bc36d909f125a16cc054909912b618943138455089625844b1909d212e586ca5c463fac0e004c01080ad11c618fc32889628c7f193c4aa877d0c5e257403f89530c7e257a36dc28103e2193c49686e304b243e407286db1f4d1b8e140864f03e607c486b80e51ee21b6e11989008c9f24b44aa837707220e244a989630c9e254233ac77b0c461c6a0b6c77b0e3d01fe0b6807e8ca34d5c4af464f83ea07cc1d292de8c7f0de40aa851f0b734d5c2a789628b6b197413e45b1847e193c984866c8b57005442092a88b470f6c41e884f08d21d5ca6445898b92103466d454589ce377a299c36d06d2184ca2544df84de0a0a23ccaa10c462a8a200c6d10db61de21efc19707a702549a443d1922a249c310892a879f411433a84de85231df474e83c684db471c207840b08023eaa06dc0150dfe1c0cb2b40af8a86153c6a14083870e31aa03fc1f503e61c141b840698b9618fa011d4772bf1007627f8512802b14cc0118511003a25dc00a807f015e0f4c03486df23fa0f7c040c1d90f72233a034c6e90a65009e842908708ca4222011c5a30b56) (ReplayFast.packedGroup 6 0x3b434387ef052e3a2c05a87ff088a212c24a421583da1c3c0f781f1042a41740ff862f0bae0d2445d421581720994140828300fa1c3c0058213042a0e9403f82410c5e23944bc863f91e625ca120c0b904ca07d40f885ad03e618fa10ac0b9042607b438781f503e2089405c81ef03e618bc4b688bb047e0d2483641ed8172099414081fb0e1e0abc05c8265001603943a482ef05e20a0c03e86db03da07cc12c8f2b09ae3df20f6c0b903ea07c40f98f851fae3dac7bd8f3f0d0e0854120823f01da07b236dc00b05e20bbc05c81f104661f0c11f82590db63fe40a086e922191f0e0f881f31fde438c26786e921bd1d260f781f103e6444412c8749046608dc7f1474983e207cc7b782311eb51c3e05c8265281d1b8e05c8265050202e413286e300fa0a0a371c0150172099400582830b6e07d42d281f1069a0eac1d986c3112a0ccc0e38dda8db7002c1b988bd115e22fc1d2807f03aa236c46885491bfd19a60ec945a8c7f0cacabc81bb0ece0dc22ebc0b903de07c40f98213067a175a317c0b903de07c40f9896f117e084c1a085d68c3b211c24945d79fc641720dfc1bf122d161e0ed83cc8ac31df4371453b872224da28fc37310f9147624285d6892347fc70c4455817a4cca224c50f2c5510aea4f800a883f00dc41f437f869626ea1bac6990b0d0dae080866886ab14344e24353874a4712131c093276d00060008df083cb005413280b925f1069e900887482f730946aa417583b205ea0acc37506fd03c60ea92a280fb03c403e800b033602a49f589bf13c6189c0ac87ed1032267400583730efa23320acc00b06e602e41308263047e25a41d1898481e3002c4a480d583364e7203ec0b900fa234cac880d5047e252206ac8d32b2207d4400898480fb02e4132828103ea200400583a92b22586c4b4800b06e602e44c2899d13920d0c75887f10fde202440988cd078a1d249a0400b8172006c009817500fa232c0ac823f0016035424887c2801703c4005931b124501f646581f503e6002c96f8933034e227c0ba801b0026242403e88bd00d61b6a0d3c0f1015207d40f9800b25be069c4c3897f02ea16942d989330c86189445c41a783ea07cc00592df01e256444c2417582b203c4005931b03ea07cc96f8175130905660788159001505d61bb899c82db031c9144159a6362522078c0f1001622b49ab960681e3252407881f503e6002c96f80b9047e2612078c94903ea07cc00592df01e225ec44e88ad03e607d400592df01aa2422078c8f7070622b449180d583e6228a005c0b904ca0a04005816d0a7a0dac2248175017203549f580f1047e153c47340f18b4a16cc0ba864100160dac215844903e644bc311898711f226849b493c1267503561b58175017226744c2823f01e21124005816d113605641b5842b01aa05d20acc00b2c0d03c6215844902ea16942d981f30c8244bc31189de81ab02e43be88cd10261fbc4038eb1241e26049b588f0801716cc0d5835301720994054828726fa267405c817508aa08fc0f9842b06a60994054912f050e4df4224816d0e1e18740fa91130de2229420f881b10261eac3f788071d624d0c1aa81a7033e03c40ac81f303de41bc0f289d91152272406a842d005e011c005912686a702e40ba8455047e10ac0f9853b225e0d4c8fd445582da0dac22484550a9625fa22ac0b906d60994054828726fa26120b6c36b089205d405c826502da115428e86270c7e25fa28ec16d085607d40f7802103e2147429d909f22a243e48df819723f6499c81680d31f4e0afc2c491b28a3b0dac22a816d085616cc28e81ab237d14762b0898488ab05b42158175017216cc0f9823f08aa06ac897445581720994140835382ea10ac05c823f0892189c07280a908aa124448a416d86d610ac224817501720084009816d11ce08fc05680e508aa124446e416d86d610ac2248175017207cc1a9897b047e05549b5912d101a202c40387c10fea221cb1f816d1142268428e862e86a70d4c1b5842b089205d405c81ef2676204c40a87ef100e1fac9b5851f0fe60964b03909d0aa626123f9c021002602b40ba836b085622e42d981aa8a3b004c28e451f86d610ac0ba80b903e644b4758898104c20dac22481750042004c3118987015a1476989868886a705d4224842b06d6147c05c88e911ea239c377823f2686056c3fb880d1016201c47c88110fea204c28e8eb106a6107434488f08a3f0dac224851f1332260c3be8a348a3f0dac215844902ea02e437781570a3e25ec11f936b101a202c40387c110221fd4443963f0a3a05b4450841d13421a24317ceb11321147e0ab842b08921df428f436b885611240fa81f300fe0da445b81610fe60dac4b9862f11c90dae45981f503e60dac3ae836902c201fc22488c30a7a4c3444dc89b11ed230e0fa81f306d205840ba80b90fe611243be815306d61bb421581ef03e2147c46b88dd0426230a46bd36303b222ba459c1f503e60da40b088ad8042004c056489b8a9227623f9c1f3116e25bc215817503de07c43f988b30172084c48647f383ea07cc1b481612c0e06c41b5875d08be162c4ce442b889205d40fa81f307220e6c3f9842b11d111260ba81f503e626942248377071e262421588fa889311244568175017207cc495889b042625e445b8989047e228e24880e51ee1)) (q (ReplayFast.packedGroup 6 0xcd473f857d059637f46fb941b0a2e136c53b42b59b220b2c6ec41e9866a0abc057810903d223744348739056a0b2c15988b91b350ad619a81e911ba02bc08488690e720abc6c682b51bc222e6349831090d321a470682cf1b1921a616582cd1ba907a619a8771038e084419881e9055e02bc08485790af60ac415b88e7117223ac16682c51cf63b2475a80f9276217642e481991cae0aa41ab856b0ad23c943418e5b0e121114300825910d123ae1588e911bee23a625f8e0c91cf0cd43b881c704220cc415887630dd5239622f873b27010ac619a80af0212482479694451bc20ac46f548e3a49e363246ec8dd11c636841628da691c70b2c1688e7c91bb37946c682c71bd5236e1668de0856f0adc1598e0c91b323641a383431569236653983451769235e6fe82cb1b85232e4658d7b080e3ba2468ce5f1d7522f645e8eb5057239ea466c5e10bf5232e20484051ae1230e2be857f1ca922fe26d886a917b0b041698e60916f15ec2be88b51cbe22dc6de48bb89b6340245cc57d0afe104c72a48b38afa15ec7328e5f1d9d22c62be857b1cee397c77f46398c722d3a2a0c20d1bc9145e0a081431ad1132612583aa8977119476a44b39cca399c2328e62815f02bc73f84b9098a22ca057c0af0a7a1dac3b1857d0af615fc39e84bb2c02007c25584d109723c12057c4b30af215ec05784c90a822db2264c57b0af202bc5b444bb897615e42bd857f0992150c696851708ca12e4458451789a23b8a264c4bb096615e42be857b0a2e2d945b4849b116211947718ecf1d221322458c4d11e0a4a4c76445178af215fc5af44bb89763b947488eef0993135445844bb89763bba259c517117239fc45d84c91b8612cc6de48bb8dbe22e628b84d3116313446ea484b801e007c0904517832a145a3a6c1d91095145e28b874d117222c474d48b98af215f42bd8c33093630e2458c8b90e9a22ec1c885410af215ec671474d8a2e14f40dc81c1033a3a447724517917214f40dc81c1033a3a4445880a9117a3a8428b85790af630e46a1839119c5145e2bc857f0a8234cc61f8a590906342c3a68ecf08ca3aec26284130a2d1d362bf92710e9a391c12d8efe917b15e42be857b0afe22f4696849b1a4d22f645c88b1015222ec2bc857b0afe1504528948f090a17e46a048bb8af215f42bd8d3d0936350a45cc1c10a7a06e40ce876b0ec61d0426284b91d2222ce36f8ef487730ee405f953726b5145e76a85171de922c645888b30af215ec45c8d1c916322c429e88b30ed61d8c2bc8c27199e22ec63a83a90d621d0245dc57915aa07642be8d1707121e6245cc5411a4522de78282d71bed22d645a8dd51b1a0b046cd48b5a8ce39ec15f8e0c8c8716bc2d08642916722cc22684511d9522ce2bd857f250522c62bc857b27ee2d5429f8b68915f155498648ad8ede1d8432f865b1153228c3754639ab7a2cea001c2f1000518d631a863903dd229601c939091471acc35581ee914320dc9e393ae913f17e467d4087831e021a44ec0f905d60482362c6c5026213e244dc45b29892256593854918f9221e03e88b090ff0b5c803487d8df253ba43ac6c10dd5212e095943c908b1e2499347f38a921fca420c07d122906a60d49221085120fe03e88fc901b172c320480b951a1414619480980b6521a403c5f70be207ba400d0a1058641ea3ffc0cf00511fde98d8bd28feb0e8c4a547f382ae4b84a8295068fe34f1c83a96508d8b13dc9d786c505511fb67e8840d23bd1f6e882840d1ecd1f0e2f980db08da05ba048c0912b391ece9f094b90f651e6608883450a0a04aca9083c48e9317840f885cd0db248f4b20861303dd178e2f195fe802b00543cc42f3802a0bca236c01508d91c3e00a88448dfb0054940415d802a0572371c0152c451b6e00a88408d0f00549314655802a58d2324c01526a118fe00a93c28c5f0054b2b45d7802a57722ddc01528e9030600a80c08b5b00549ea4495802a492222cc015255d0a8600a82a085b7005432a4297802a21fa120c015252902de00a80b6843b005490b4215802a1922014c015005107be00a85ba81e311647224013804a004c090407d817209941408241004216dc2d285b30b5a01f41a088b480ff104c2fd407d804207bc078807f0482310c005837301720994141893500fa0854470878300ca07541e28817102620143f793d71d16250c49f857d0d120a5c37c821c852f00542db85a50b6616b437e9357129101fe00583a3074a01fc470894f128e23cc49a40f184820084005837301720994497833905060a0449a807d0756238403f81d5128e0f14078881a848300840fa81f11262090437182248483008416d8930842b002c03e83b081e31f0407841ef8172084c010893103de1b8c0ff41ef804207c40fa80b9042624c411280210172084c1a5893083db170403a402191a607b437180b904ca002c0108013050601f433f83ab076602d412093570c5e175c4ba41ed817209940f781f303da0a0c1408215052e084c31f84950dd241ca31fc50105b64fa44ba4495817208fc14b8213042a0994141828100fa12541a5800b12da0e944bc449580161c241d8807f05b625bc31f88e4852f002c10a82f105de0cd405c82650502034c141807d0cce07b415781f503de00840f881f3002608e482c905b20c63f6483587db047e) (q (ReplayFast.packedGroup 6 0x1c96542b9800e4a42120c00704810ade003923c856b001c33e42b1800e491a14ac007246907a6003922a839b001c44941c7800e1de208ac007039904260ea8379137a4bca078c0072c965302077d15d14f103b683f830f20c902be003880907ed00d62ca8426800f001c08a80ef0afe12eca5e80351b6636b422383ff08ca02bca518821105a488ca168e1d1b223acc6cb40af800e238a01ac0ef007202bc08480e510d220ca003c4c109ae001c36f84cd0569001e25d8035038e045407692991042135c1b68ee31e0a001c15b40ed89ae02bc08480ed05720ac473f8e4d1dfd03b626b836d038e03bc0788f051e3639ec0038821294600f4706400781da045426b857f01de52f47648465038e07a441687f9244650b40038e35061a0a52078c4d706da15fc07794bd038e045473f8ebb08ca12cc410882d2446001c07884a11cd1001e2cc8597000d12ce2e68e7f09ae0db40e394a3249a37da250c0ed0afe03bca5e8ebb038e04540f4882d0ff250b414a8e21061b0c34967436d822a114c22384bb05630ae473f8ece81e3488c416857f01de52f40e38115015e04242be857b051a397c4588ebb01e222cc1b6942d05623acc710436d822a15f42bd88b31c3a12cc23288d0800f109c00383e085630ac472342b9815e04242bd857f1e4a03c477142b59e2a39fc77a41c7822a03bc2be857f07fa0ffc2058e3b1d7e1b7c26b8ec8822b045477481c7022a50647744115856a045426d8ee51cfe3a4477784d71b6d0ad6077857f297a3ada08ac2b5015e04242a084b5099a39fc6de8f2d05ee3a8408a8e84856b07a42bc857d18f5072e92080b0838f106407741c18b5216842fd41b989b6050c54e4115815e0424796876b0afa070408a82b915720bac358836d15d20dec55841158af215f42508cde81df04540dc83350ec61dc437580ef022a35ec73f84b51aed045636f80ef1b0e045474884d71ab1045628b80ef81de0ff4a0c811481df071c08a80ef0372072c11b82b50af215f42bf85130bf24d5477742b583d206e40e582370fc61f4443285c90af615e40e380af0212159c38481150afa15fc25f85130bf21a9c9aa8683259a3b920e3c1b9039608dc0f48738822b1dc40dc83350ec61bac077c1b9039608dc0f480af021215e42bd81c701de1b7c45b9405088a065c2b440ef838e03bc2bc857d07fa144c45b40ef815e042473f81b9039608dc0f485790af61724a0284450ace15a439a817109760ad409f80ef0229071e28081c7039606e40a48335015e042411b81e90af21dc42bd82b90f8e159c39cc4452809072e92787391bfa072c25a88b48397493c39c8dfd03720cd40e584b71bed1ce692787390dbe135c7064739a49e22d436f88e8897702bc084857b0afe4d820dcc1b90dd21ce425d8ee9116e35ec9278dfd03d2106c1ec8e27046622e4a0244bb9dd222dc4618ebf015e04242bc857f117212ec22d8ed508ca33ea25dc57b0afe4a0c25d8cec917315ec2bf8445088e519245bc3fd1186232c75f47398e7206e245acdf71d22363239cc6e10a8313342658dd5096a3a4478241c787fa102420888c31d6d06e60e381b883971d8c3b88e7f0dd5071e2608e851cfe135c74a41b98396071c0dc81c11b42150439c8e8690d3005c21147f7805e08cc9f147399b423a4474286df097e3a522a0ce91096a3a1228bcd87097e35da15cc1e90af22a7a077c0ed01de22cc2278efe856b36cc2278dce85633c6c71b41e983d20ac4b22851705720ac415780af02120ad498188b6856b12d415a82af015e042473785412b06370a2a0c2b91e2a0b5c6fe42b185620ae637081e885630ac415a82af015e042415c8e0d1cf63ad416895831ba9145e37481e8857b00bc023823300f10ae625f82b1057237dc78282d31d410ae624c8e7f1d2222da15bcf1b1cf507a60f482af05723a5415b8e7d05a60b546f292191b410ade0f482b91d2a0ac46f282d7056e368215dc01f04a50ae60f4857b0afa0ad472e8e5f1d0a0ae46d081c10396071c0dc8868857307a415a85171cb90ad60f482b5057a0aec15c87390dc215046d047398e72375215ac28d055e0ad43fb812528b91fde15a82c303d2072c0e381b903821fdc74a8e7f1d0a21a636f84b71d0d1fde15a9645020e0a343fb42b5851a07a415a82b71b4259143fbc6e111691ce674a82071c190ade0578109033250da15ac1e91cfa369c15a88bd040e37aa15ac1e90dc239f20f4c1e905630abc09241e9856e0ac436f81e911ad0ac615b8335055e02bc08481c70ee20ac4ac1832e83d302bc08482b71cfe07a419a81c70afa1dc42bf87f710d21ce415a82c505623cb4750833109b64bec74b42b5856e39fc3fb81e910d21ce4165857d0afe0ad497d8dbd09b636b2434c57f046a08c46fb8d5f09b652f46f747f783d20d0c1a3857d15711ce66fb84db283507a60f482b790d20adc28bc0f9055e02bc9fc8108856f0adc46d8e7a83d31b7c0578109066a0abc0e3877103d20cbc3498517020e237439c83108a2f0cd43b881c703d20cbc0578109055e145cac18d8c8a2f15f42bf83350ee2071c0f4833125f60cbc34982af058a0c4405781091cfe0abc2be873911ba3a9474b8ea109b61fdc08f41e983d239fc2be857f05620ad497d92cf0a2e370c6de8dad1ab2136c0a48a768a2f07a415882b5259e) (ReplayFast.packedGroup 6 0x1ccc1d8446797822e24a5d844f08cd27ae7bb82591ea1279ea7582591eee103c89d4911aa1a10341ff8fb31e9a09647b94021804224424f2ccbf177d266e4cd91cf08223eca4cdc4051335275eae48411080a3d32127c1f30bda17e412783f30d8222921c1c38313ae2cbc1c28b4291431b3445082b12641278e232891893c3184c0e349df9fa208dc86549a39f8a08dc85f4831804e4174842849310624cc205ac787007e0bbc0ca82fd10721bacb0380b513460bca4a5c6d50f0e07cca0488a50d06184ca364097849a252c04b49dd877e0d5c15b82b9060d276e1e0813706c649424ecc2210051275e1bb839116710e0e1c7839b07063292127c24f049a169cac749d393a633241c28c9a93ab1e0c39f49d387220ddc65649d1881a56aa4e7c57d09820c221cac389072a0e5c5a149cd8d360c0a24fc08d0c06127a489cacd156a29844798ac691d7244c47582cd20852726a1c9456938f130431749c5881a3ce24e1c8a5075927061ab82a70b5e51b216ec3b305ba0ec24dfc6d5114926f60ee8183014a030c0ae46ff8e061bfc40349bb8b9626524dcc5e10ff205724dbc9a5076526d62f688a504820ec24d9c5c50b92170486949b1899a41524d6c60b27a2516434387310dd526ae7bc840d2275024601f8090934f04fc82049a585320ec2078c0f1038d268e04a861690d3188c43449a18ede1d84375499f8b9252ea4a1c9431f2d04160829250933b177c3644893877e071c15888929337101c7e847ed8fda103c2058fc493231d9c4c842dd85ba0dc24ccd017132f135c8c649958d4e190237ec09f0df9264630b86c6931b00e4a6c874892f725ec2b345b38c7a18dc363416582ca045407e83708b4b16cc2d286409313283419d89e69297005c4a54987a4a2377a4c1c57f2585260600383f892ff1fe411347338e521cca4bdc76706b60cba4bcc055045925de1d8806507550b0e849907905863f724bac0a502b925ce31294ae92e31e042b3496f8cb2099405c83c30f0e1a1c0e3496d867e2eaa4b5c30d0459259619181c68d8b463c362443f89a610fa4b1c43f09ae4b9a449c6ff03dd20d641a88932a9643324b0ca2313d60cfc510495f9576141466f495d925a3cfc0a18fd092b715fc4acc0ff25851cce39981c692ab189c5794953a78a486a4a8c4d309ae4672365c4d120391b1e36586c703dd253e30881c6929b228c18346dd8da61b740e3494b803e04e24a3c7270e62071a4a2c69b0e0d2426484840d07fe3e6a4a1c40d2315250600580b7124124fe0a18f3092530524494493d881a46ba49dc67d060924e60329570926f45a42068f88926b2d041c18ca28c8f191c37a81ee926745a48b3942d22c91d3e049874e926317a450c492f920e1902496c149027e413a495cfa3125304fc81549279f1257ac8b649258d9a04dc2ca85ac845f08446218115043a08ba490c6b1123f1e0439f491b8f021d0a0aec22d02ba087408a41a182ba068248cc5c108a6245e4319286833b06f40da819c9207245c4818b3a922f0e441c78b4e922b06440c281148b1f00c4023858e86db024c1b693a0922723ac7f244438126185495887b30885243e57c838f07222c122c7c07729761e742c7942a892b20c4249436d81260db40c480590929243609c8114894f1744253490ba2e60b5c808461d9046119430e4909a342100c7cf49078d0e0902482d09708ca4252481c39b1991240616790a08163165405848ff81f200a247ec0e701be045247dcf47054e04bc2b948f988da22f2474c8e9143523de04d811491eb1a1c478c065048123b607e813891d70b2c16790c08e2f1c5c38a91e691d3307c2418c2c91cf170c2e3905691c7319c54e833f18b51dce05080288ecb1dcc3b286ea91bb0b5c8de48db89820aa23e1c0190036005c2f687c291af12046a248d189022d7a465cc6d18ee120463f48c38cf6561a45ec611088514be29781be81e7475c8ab913b235e03cc8e848b98a62110a45bd18922d21c5c8c548b584261df419e88b3aa020f32458cd330906296229cc46d0a7103c623680f0914b0efc06d81c691330d8408a4893906a0b5c15f915e91230964842416982d20594014488d9422120c5e744bb83ba12ea400c26710023f7a442c06b03ae0d249a9889890e32f6c5e18481142235545e7486982ae1dec1cd854910cb4ed444692e09093079413e480984de02723fcc05900aa045203dc04f00f601341b6436386c604523e8c47d185915de0be81148a6f11342bb443f887e12e4268904a887f411c82a443d83aa0d14a7f4297887e10f4308853680d30a5c03447798b960a5ca78476b8ed61dc63b8814902823f723b8cf4902863c9a3b5d5f11ea5001e00388088ec7001c9c84749800e229239cc0070e91178e00385e28b57001c2d54401800e100239ac0072c991a9e00388488d2f001c4384293800e0a4a346c00727311a0e0039236812f001c04b44dd800e137233ec0070d1902ae00380aa88d7001c2354599800e578a2cbc00728fd165600395a68aff001cb25457d800e5902117c007045d15ee00393068af3001caba4567800e596a061c00701851506003949a8a2f001c95444db800e376a260c0070d2d12ee00393ca892b001c24a40ff800e03fa259c007272512860039374884f001c94d427b800e09ea1b6c00711210c3e0038884861b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x310c1218ead0b12065415783aa88cf07ec206844b021607ec210846701ca1fb4073827f013a36044ff80250927095c7d344218cf6124c13f810b0d12093c0fd93c70896493c06980e7104610846218edb088e1e32210c5f90bda0fcc3608da9015e145c3e1818503061084526482381ce09fc0858689049e17e46d494bd089617b46c089ff093e02bc12b87c303063e9a249c10b03f6112c34484678bf217b41f994bd0fda1b7c273840d1fae12fc7e5424f8bf236a400b87872b46093a0fdc27f02164f1c22585f9249e3bb407280df0cf6039c88781fb1c661a249c6855b004a4fa43f68bc283f719ec77685f30bda17e43c383f32b0a02bc12786c10926156a085c44b04fe17cc2f685f90f0e493c069925d0216119c072867b03f60254423802111f2159c95b826104ae127c4118c431d5a090c3c6803f032a50ca411d24f0896039433d85f903f6211c2f6809524ba17cc01088f904fe1e1c2b392b70f271a0c15c93e922222f0a24fcd810d060adc7e884cb1fad09867298f7b21c2098415c8589058a448211fc5ed0f0e1e4a0fdc5f910460084073867b01be112c085846704fe17b43c3866701a607ec95b933f0d86159c006801700b2127c4de822e83f7199c411844b0216119c07280d3132224cc2fc80210cf609fc3c381fb149e08cc5c4823f17862ebc4df93e893233edc5104933a26a3dec89c85c908ca111c48b482388ce208a3c9d2b7267e08bc3e1856688cf042c225827f0bf21e1c92794090126568ca25894b01ca184c9f4856705724adc888899b1785042e92e844b04fe17cc2f685f90f0e493c06991cb1dda039433d8fc50092119c41180210216025447c89330ace0ae42e4910f1746462c5da83370f3d042e22585f901a609fc8e580e50cf6119c2ad88230042039c06f85ed0f0e3bb492780d302164adc99f87f90d86159c006801700b226f2085c10b1495119e7e280491dda1e1c927944b1296184c8ef8567056e0ae420492b723ce44448c585c71419112e13f80d304b2119c225809d132203943c98c431aca10344f8479384b20274072803701ce19ec12e866701a61e4c23189d110c7114c431929893a357bc012840d08163de24c8c27f0896027423393c704ba09642fc924f13224374721912901ca19ec07389eb046600949f489e71785009604a85f30bda17e43c386d50d0613bca3e8361030614c44da802502dd112e233825d04b209fc2fc878701a61a24a5e8da9008a264433d824f0f26310c7208d650466112c4e847938f0e19ec12780e70bf217b41f986c11b5252f49e3825d04b2001c28b87c3030a060c9f58f7121ae57bc3c949918bf217b41f986c11b52561413f85f30f0e19ec073824f1c8644a40038493830626d2233c27f0be617b492e849308ce02540f88211256e23e462186c30a2d24ce3c392b70cf6159a423ca471221119e2fc849304b2039492e924f01a609fc04e891108ce211c62189f11ac9211e069924f0bf24974072849304fe02744888467012a17cc2f688470cf6008447c868305724fa43c989f2908f09fc04e85f9012a09642f985ed249e28fc33d802111f21a0c15c93e92b0208c45e144678b86096489889eb21ba0124119846689270964072825d0be617b43c3866701a6037c13f867b01ce211c24981f1256e4cfc3618567001a005c02c87f9114a1f0c9ff8183225224244c848479886502471f8e411c8635942038a409047039492789108c3b3e6c2028fa2892f3d9c2028f60892719ec072924f0cce034c01b84930dbe1ba44a58911092e09648a0911b226227ac02489ee892719ec13f80e524ba17e433380d327d209b424984531f6e1e4c518449384da097412c924f294620ac41187d5108e29442498bc30c3a08dc1198a53289624cc30982b921cd294e86c846521b524ce119823704c60adc15c8775099643b230ec26d2946208c4238493104220b430e823114aa512c5298613057224ca52acf7508ca3dca529c263056e0ae47cc84cb0b25294601b825d0b8609649278a510f2643ec86e90f708ce098c15c886e94a309744f58f9f27fe098c1ab82b705723e047e3886f1c35286650c8fc4949f43ac8834a4d8fd21e362e4823329c91d1e8dd91428ab744fc12b91b28843156c12b874708a244fa085cfb72b9a00bc22281e72396443c8ea91070b92176403b844d19b61e748f182af105a52c41f090410842042c3c6482788ca124c4138e1c94433f147d98a211f7507ee526802f2b9a07ec03b87a31056528a0fdc1fb046643f48808465122d29367b58fb3092a3eea525d1cb221e441c7e285c9009652ea4f1d07104b64262482cf4b120a24624c8c1f101a626440df89bd1ee244944f19126948f09fc04e4a45a12e180c84a4a418896125251fc0e51eb528e61f68028892b50b423284948c3b3d847b180370c3a4a62518c44f21fd1e4e1198bc28c07180c3c94a0187f228041f94a2fa0da28ae12d90829447416412d905e8f27023423287932859127e24f8257226a44e42238a2188ca286643194a2893f44bc8d2849f23592836166879e940b448412b91708fd3438412b90f884c3438413082330fd22e24b058bc09403565c22d868893ff03947bd49ef846e0b34b0749bd8422310c4de89ef29a527c602389f093e7096486c8fe3009208dc66349f18466331a4f7c36108c2) (ReplayFast.packedGroup 6 0xc34b0d8568860317b42fc867b0f0e000441f83b3075a07740b080db114a1a0c36093e9130210d2147c1d91d1649fc1e2424f84224f1c745925d16f9090e2eb833081d308dc20694d081c3310c6b382331bc5030e43784532221025e1768001107e09fc3c3867b0be617b404b83c10ace1b0c36d89b50152077436183c1107e0a3c2b980c308c5025e2fc867b0cfe0abc1768001107e09fc33392b7049e1c241d283a90d621b6cb1080e1088a4d5c04b8683249e2e0c07491110b2221b45fc87d5073d03a635880e90076374a074cc43060250442c182311fce382204bc6b10cfe000441f86db012e5882070c24f000220fc36d83a90cf60bb40708683249e564c12140e18d6219fc000883f0db658841d483a5012f17b42fc87c70eca0bcc36093e904fe19ec33f8001183e025c500826c812f03a407094df2a12025c1b8839d0c2d093e33d8787000220fc12793e90daa229495a83b0849f19ec3c38001107e093c36a88a5076202a43c3867b000220fc12786d5114a0ec413f92b70bda17e42f982ed170603943f4925d2a6a493443747e989de1946927819504861fa221ad25d2a69093e21a824f0cf61e1c000883f0d822294328424f886a17b42fc85f30cf61e1c000883f10620ec4127884707e621aa45ccb7714d60cfc5b94497a2ee164ca66440584c22e0c4378411080a125c1188f8a90d7307c072826c908f10bc3444831815210d2413c23704623d9a21ac5f90002309c1ea8c1e861b10d434442f198860c32176c82705da0bc23c1d3c70bbe55241fc42ed8f06000441f8823069a019417782ed0be61b5c12189b4904f0bc41d48001107e0d34411c3c10d8616aa3f4c18311f91f162f189808f27308c6078b1111e63072178c001107e1f1437481dd0f0e000441f80df283e59140c1809f014a090c08a821d042a0d34178867b0be61b5c2f687928f8b0ec43e1c7870cf61b5c452479381e20f3a366c1d90f31118e0e184628b8b1df438d935d2799127e1ca8b2507222caa24ec377071e2cca231c09f014a118a1b4c29906d1125671983fa892712b41e7446786ce0404156446387820874014811502020cca225cbbd06823242210ca7917720cfc5d343b983d204721b0c3610762058c9524371884e2432170cbc90a9a2c02151c6cd026e4944ab681ef053a0a8c1d6428fa4fa0034a6987f881870f04006813329a60cac06189b6800319fc000424f8d0e229211fc3bf022907ee7d484d71e6107b600580150e7d04ee09d8f5680e700bc03941eb8fd241a209eca2304b2097486b413b89263dea085d117210609648b840b587620ecc14c8370805700ac7a2825b1e9500ae12c825d1ee100960f495568043060c1ac83b0800319ec13f802b278e042c2f985ed0bf21e1c92780e5004a00840008bf9016a1e4c3b3861108da036c36d925f13a602a44da909e816b042c927802b00022fe413f809d012a1e1c2fc8025004217cc2f6866701a602d409d87670c2223e4236925f08c602a44da891913c504ee2f685f90f0e199c06985670a2e0ae436083f31912118c48c9088816b493c5fc85f9004203942f985ed0f0e3d1412d8f4b016a1d9c308846d136a02a492f40b58bf21e1c2b382b919123d22000c7870bf20094010802b0bda1a241f986c1114a36a4022827f049e039c072924f021600042f9866701a62fe405785170482054c3e186ed13a602a40c1817d030a3d2c84f89e31fbe42cc48c81ed027a04ec62583b9194d00963c380e701ca00ac085827f0bda17e492780b5012a02745fc94eb0dbe1b54277868311fa184429888b924be0094054845b00161d1445283831e9610344f194e8816b17e401586890bda0fcc3608da901ce0394085924f17f253ac057851709ce1f0c0be8185258900ae08585f30bda17e43c3924f24ba00ac85f8e052152039433d8f57080e008405a809511f2159c15c8c89212102d6927810b005642fc85480e51eae19ec33380d3216a11942038e05088e245c41384950b8a41dc834873921a500ae33d810b249e17e40158bf904fe027404a925d0be617b43c380d301ca07ec01088f90ace0adc15c8683256e322483690891e92424c12d845315c2134484181ed211e1dac22d819b016a1f12015c67b0f0e17e4147802101ce037c072810b04fe17cc927866701a62fe401581eb08a608fc3b380db0db6274c48289b501524ad4679423f88a6159c15c92b7191220c20f5d24f17f217cc2f68787214642b42e0803110b2113c02485ff104207b4ad59223047e278c83881eb011a10a417092b7267e1fe42b381830f850b86416906310de176443586d7093a136407890b8847f512c4a5861321760ae40a490888057039c06f80e524ba09fc2fc866701a63d447a68fb71e9e119424a886319da3d0c01580a9014208fa147c0e5249e07ea130c9d7214642ec2048f5083f724444a5826c821719ec2108095021607ec13f844b0be617b42fc866701a60394233802104c2118c24f882307820efc62182e10466162473a8ba3051e2eba411c0d30cce493c2f685f3089609fc08593c7084202543c380e508ce17e401081fb04c2118c24f809d0f261d9c308846d24be111405489b514991e4e2fc8792893f127c50c861108da111422042618bf2008404e8095278e17cc2f68787249e0fcc47c86c104c2127c28b88a504ae)) (q (ReplayFast.packedGroup 6 0x71a4ebd2c3079d27562bc95d88b23164422549d1951255045bd48b98d8616b205fc0bf1171271e60b89c3951e0d245c249bf8b4e167c2fd45638ac62b524decbc312be0d24564461d8c3a10824dbc29d100d26d633095ad06924d524d8c95f155603ba05fc0bf17f60d04542499b86162694183499195de141469d496d948634442428d2092af2a3c2828c34928349a4998493d897247b2468cb4b11a22daa49cc393193524de30e8ba492671684320491980224b4a48bc065128d244616987ba86db383c1b648a58f0e229203dc01700f524160e88904819b0e54066490d800224e2034c60700d122be3c288ae8c6b243431a43df88b60f7a233c69b08cd243600088d285e30844178490783a6255a482c12b24d515e630285788b5b55b42d640b5aab202d2479d25104465542168c2d105a640823e4c8f308a61f22479d181088e462a3f4c4c511e51d0e3f4874291f338e472f48f3899626c2475c4b5099a406245ac8eb27dd22a68da84d7204d2286183836b061515b6236856c8c3b322c30e4889868e31a2435c86b068a0d0c53c486b953e0d245cd486386922a62423c32f2ada08723f4c4510fd120c646c8b908c9355b432447e9a316115c8c444fb8afe13ea3ccc907002a1d923c1d17108a645a23a1d19b08a64622344c10102290bce2f6878705e622a230ecab7067a2aa2225c44b157d16464b68a7c87931df41e44569927a3e8a2b1c5071a2d0e6653385091695020e0418c5c82b305641cc4559842a13ea299c379195913d636d89d489db03fc149430f861e005226dcfc3027e40fa25dc6db057105465fb815117d1125ea5b8df2819b0334aad8c1888c743dc84c82331f3d0ee61dc8c14886b00fc9cd42e780860b9a202c307074a0ab21cfc5f503dd0ac63898fc684ff027c052802881c70ecc25d83ac818704d437e40bf86920cf45404097951a142460f4001817e00040618b77012e038c5c3827f15ea0de41c58b7516e21bec032897084ff030c00080e3170e56445c140e3817e00040618b7704fe025c1b9838d07260dec5b88af516ea058414c8532817f030c0008b7304fe2dbc1de8b77012e29ac0ec833f02520ac49f593e90f1614041cf8b87115e158c5c08af506f20e2c071810f16ea2dc405f88cf00ca2df43d884db24ba213c276825516fd0e7e9f485010f1600040618b77067e076404b883f07261df41bd8af5079a2dd498f8817077e05845c0885304aa2dfc052809f042a23f2158c0c300022e0a117c1d5079907b61bc8d6082a30e4c58440c3812e0dcc000883f0cfe19ec0f693e90a020ac400080c303da30649f486810cf6025c000883f2a621b5460788a518020e1c587937d07aa3042061c1ed27d2140433d867f012e0dcc000883f056207b49f485010d0219ec04b8001107e54c436a850d114a10141a481d901860dc41cf807102560542061c001012e1a0433d883f03da4fa436a88a50dd217b40f093eb0cfe09fc9be84f501ca037c927809f014a061411780c283db00040f68c1485631b6c4ea86df000a0ada0f6c6810cfe025c1b98001107e10d424b846306e617b436d89d503da1b3c1588c02892f0d241a185f30bda250453f4463886a586c340867f012e0dcc2fc867b000220fc36d874313aa159437082b72a6a3a0221ac5f90d0219ec04b8001107e09fc21a81d917c6307c61f807106f622d46048bfd01b6159a21ac001151910263b48742880b2a441bd8a82877354cc61f439f962e0e4c61b439d822e0464014415182a21ed440b83cd0efa30321b8cc2307262c42066c38d07162c7a04bc001019a17b42f9867b0cfe1e1c5bb8097107e29ac0ec8b8327d64fa4286853d0daa2dfc452879916ea2dc44a08b870efa0f2c40d87c1102222245c0931f214a2bd2180c7bb1e95093e1b88237046a417a066c0e50bf219fc0668097000209fc33380d3249e093c1808909278e21bc20683719e9608c47af424fa2d2420c7c4893722e200dc4318233049d0c066078349150d0bb67988ff304663f7a147cc431ad608cc6f340cd8f0e025c000827f0be617e437486d70bda4fa407280cd069a228414783f3183e0c0430e8411080e468a147c7870cf6159c1e085f9000220fc13f868924ba18444e38782819b039437493e90bf2025c000828f183e0bb43fd80cd12110bb600085f90dd24fa414782ed183d0c067cf91af08124682176c2af01ca1ba433d809701a60bb448482b9000220fc2f985ed08da17e433d87871b520fcc00c829309e10a3e9278001107e1a2406385ed0be6025c15780e50dc219ec06982ed05721844147862f01521a6c18480e7014e0ee2176cc431bce35ac2c48e98851f11b4308925e849f2a1c607828f17c1025e180800116ee025c5b88a6b068a07641e288130fde093c1768371073a049c094857316e50e765b8834503b20f1440b87b5298d093e000827f049e2dba1b8c0010a024fa45c1430d8ab20eca180c09705da0494072830101c3310c07082350462356a180c67b0f0e025c000883f06021b0c2d589c2860303942f68097024a17e42f9867b05da000441f827f256e21bc18083710db64d5c48382410d06211c3608c1f07e60c321b8c097024a0bb4072886f060202a41d9430d84c210144138496860317b42fc85f30cf619fc000883f06021b6c4838241056e1a0c97293e92a6a) (ReplayFast.packedGroup 6 0x230c15b88d9232e19fc2e848d984b2097488e826322d91a3e120857d06210c3e080830f11c609869c3826111b2234c34748e39062025c47186c88d1f23ec34786db062123ee36780e10a2d238e080830f270e07e4a754261a70e000446c82611061236647188d9104d238e7a9823520ca23662e688cc84c3218c13086c8901f03842e686d90d9e561c2fd81c70bc2174488846c98a122a7a130d38703f200042e685fb0bbe0982187c83117360404364861d14f21b3c4698005270e203c2f6830f0b9a001435b868f0a2d203e2e680052b0e07042fd82b70d6e178439186fb11f63e0c112806d13111b26418861d020200042e685fb0bbe471a23cc3451771089e2478227278e08a409a86c8872b2b240358a3a8543203c7a441619fa60b341678f5324323cea080c10113421d941ca82a102c246647c99195024a42344d08839020258848cb871108f200043c3859b0ace096488e89c1118e238a23cc35d0bf617842c98bdc82c31d944d08101072a0a8409288392c4205844b7847912e627d45128a9918de01ac46c49f5ac9e3e647ca8f970e2232024b7c59b1f323e547cb871118462e1c4b78a9092e720e4b10847903f2424c7a4908f21221c4451e880f8822422223ccbc31072588453c8a1117ba01b446c4161907258841508101101e31b45f98b9b00021d9441c897308f205824b9c07118fe4bf4640480f901e025a4b7c071187e23667cc8f950e223e5a407c2a10c3a20e4b10812503f2424c84790910e225202320c5df0bf518765e185dd8a1229e2150c765134204041ca85dd054220e409296210c3a2e6c4ef8641046e593c86690c90e2231ba320cfcf1fa61c44551834918d5187641c96210bba0a8443181252b3e18740fc83471ea64334864871113ea01bc566461d90721d9430e463594e60cec5d1461d8516145c3618420872b19fc1ca45dd8542203a2b1c563068e0ce4540456394d60cec5b943d187a23d4a150c863107204044d0876500020e54b1082a100022e6c0b0847908570d246344161875a0ecc0b081dd0002049488885e10ff208b499f80c501c60c9426f949c872b26fc2e586410bf617744a342a190725884080842b076602a414080c501c60ecc09288d90002027c0528973043a1872080c2a10ac604941ca8abf02020a2c3c385ed0dd61af431a836f11c731b4b278b9a86df3d247c4825d1f2d040609288390eca26848a3828b05021e1c2f9896f0ace130439a82a9049604041b743958542158c1ca88e292c30d045f2493f98b22a641a08b9091c704944d0883910c620c4471828b0f0e17b437585670d7a25845c5863500de242e7e88fa304ba3d4a471c831134220e414587870dd6159c36088e2872b04941ca82a1101f203c45bc7870515203e4d088390dd6159c36089b0872b203c84d82c921990a862b18839024a1d0415080a701520e545f99147019a487c44ac90b21050e562b180a9014e0a8400089bf10721d0440681250eca039c06f8281052a0e544958c81116e225499488ca9257423c8b7825d23350e565278395116a3e244939083082207e453942a1800226fc41c8741101a070409287650ac6218c41880a701520284150893f01ce037c14a87ed29d611e412e892a927f20c45cd80a9014e218c00089bf101a049407380df052a0004a7687ed046e097449f84788543451c07380df0502292c34482a90d860a843244a4fa11a45b4169919894971a241554563824a158c4318abf000226fcaec886313b71d0c6134863949e292c4314563934220e40928ac50ac63bdc14587870dd6159c35e82a9228e31d433f87428ac7049400089bf2bb21d0c2b1908d22da09748cb456398ea00044df81c10eca451c07380df0d121d0c15482ab0ac6539c9d789db0fe238e492f4ac58eca268441c8125158a00043c38ef70dd6159c46d86c1191224dc8a38961171612240378fc111c7238c2838a9e958b26fcaec8ac5106115a63f6825d0ad12b163a2928d0fd925cea7587ed03f225ca561cbcd295d158e2b18cf2957f166c7a48f891f320b4c5f9480187860a06400828095734ac483a4869893621a253bca77156b03940424ab18dd21292499c5af12652abe66282911a152aa6518810d11a12a9622990ba948b41bc522905e953b00e4a2188489507122caea41e583ca16d253bc5f907b918ee31d828a94df1b0403287810dc6071a534c50f275d29965b2850514cd29861af83ac94ab42e425f90c094a7172c2f8892e90030004141451f8d6226520c9c51f1001061e0c981870229196e2398d550cb651ba528c00b032a37ea0e5c039039528fe0c7818302290f061e093b30d1303f43444935966e24d460d496384b21eea21fc43f12c50cde537833714e121361a3884c8ba3174435387210c810a9e51f82a68a5f14bc2764a4f97d229fc1a48b70854f2a6c1a48c64847f040407e823f054d29364a7844094970d1c1a18a84948f0d1c1a183391549290e30686110571259e4b3903a9483154c6e54a3f868e0d0c55b49419282528a4a7c60d129d216ead4885a9463570c5774a238b763552510cc7f2cbe289a431d4dd14d520c641888d910c6318a50cc56712d528361208947001528061cd838f18d527fe2828c7a93e71d4c9b149f18d0e1f1a4f7c9bf2bb10dc61b88c0e8e831e043a049e786920cf4557485b90b6))) (q (q (ReplayFast.packedGroup 6 0x1a2a021ca79008614245e14043808629e40a38bdb016a03bc36080dd0f8e2f3c5ee864d0c461dec3368879103a58dc5dc40438c3a03645ed8043179218940e642d9915a35520e6cbdb016a106c07786c107ca1f1c9a386452315010e2fb83fd016a0abc22281cd280a3d241058043099a3cba0e6c5f7249a106c2228a11124629e41fe80b505b2378c3b581cd0856417490892fb0bae0dfc53792510152557c17190828857163c19bc26505010b6622283fd055e50120e6c0dd01dd0586546806b143504c6169916881c7037c0e640b5816a2e6c05a842b01c50406426833681c7058407181010be217e42fb8125016a2e6c84681310db21e048cc8a4f05ae0ecc0ca901a8263423400282d90d9e04c44ca86a70e6e002c00a4131a11a00140989197056e096488e848f81260f2613995a285b3001441c89a10791058605a816108562e6a0b0c0b502c22e6a0e4d11b23160964844416182c21b3c35080e3020217c42fc85f7016a29e44918bdb17720e240ec95f9102e200c2478bdd0d5203bc08882d9051a49445d3947917620efc0e4448f83b20e2431185c50ea643ca1c6d18d058242220b0c0b514f202d45cd80b502c21e0447186ea82c3038c08085f9016a2ee45ed8bdd07120764afc8623102a43cc43387530d4a19d2071c0b51705038652380e1152e0cf454a40e186920d0462b40b5816a0384080816101c50c3e839825b2135058643588891575038e2f885f90bee04940028593211a07c40b0888b256e53dc02a827704de447412b825922da465c5298a3f1e42565c31b80e282c307c4092908d0d86058497486d9000a090415b89950261058641c89a112e20a0414584df04ea4474187825722d903861c680e1071a04042f885f90bee049405a80050b2607c495b826104ee083c0b0447994fe01ac5094161a332423460a8c3d0efe05821c6c101016a218c1c643d1904e0f421c6c5f9024a164c1c686c32ada17c42fb800525d20adc12086ff075a125c8b6438d907226844b882810516137c13a830f149e2fca0b0cbf3151a305461982d305ae1d32070c56312c229fa05ac16117e6123c3678161024a038408085f10bee252405a86a9039311e412040b582c204042fc8c3d10c6305454681d92bf220544338817100602d45fe8949091e1a8409280e10be217dc61f838d06220724107869102224ab4a3c8c392a8a1ecc604448f82c22fcc0b0848f0f021bac360880a891f02d40b08863020217c4092880b04c230fc35283a19f3207fe3ba9092816b058409280e1020202d41d0880a820b16ec0b640b5891e07fc09280e1020217dc2f886c31342090441c81610bf2294c9e889330c8a202c9288105247e0aac34e8e39258e02d2247c1ff024a038408085f70be21b0c4d0824110720584431880b091e539c928923f11e6484c34e824b1c7202d430b92c70a4e276a1a1c7f9267d0c3ea4e832501c505860b08343061e0582264c26104663fc21d0c5f703fe539c2479251020a48fc4798f470cba0ce637f82b682c30ce49c380e102c2040463484c9190214ec40a8867074217e463f44c992d21aa435786e3056e11e622c828087431dfc3508c810c460e4438d87530c9d0ce60b08339153e1e0437586c113fd0ce60b08a9f020217e414581010bf226840b08c6918fe32040ec862313fe43cc1d0864d18ed098690894f72c25058608085f903f205849c3807d01c204042f885f7270e0a04107876904e6197422c906d002a20343499091293a28aa107c6d90d9e1a3a0b0c28b024a04042f885f702c20a0406281f900fa268441c8abb15de0e247539083102e20543ee87eb0472084413e823d135a097cb2c862515e22b543cc96210aca13220b0c28b03f2083c0928281018a1dc43b28160841f07e49c3807d1e9201ac3b880e1020217dc36786d90be2083c14282610d521164120426194ae2654b2c8a58841f0584062828082c3047c0ee81e9014a0482080c101170604045f981010672083c000859b1f2609840b0420f86720404431835d041e23342c94339812e040619c8b9b02020ce4215c47914f10ce60808339068710ac54f433982020c3e1a3834315750a8649f863506720d1c553410185420d74107830f09f204043648b9b06ba083c27b8a4f0f0253e227cd08d06ba3e4c2c981f90bc2593c00085fa861f0a841ae820f061e2f0a27bc35d041e423400288c30ba220e41e4d199118e159c16b84c1055203e480d430fa11a0d747c9859303f2178454c85fb00d6000451242a18542177418742a1861e0494150430f97860c3c6364395a1e61d4c1e4430f959204940fc81010ee207e40928cc507124c0c841416ba47e484427b84f90bd253da098d08d11b2465a080c131061e262408085cd270e23ec0988b79061e17ec2f0896e826323ec1878101270e04c45e1816703f231b20b3c001072a3d22098d3870ba21b642e69587038217ec2f08bc301c2203c2a089f51592177c842877102624ddc45d908a8263177c36786d90b9a26740b3813127fa1adc34b816a93eb27d412c825d0466435413190e693eb18641b7897384c61a8a47dc8fb061e25cc4c4c0010b36025c7c949738202173447d830f270e17ec2f08b8312df025c2c948fb82020c3c36448e38d8203ba364d3870ba217749c382a18d9207e415045d18d9e1b642e68005211a) (ReplayFast.packedGroup 6 0xb962e48cda8323198c1da40038f0e00044698027000a02d42fc85ed0be60bcc33d867f249e06442d781e505020c3c13a832d2b9e11ac361856710461bac452894f08da000c1d890750962066c230849123b90646927867f016a000446982f30be617b42fc8787004e001415782e507a210cc13694eb0fda09644d585af039e4b6437581910d820fe2219c5f9178510ae33d800111a60bcc2fc87870c26159c6444411a176477c12c913a861f0c3c3a3825d04b244aa187c30f21950ed6068827c85cb19fc38c8f93211a164ca02840d230d06460068f21296611840c88185000d03f60a484c101f90b6e13e828083cb09bc140416788c2025445e4149860e04241814043807e03dc08b80a30051009e021800111a602d40a486b30d56009c36782f30bf217b43c3800111a6200428b894f08da0a0483a816709e25824a934167937a3954136414980861e1c37586c1134220e42b389b1004f010c013940d0f0e1bac3fd94070d7a1b0400889d6804f010c00088d3016a079435986ab05b61ac435088010f0e17e436782f3056e52044a786a7039e104437686a31786059c1da81490c4e1fc451b847108c2227c29e802704ba2aba0b3c043016a000446982f31002079435985f908222f0c2f686ab05b60adc23686ed0d621a841b982e502ce49444d7920d155d104636787870d4e073c20786a282cf1b3c2f685f90f0e000440081c70d4e073c351832d222221bc4fa841102cd0cb611694f7045209d451f8f2083cb010c3c3800111a602d43b2883913421bac2f682f30ace1af4215830b060603e4156832d007e0792196c229065a092cb08442b80861e1c37586c10eca042405a8493060d0ce600894c283cb0a0412581e4865b0004790896a853700342de40fd860e22841568011003e03f447e80ac85071b1c196420d850617ec9748339076100869278307134220e42f0820d05060a6c02c8f21004223f2202c4051eaa08c47b44405846e08d483343fba4220a7a1ccc25b04ba41b21cac5cd0d9e1b6428f436f937e27c4406436b89961334810434195ae188c56c42fd93420a7e140828b01be09f2141c283031e060c1458275014a027c4dc429b9336222a106c7c712e20a2c35e94f706d623f2105c807039f183c30982b6839b07cc4d6415594d209820a4c13d046628ba0a3c80101ef555ca1c80f701ea23f49d04145940a42420a1c9210ece1f1a08cccd319a104260ca803f1392047406f80e703d103be04a846081bb53dc27e404381de04245778af10c46050c02187ed1591010e0a1810901ba03bc5788aef0c4623540218801016a0464219814515762aac0a48ab302aa051c11294e705d2124a0aacabb15562bbc31188012222051e0aa86f10c460e443bd85b11526152c9b181cf053e031407f814682332bbc31188d5016a051408c811715761fec555911102922acc0a38155a65e2b520a3c54b028d052637f956e828f0e443bd862311aa1bc42d8936315260a7c110827e828704240778af115de188c322932f02850516311814394ce0e6c2a78abb264627ccaf340dd81de04245788aef0c46010c40080b501ba3e5c0a188d5100217c40aa88a3028a133480f4145841a0bf41da40dd95e22bbc31185cb29e224cc4069571137e0adc06e844915be193455d83910c9d03762e580dd0b06124c96181cd060d050e2078ac8821303bc02180b5021226fc4068143069205241a0829a828703bc0849481028a188c4df880d00864f4c0a1820d101d050e0a28623028505162848d0882873e5c8cf8071028a342466284c707220e52084c0ef008602d40848349028e05240a1834104160a6e14d8ce919ce32343119251053225741718ca1070a3e9a14dc34912bd082e3228933101a33a44af8c8d24a20a6c14c923f051a3284ab384af258e2cfa084c5f101de010c05a810904161a841b793d300fa4a341cc932f07f6188c5b5839b021e249c9198f2f000613243b543fb96da043c797806b11d6131452c901d0ad6106c05080a7094628e21b7c0b5041604242f880ef0086200410682fd00160dbc451806b076a4a341cc84c512560fec52c862314ad0fee36780a9287200fca1a8558876b4244888917104ae4484307873884170424077820b27a64a3414580a907f60ed45b543fba7a6188c5b683b5821e132c81043999322188c2828d3c84170424077868b02aa03ec145928d0152555a0aac4cb233d04262fb80ef100253c4ab882b707f503be05a87c70d82042457280ef0a062b22077c109016a1f1c361804301de2aac55d40ef816a1f1c0848aef0ece1ac40779621124214f41b983a9074a299c5598abb02aa0ed20e6c0110415042605a87c70d861b0435f87670d6207344c885fb0b961ad4b1083a9074a14f41cc89b112be1dfc087810887f7073440686090bee17c420293d12ae2191405a83fb05160a040628583083602a413e84f3242249441bf89a52abe1e521fdd3d12ae224cc2d2828b05020414062841b04fa01741fd4405839a203449986450d1603ec95592c72aad073602180b50f8e1b0436181cd0682141464b41cd816a1f1c36089910ece1ac40779621124214f41d483a512be1dfc0848141099e3e62084c50514ca042465b40ef816a1f1c36186c10d7a1ac42fb804301de01f44038637249a0c2c1d4879b080903be35880dda592)) (q (ReplayFast.packedGroup 6 0x6421cac61124f50d961ca862a8577184c1b282bb0cf9127624e8c9d1679133e25f91848993153c58043d187a22f221dcc3b9099233a41cd8b3e89930e441c78b6c898f229c69140b7816e1cfa219c2592001108e2ca93a086e303e42cb40fd827e259a064c90306e1007600180c9003a493c33d8281129603f413e8101038615ca064c5ed0002234c2f980030daa200428b846d003a14344d782810cf61b7c3c5894b04fa06d4064858b0846160a07ec6d51002145c00088d30cf6229436f878b129609f40da81c30b1615cc219819b01f912c681384532059128e274869689430ffc7994495a586160a16dc3f705b5124e52e833f1615112ea8b919f0e2a466a0aac36502a904ee015813a876b1b7c0014183a34e113c8d940af87fe3ed200ec0030daa19ec3c3800111a620040e38281003a08942b984c1037606cc0e1862f0c26128200ec5f30002234c2f6867b0f0e19fc00186d51002090445286df003a040409283ad0e6a451c5f9894b0215007600186d50be60004469867b0bda200412088a50f0e1b7c0e3843307620a042fc924f1296573c0ca8183076a09f418380af0386504400e4433844e1feca0380111275089e4e68226885f1804172442b92a21b2c81043f7a8122784a3643ed8cae38ca1e8c48914210e664468bc2872b49641eb438d8df60eaa1b1c8ed06c503f607b80fc828b4214836908920ba180c843410b828a0e6408542ad855a50443ac436f844a0402196c99d03de1c3c27d42e58b8649b410242d79f320b5c79742d98afe12a2130d1bd097e46da113c3031c520c2a06ed3af01b9040607081011715073e83690d504663dba021d211044604dc24a821c8007000c3c48043041905ae1a48c0e8087010c0018001044d010e0018789041a000caf98281039e010c00085ed24ee166cabf870d0aa606cc13080bf087615cc110869d02d60fe4136879284c33e4c7c7840b181e2c446118c1d096a1fca125cb85170e18845bd40438006010c3c4867f041b4f6414540b58896279c2c8404380061294abf81b503661efc02180b5051617b41408265017220041d983b105e60dfc125832d0b69010e1069407024a0a044008003094a55fc14581b3036a17b402193df060a1b04249404384ca02e402182e908764bd2106c003041a1294113c7bf0165083600184a5051617b433d8d6f0aa655fc0da870d2be620040e7845b1e4203dc91483f704da240c489892712ba20c4494842b0055073e2fc80032a620a2a0aac6130e0d050e0cb80b2820b594421940b5816a157c05940ed88be02ca05ad277051501e61c6914880bf0884140402787da017a002c5df1301000e00292db016a2004002867f0006172c41f836f00f2009c486829f14a616bc3048105072a106c97d921114de191499780f7133501e6002802d8cfe0a2a002c00501da00b4001883f00f202d40a182d90bbe17ec1ae8a8d17060d2460a4143851603b60168003000a02d4000859b1fa200042cd8fc10cce20fc15785c108a60bcc2fe862b10da1f54124924f1ea501e603c80030286461c7e095b3280e42ec11b8b7904da59440768e548287000c60f8b83292201c4b288e5501da3e4a03cc00300f200045358a871462461c7e08235220a594413640798b3623a47e04005a49e050c2fc800507fa000c41f802d016a0abc20d807925f64f1c90890750d861f1c14589c702aa27445c189df0c422a441a48c1882ab175c21789b680f3423438c87ba80434f141404005800620fc01680050bf217c42fb802103ca0554113826102d608ac03c9250839b23f414541498a5e04520a1c02d0043000c0108b82821311dc067933e812f029c3b940439146073c2da402da49e000c04b802d0086000c40580eda9ce02fa021c003107e200405a841b005a010c5c1402d883608ac90893c703ca17dc2f8802d000620fc400880b24a205ac03cc13711e61a742368617051614b447e4043a22221bc1fe8453055e1eec40583ed184e010c2668fdc805b000c2fc8096804f0e544d085cb03e600b2010c3d10b25000e01080b50006009c00283951342172c927807903e20dbc529828b0b5e182406f80e7020a106c97d921100ba1bf45378925007e266a03cc005072a26842e58079039a0a7a03cc3951342172c005829f005b0dbc3058a528043009c05a802d03ca17840f88003000a493c18780210d621acc106402183e20424010402d816a009c00184a3000a493c0a1807907fa26fc172802d1fa209647bc8263289651b413982b706ae0522016c0b50006009c0a184a3249e01e417287ed055e493c1e887e30fa61e8420683fd137e001412c828b01a61f6c89d802d01da024c21a903c81db493c05480a101ee0f249db89dd04a501e61e882af00f23d4c7e880ed280901e61e882af00f21724a02844501da443466d87f701a624b4171c195016503b63128bda80f3432c5529065008e170401883d1250e56ac410882b01a61f5c3d1828500f209943b5821b05c603b20a1c4a3249e242c0a1856905cb493ca75414382860f4415784b1088a2b0c145910d2196034c17244b1850209941e882af280a419406c858e89470abc7c99197096243b47c9924f0b26423412e84a322d912c61ae83fd080617ec2ef917689475014565844508ae034ca62919488931b1c1984433a9ce0fcca4985e70661) (q (ReplayFast.packedGroup 6 0x536492288610af5124e9098528891b1fe4445448189863f1a23dc00b0dc62482234d5270951107679c8cf504663fd21f3d119112245e21dec06d141d0eee37d950e86ab13ac08a40c38016030a134c10504d10a1e12b8be6847f4b0c25a41c5838a08fa135c5a10b3a513a0dbc00111a61b5c25d88a5075906be3a293b72c4103de0ab92fe81d7065c01240bb8a4613b2045c0010109008e52e80231635019e1a483cc80c71b7c2de4023850e2c1c0118b17025603dc58781b713ee1074031835507ce2c4403693b90f621edc3da884f0f52205c27294c90776161c1ec8b1509121df423b8b13163e06d49bf4063883a0a1c5838023162e06dc4fb80bb03b20ef4095857511be1d2c3ab86b90d76161c40b881b10261ed40d787ef110209ac045850503b204ac467933d01d6018c03580670f224eea20ec34915e90a1e14389f7161e07640118b1702562bd41a483e71622141c9dc87b10f6e1ed442787a9102e11541e68b150e9658bc9e243e7850e27dc57a8b0f00462c5c0958355110a17e458e43558046141458b4287961e06de0ec8023162e000458e8af5069225f440b87b502b654c4588415b8256141c857402382b62c740118b112a6227dc07b8287162a121405e8b0f0efe0f9a011c0230b7e27da011c3fd02b62c7428686c10f1203dc069806d2afe16141aa81b5036e2c3c29e8499038e008c3768523162a2c64914841d0a32217440e897d066a16f2011c51d00460f64abb849282b7238407b800113ee143436087892afe16141aa81b7161e14f424c81c70dda148c58c88a5161a056c28d85ab10ba2c7c40e856087cf16e457a42878a160f941f3851f08ed03f67e384d71e6d03de1438b110eee1d8407b8b1b14ba03f458a86570cbe2c74246848713ee2c4c0f093d90b7e4c34063935714821aac2808b170a7a2c7c58c84730256126c1ec898109c2054c428885725c103f624184810d4d03de58d877714ba11ec28686df0dd211a4072924f01ee22d44cc8b09060e12b407e8f3888d3297458d847b0a1a2c5c0958501050e2c444fb806d03ae11a458a85a3817a48bc2d187a488d311a4331828488f729742348b1d050e2c4423d89f700da1acc3318b070ce62c3a359c9f7163a1acc58a447ba4962c6a234cb1b050e2c4432580010cae19644fb8b15160e02f452e806d03ae48bc3d2883d131e11a458b83d90a1a11ea143c5f9163a1ad41438b148d6b297457a8b1b2a6227dc03586b3ac5a2c3a143cb1b0cae198ca9882868d57198c32b876108b64c3414346a7963a00044fb41fd832e038a090ce1103fa048234bc19701ed094612881c68c7315e44974627800226d21cbd3b7072d0a9e1538bb714ea0d145c945d38b964f4222bc457140510263b084088b7b021400142f58cfe4ce495f800f283a174c9e886fb1b320bd422f874084530c8c11441198232189c31c424b9586092a190c321113216f2347c5650e891a2e05480f684a3184c12846658cca307a33ac001155119963328c268cdb42dc79c4665890e30f232ec05b027118e63128cea868300044aa8001068118d6ab18c1689d713ac4ac4155898205540e3462ba82e3062310c87d117a1cf230ec7610ed21cfa2f1c6e32c4116962f183f88a6717c433282b8888314cc11b82a8837f16945e4409b813611040df4617895a0c1a301c5831fea08c467a45e9957213c22c0c58124a1179e8b584bf22e517760f8805d0051174661f854f1635171688f908f04b2466a2b7d14104b24302298c0a70add110629884408b7b09dc4b2449fab6e2daa0a8c40320610336066849f02a116ee4cd83b28b6b099405c45b19bbe09f40c895b08b4b52245e14593984e1f4461e437191260dc21bbc37707222eca2c8c02b1f4d14ee9d786c4893f280424f453587224d8a152c2a511b513262a58c3e852f0a5c29a42d589922f72055c0150d0e02aa164caab191d0b1629d82d505920b14868458f869622e21bec37d296d09e6307827883eb07d447f456983ba25d22b1c1f1137105760f8815c8abb10346634549987e30e42a48b1a870f0e1c2d092c887d30b4490f914681970fa40654559801e1ff21cbc3c9038d0df61c4837d072e329229cc7bb2111127624e8ce08917122c613427984f254ea245ca1b091630f216ad09d059a4702168c2d1058f14e416389011fbd0b1e16482c71fd90b4644a82d121260b547ee41318262223c16482cd213104c64478131211114ee902916e8a730b2c16282cd205d14ce57d8fc88a5f3e6425f8f90870314bc464954d1fd10de65148381145a0de4503452fa056237484d40cfa0ea4f1c06743879ce2058c1c3452d802254420a4c4eb09d20522065c0cb08ed0a961df82a48a3f06d491c44fd8aba375a27dc785261912a625483ce89f3132c4c5447d83020a6a067c47308e2033c5904387a59239c42d48538863f11f44b6431d9096048410e80f90665071618e831f06ce06fc08a41598c7213e449c834f070e18e2041c083038a23040ac40839182020c0e2447d9506292423e8a568197032c3ff44f78ec224721bdc8f9242506363af8992830306340c0811485230dec1484367822a0d9c52544f3843a0cca154c2a909ed12d627984b489f314cc66444f7a18a4342279c4d1098a24f225ac9e9099612d48f742a989a212e4863423f847e0aa2278d3c52422) (ReplayFast.packedGroup 6 0x114c22b401b8036032a1b3c76d06cd01ee400807a80ab015433542bb80020aea2bbc03f015a15d60c488010aed010e0f880428ad307c42b44363877e0d8a107c5cd041d0c762fc8a528027004c18e44a38946260a1b2c5c106c915be0ee86fc8197003406543678d360d9a211c801084514de2ef95be816f002c05b41bd837a196a285ccf501d60aa217ac28b057703942e593650a1606b49e8856f121a15d429b834b05721e0437d82bb283a0bd4054800f003e19e20d6c1ad000515d6140860b26ca07cc13985cb27a21a1c4a3456f8ade06b41a680028adf14dc0f985d30b66175c140936504e609bc199878112e21beca0e801f0b2d14de30595d8835b58c40d6828104e60f0c37d86828a17182c0f981ab26ca1c843958541002910f62e5843d0cfe5764ab2860710021a0c27ec3dd000510f633f8351900227521a7c5f111e90c86a8d8c3c84cf099c6854287997200045ed42758cea232a133c8d71a6509160ec838b284a10f2100c56f23cd036612c9122806b0c1c4d49410805f493c7f680d920a200d482b820114ee3d04207802f048a57dc2d88ffb0516034c3c64245806a161482b40d99ba200d482b80d9249e3fb412c900501260f2412e902f04c61a0a06cc03520ae410c229858914ee3d049278fed2bee00be11982371ff600bc8104035a5b629dc82185891fda3d0406c9021046e00d412294a3280a208415782d10566488c016820111ca4154133845d207209d49928357200a14dc34e904a84eb58c490990050a6e412a133c6450c863bdc5c680b2848b0804222844708a2191481c905509fa02ca01ad0431e8209140698034848b034c7f680d920423d0482185890402000c2099035009215d417840d981b23d0201ac201006a27ba06cc201208616242e48dd1005e3fec4ea80470466111406c94ba8403410c1228a771e8200c433f90570b124a6441587d508a6170413382010b6216e2133ca771e82099c81082370489099e53b8f41005e3fec1198245a49e3fb2017ca771e8207c4140826f048a401433f904320ae493c7f6802f0c721f0c1334245848a0d3c53b8f411ba209bc13b90050c8200b41a8902f04d6415cb228fed005e18e4821426b8bc207c428542459ba2091482b85cb050209dc1438266848b0a0430c8a771e823744132826f04ee09d413390050c02493c7f6802f11ce0964122882f0f960814157828704d6064c14580e7069a1b9c19042878bc207c42fd86ff0571099e137900504ea09dc31685e104ca3744320924f1fda191c817830904ce0a1a323ca771e82493c7f6802f0172374451f850b0756415c47382af0c0209641029297048918e612c86010c5a37441a7828104ee09d4320802d06a2114c31c4641863636d400c86e70cf918e62e18dd1205e28fc1d583b1055e1c2499582048a67202440f826f019e184c29945b99e8237447fd801d046657dca02867b04ba0abc0db902e8b6309640f290048b13103453b8f40806b103422e9039088a4b6c7f694a30f1a20847fd94490fe2401481a808d0069161e34182b9000516162299042884b00e4212457b856600b22bac445088e494c81c45618422310c6c7805500b224521f0ca27090631da01ad223105a0124232803507c10fd66ef819107ea16c2294d25500050caea2a801c826704cc195451f8a3e480c8ce451fa40612fc8c8451d832e1d12204d3730812090228dc0fb27f1125e205929888ff0a2c140865904f9112e225917322de1c448b843858eee1d843b7867713750df628a869c82470df40918709092e0e141c88c5c88e3309c50d847f185909e6238827908e513ae37286d51375071626081c488cf07c4344832511ee00a220bc10f02222bda1bbc37729690f7e2e788cc85e308dc4cf42298ece1d7c1788228848f002c35884f4840701c40ec877f2a02019a0d1c6070c8d038e31688fd06364adc2338277057102262e3802f059a08dc101402d805a034c9279081011243948ac8a771f0e10342e480470466068c2c494bb055e111422894b122c100b604490e514ee3e1c92790810466068c8ac8e79081a091ca0295f7055e038c8a9825d005a458a19bc0e5082e5652123d15908a2111c8b083df22a9068e80781a31f0e0394266923b22bd068e19b915501124394023924f210208cc8079159081a068c269824722c2114c2908dd722c50cde04490e5008e493c8408233201e45642068447048f17243c781112809073620b808482370cdc6e240898112510c7c34089850209bc88a924f210239e40f882770bc213ac285916304b2022404dc0010bf2166a044ce7903e20a0413b85e109d6142c8b1826f222a493c840825904ca022452189bf22aa0ff40e64089850213ac3168e7903e209dc2f0850b22c6046c374915f0dce1b5c927908104de445412c8265011217dc207809b22aa073643b87e110b1026e04d845b0b0a307a08dce790399022627586e922be39e4140827705721b9c36b81f10bc2142c8b1826f222a1804927908104b218b4132846d065a046c3f38877048e45540448a4d08b61614405450b8cfe172c31c44eb850209bc88a82771cf2510c7c3800309d6458c33f87790d0513ae9279081229e08dc01785c304b208043e9811b9052493c840802f22b2103494c40e3832a038c08d44e18b9e1902254c5c108a610341b244998072))))) (q (q (q (ReplayFast.packedGroup 6 0x20040db461b90021a2a246c80109190e5e40083968187200406145a5900216920e2c80103890096400802482ab20040aa437190020dc20a4c801029111f6400847c830320040c044a39002128a196c80106590b6640082d88c17200448a40b1900202c2107c801041d181e40089828bf720045254005900200122e9c801149916e64008688830f20040c3456f900215ba2d9c801148516c640089588b57200451f459f900223c22ccc80110b5165e400894e8b2b200450645939002286218ec801063913b640084ec8977200425d45899002251a2c3c801122d15fe40089ce8afb20043e2457990021cca2b1c8010ac515c6400898c81e320040784569900215a22adc8010db91506400897e8a7720043fc415d9002057229bc80111f914ce40087628a5720043a442b590020ad228bc8010b551006400840085272004149450390021a3226ec8010d05136640084dc899b200433e44c190021662259c8010b2d12c64008594894320042bf4499900215f2248c8010af111364009518884f20042a0440f9002145a1fbc8011b710f8e40084c081ff200407f43c3900212ca1c1c801084d0ae640082b88483200412042b790020ada14ac801052907a640081e8838f20040e34115900204521aaca8b0a12140c57243119002256a105c80106a9001e400817d073a062400341f3900207cc10542f189a60bc2184d2c305db2004abe857e858f0b3401741ed8706008c0f6862a857b20042c341a7834e0004248427983aa2ada114c8010931073626584cd005d032e06591d5089a478a084d24f061102769e2809d04f1038e32b93c5021102260718f312886038c798803d1fe6022481185d900960af47ef81cd104220b41f184d9204e50b4812822901c63b1c7984229a05622fc81482c7205a409c22984ad04521eec3cb82af0d2257441888b8f0a56246a114c2c7205a09641098ffe839b00dc1638229205902260718f310112073215ec0e31e620ff455a4229a532409a071c0e30785086e030800281c7038c044828a81c7038c815840f00620184163902d0b82002c333867b0d02409c00184532532209492b82511ffe1b5c45283f681c707dc0188061058e40b42e080e3204e103494c882524ae086c333867b0d020af411b82ed202208a47ff825184b23a0a114c8011ae609bc00b822904a10af607194050dd207dc36f82d084370b1c81680e3204e10340189299104212c4afb82591ffe501441587a30fae0224142922704ca3fcc02382bd04360cec25044b1846e1286374901085e3134401740e3858e12c2044c2c7205a022422990268113409c40080d30112039479883fd249e3f7c3c68ff300020b1c81684a10826408c02482f1202214cc07186e11ffe064c4b144a181ca128400140898a6e2004163902d0b820394798928710561f5400080d3249e3f7c3c68ff3119a167c2e6881f005e3ffc044825920221eec07181928a6f10340728f3088670abc99c82d0858f409c33f83dd0cfe10cc9278fdf1e6214dc2069011046e50141da82c68867111421945378dd2128637087968867111c92990248787493c7ef43b78cae14dc4e5437b978e19c2089ca5b022629b21a1c571119d0c662e187f6862f000418ac01d0bf20212189ce17068508be3bf822e80a3014407292ec85bf14ec1bd406f946e01bc03889ec851f000453d428d88a63e7a13ec5e90501097e7d18fd30e263f4211cc4d70fd2134c8f94151847210340a8423989423cda10bc3e309b22e3a109d2b1013a0fbc4a942079b120fbc9584203834e4c6c5a641f9973e188c5b8414b8ab642fa094d04108663f92086c26d151502de04f817d043a23f2040cab3166a02dc04082af021a2ec40fc8347023e04947ee4081816e2cd46018081000232ec65094a5102e1ed45598bb1069203940018f89025201c40958ca90a1e32da094c3490a02548a040cc5f016e2acc59a81d11806000465d8ca1076252943588781102e1ed40408ca902963214094833f269614042838875196d052e36187c70a022ec41a48071040619a410881270ae502060008cbb1566039400185010a1e32dc087812b01020d245d840b795662cd40e88c03000232ec4c28335194257e440b8815100a1fac2c48c5f069632145d88129016e25dc1d882071952052c11c82110426085c1198c470786031413e8a6f047a32dc12f86bb062e186c30f943b120908e64c28c4327ae29bc65b414b956607440008cbb2bf2205c3da814a840f2acc6428129176207440008cbb2bf2205c3da80710297043c0a540b798be29dc1a58ab303a20cd40008cbb194257e440b87b5051a02dc10393710f2a321409483352b15081e0878fde816f2acc1a58c8502522ec419a800119763284afc88170fba1ed440e877f076e041c10382df05ee052c6f4907b214201c41408ca90bd232cc326823906261d6c32786e70bee17c43858619016e32f2146cab318be0d2c64281291762074419a8001197657e440b88050f6a26140fb828f051a041c0a58071046632a49eb8319196e1d5c537864f0c4632f2146c1f718be0d2c6428bb1066a1b84184828d062a084408782ec8b132ec415783ab15662cd40868c0303f2049408f8fde8b0b164c0008470868311141a08001279d115e4008696877f1704439406783b2019a07bc54301ed05961df81648197) (ReplayFast.packedGroup 6 0x114480a901d0c12490c25385828557102c36f901a854722dc2b3403186420b5c7fe830503ee00c418a901f0556096441587d504920a8c0d44315862a0c14030800309d61cec21542d7862a0c140fb803103ca3fc4119832105ae407c2e58d99088a58c4a02835786ae00b2190c40d202d0b5e0fb82ab10561f5415182d6862b172401880610cce19fc00e901f202e103494c8453104a495c12881e51ff90c1603083b485af3f7420f940504b209347fe42ab8b820f5c151c453202d06a67ee8259005e171c0168583085606a4293901483531a942c1837d03510936168802d055e021e1ab946d012627042d7824d055653842fd8011025e14dc043407f8bbe01fa14ec6d30c8e1aa43578458844f089c16382d6844f3d24a4a8f2683030c8460f40af881a02ba0aec5eb00ba05720aac03f03d2177209fd1e30e264792082c6810cf617b42c6800111a622942f981050bf219fc19a85bd024a1b7c1408335000216f446981c708da05540428247075a0404418812310c60a8c2c8805503020f8c1b885fb05a202240ef964f027e29e20c0c8310202140419a8297228e4944277964f172e4f145ca8a6d065a282a0aac1c7048e0cd40aa861311060dba082c335048e0004340867b0be6163446985ed038e11b41138105054617e42de86df03020c941829407060506062fc8335000216f436f85ed048e1a0433d85f30b1a234c0e3846d044e04141518055053a18bc30887f10b02493c185851303024c2a151c2250ae605540e1847e820b089c00088d30bda17cc33d86810b1a071c2368247066a0a0408282250ae6055438f41058bf20cd411385ed0be619ec340858d038e091c151924f02090a8e0f2805505021a0421b80e30b2e0a8c1fa41058bf200042de86df11a617b42f9846d0d0204142c0831508760c1c0d981990657162c28943158bda015419285aa844f19ec00088d30b1a22942f68247066a089c18a897929ee179218ac001066a0c52164c2c90841089e00085f900c619ec00088d3114a1a040e385f3044e4bd4195458d800217e4042867b0ece0af2123c3df0002234c12385170d86040227ac00111a619fc27a4247875219fc1234483825654aa1efc3df0b1a0a1419a85f70be20a04145826501ca02e400186e30daa0af42cf960528d612ec08043df866a0a2c1ef83a901ca000c3d781010daa017c24143df80160a2c2c682850f0226fc4f786410e8a1cfc30e863b07be12ec19a8227020118eea36829e8b1b1634054863a8b1b159414280a90f021cf446986db051512ee0c280a5013e087429b44838ca204bc13f405f801a005c02f8648865b04ac0eb806d0a1102f60328d5480cf2d545318067000227f42fc8b4500da12ec5ac832d16a2120c05e8afd167a1df41a493da865b197c2fc8b4514c61e242c68657036606d459e843708ee0f6447785f315fa0d241c68b530d82165c196465f94c600044fe85f9168a01b40eb85010a1a2d4c095850916a21ba418b8ddf01c512ee531800113fa17e45a2806d03ae23bc25d85010a1a2d4c095850916a2195c2d1c6db09b9142624185a2897717e45a28a630a1200044fe806d11de2cf457e808506923e4c0adc67b0975019e5aa8b5715fa0a2c59e877f14c6019c40b87b506920764a988b4502b616fc5a945358c4614d201ec03d0005196e25694e7231d0b662558e5f05b200640978b210665156e3238a610ab5193e5c98b710c4a2e72326ca9b14fe1894550458f8442163a319cfe909ae433224fcfc70e223f12163c2cb058d0f861f08c6c8813024c9de41eb893e2d5209ec13d03d50936138824c856b006426642858d5e1024390873700160a14319868705690a162048721056e102435486af07760a14054956488131aa43578409033a1c8c15b440985020eee13280b908b1067636f8781033a0eec2b292b30df6024c93383c90ab6000a200c0e500050676370819d031205f41da80e5078506760ce94430dc20ed20cec6e1076a100407284090aca067423f440981ca499c047847e88031b8400586a90d5e4ffca36809308b2169c37b84010812000c2b292668c8f1cb439181c68c8707d442346418df654f231cc53b045914760ca851c834738c42e581a309b90b068ce908f0582453211cc7e904720bc4826462b872228ca2f2c5ab076107160e281928aeb173424c81ee8ac703ec01f943114a205f40c4827f018204d408a4541809e01342ba420b8a4a082a1b3c50d0f1221d2197c76706ce0cba243c0c70add0a5e21d8100842b039403e8335014a027c10a8297043a15ca14bd24f042a02a419a886f067a24dc2438c892a620b2210ac3350006027c05280a901be01f40ee856329a606540cd85ab03ca14ec10e8215027223b42b4854101fe16742f284f1052e4934070830707520e8c95384008ac70cd4001809f014a02a406f81dd0ff617842b18569012218ac36f830a8c57017c070433d80022af40008349067a2ab2272c9a10c0a0054ae942ff8ed20bfc914438d83b204ac0ad85070f621ed442788172c4a1392161c6e100050afe3a2838d0e7900b6161862b005e0afc016462b858221fa0e9c02303aa074c50b40b7900202da285c8010a150d3e400834e84d72004135461f900254a2233c80108cd13ae40084ea8813200420441fd900207f2075c80101d502ee40080ba836f)) (q (ReplayFast.packedGroup 6 0x9260d38d5508dd08b600f80931091052e0a589e304ba4e0a06ec039081251842a080dc843752cc171830e841f049c27d4205930e08920fbc60f0c260ae2055c6af015507d62f7839e807b0dac01e41ef855601e20f3c2bf0765075e0008229058602540009457113608e20cec67f09d5062e3618648801b005c006886101ca53641c140fb982e000450b40dd80164b74049817d031207d4014874f04e207a2046d3f50b52062c709805708f901a62ef84e70826384c1f980192586168434c869f09b900ce2ef818a805707dc19a824f00d200ac33f845f00061de427586df0e8100ae034844503ee093c11b8fa70066023406e85cd119a0ff4015830081bb07dc7d482cd09ae0c040eb808907fa12fc7d289bf03823e8407d819c811b07dc0464033846e3e9c0fb824f0cce00cc7d482cd011a079a019c1f70cf61a0411b8fa700d2111412780370bc2002c2e685750bfa0374046803281bb0abc107406983ee093c11b833501ba01a4015c2b300563dfa034c00b00d23e9c0fb808d04921f4c41480370dbe3e8c24b8f9e80d317342f0867f00d21b7c27282b681bb08dc0fb824f066a3ea416680dd0cfe01a4b0282bc81bb07ec2f0805503ee3e9c06e86670002079c1b6813a83cf3e7c229803703ee0c0421789091bda3dc206ecfa703f607dc06e83fd011a0a3418040dd83ee26fc0e080dd103e04ea06ecfa71f5207dc06e830301f212fc7d0819d037313447d2419d84921f2c9118629095e3e7428a844f0852207c7b840dd9f52134425f8fa50a363e82019c1f705ca0c04333883a805717842e6800b0d2607bc015820f0d6e1dbc302822b0c1e12f40ce86df01ba3e6c16f889704363e8c7d081b9011100ae01582eb01121784019408d83ca04ea019c5cd00161a4c0f786df056e3e8c380869d096e3e82015c2eb011200cc15785e10b9a002c34981ef03ce1dbc302822b0c1e12f43068fa70dbe03747b8802b008a3e742e184ad011a0814a5f8fa084370abc16682cb05663ea40448f7f041e227400684bc83af13442628fa90dbe3e8a0ccc1912b4904be2c087f129cd049e20080010e4a117cb0284dc81db19fc27e812f0e4a1374288819901da192c30c80652646047c093802e8333172c2b29564825f1cbc39284270cfe27e2093ca5f21e61f9201ec21b1f260394145867b0d02199c10d8f93007a423401b8127232e170438c80e5230e00e419b917707fe4a64412925704a2447404994b308120274af9812f04ba45b44308570825f4a6441292570cce086c7c980e511a60d741b283bf183e17f48bf85ef28da4b6422186951125049e10d83eb1f2503c622e925280a311c41f6848a805b014402c862d038606cc2f081f1025e4cfc1168659026e0ca40cc802d0b9e1a0407886df0b0500b62f081990316140402c812f045a0c9409b81b30c5a0004028802d0376049c6b9867f01c60aa436f83070582166c53f8a1317e22fac5f781d70a110b0600081c902160f84186819b26cd0aa62f08059025e08b41948681033204dc0d9862d267e1964028802f038607c42fa80f10dbe47f20ccc12f000218b40d981bb0a56000a097c62d09fa04bc3bc8059267e09dc26e412f9d8e016409785cf111604dc194933f04ee1b9436f862d00a200bc0e181b30bc207c407891fc825f01646b985e10316014401680590c5a06ec0f886df05524f1413b822d057a04dc0978325060e0b0408581c90332288428881c109290b0653f8bf516e22fbc1608a130bae0e543e48bec858301ac2428f8e8553016499f419984fe0c32028c059267e09dc2f0822d00a218b4001940703320af43bc86e5031635cc07a802d036607c49e2803f08ae00a43a1858b012a1184154831f016e051a154d50b039214e20ccc0590bc208b409b80510c5a000c0d986810bf2115c195418b882613ba016c5e100b208b4192933f055e18b413b820f03160494016418b855e016499f8277041e062c2f0822d064a18b490c811f228e424c0cc84d10581062e2f08059045a0c940978137267e0abc31681f704ee083c8a3802d26060b04262818b2c31083e2f081f1041d062e15792190dbe062c28f82ab0551062e372860682ff05fc0c5811480df28dc03783bd14e902be05791cc86b715e44cd4321ac9e595218ac0e50a55087604f821d0b55040e081953e860b071c1ad84b2838b0abc0e282d085eb3ef42328fb485af2f242a58bdc816319440c780b085570b342bd4257921e52a2126d0031fd6096482941f3a1de466c8478acb1f2906b6049847e83530ddc5d694b4806346cc38891b0805f405c9278fdd005e407c1f58f2f0352199c16b80312022095c17a8ffc805f114c0d68f2f081a00bc9278fdc805f3cbc018901104ba24441da802e835b06a433383dc835306b40d4901f249e0b5a0d4c1a91ffa06b4229924f1fba00dc0f98f2f081a12a4afb85fd0466207c7f841f383523ff49278fdd006e114c0d68093007203949de8337202602741ff83650f7617f42ff824d202a52e490d8ab5086207ca0d6c1a91ffa024c0d6901f249e3f7412e901100623cbc01c80e510c2536429941ad87d606a40d68ffc8353493c7ee81a904b2095c80f901107d600c479741a9a49e3f7401b82d7203e114c300842f06ca0aac0d442d79fba0fac797840d05ae1eec00180310dbe10ca16bc445088e) (q (ReplayFast.packedGroup 6 0x72c01c861512322a741404039800208242309441009e013401c41cb8dbe1b8400180010395018e00086e100c5084e36f86e109f907be35483bb048107469058fc4839f269c7e241ad84b2073a0d5d21129f6159a090c0010241068e082802c8333000446985a283070ab4084417f8bbe0004140819908fd05ce00083fd030605cc0bf822909e9060e1fe85f3118505fe00088d30db60af20b9c00111a61b6c15b415189ae05420b4c1cd23c1059625f8fbe829b19fc0a6828a829f001c08f414d829a000415d826b053d053600a89fa826b094400081be82570cd411382c721560b3c2018fe081571c84055412191a6163428b41178586000a01cc60b2779003601c800d1065044e291840e81b303648cf41118b9655940d1410da9ce1b0c198851303661eb2051c00725b900c61458bbb17b6028c088850d17aa54c40f0810d0f121404147858b022600c458189bf01524c6c0cd95d9179652ac3c14113aa620434147834517522e7436181131796028405382a882270f545e24111821a1002018c12b03b2043cabd814f17be1ec42aa884f10aa00c45ec410d95622f6a06dc67b01b60af2083c4e71d26384a07bc00111a61b5c45240f589f2098203dd4150c2d00ee55a803b08321d5201dc03b00f620ca079cf2709ae3d62061c8cd10dd03060f683690199009e20b8112802b00543708015092206ac013801500021ba439d83510152508411c4027802a1b8400a80010922203400a80010922002c1a895890639005601380c1024e005427b800b087a18dc18e40158182009c00581270e561c8421382b725a20052013c0f30182049c00080f1264a1cdc1d380c328a21c9c39880e50576039c06f8165087e566c25584ed0d3a4ba4b0a830d004e029c0b440f381821cdc0619451024e0eac02d842a8187030403285cb01ca17c415e87670b2903061c2800101ca172ca7882bc817b05fc44b40a3851601b60608c35151e01b40b88c1701462fd461e85052a6230845c28349071a55ec1ec83db188202f461740a385961b32036cc1713862a3c0ec802300da30a40608c350256030c620877d01460f3461e881b102a204443389570a960d0c083811117ea03cc60583a302e630ec377849b2c76113c28c40f38de20a42061c023263630f2051c6a1151e076401180c1186a04ac3be83cd102e206c4298811187a028c4ab853d0aae1a941a18c3b17ea041c26186f304aa302c5ff834b0fe9028e01181df0f5901b661e806d1842028c62088452c1a008c31a8c170aa603cc61d40a380da210c610406d818230d4547812b0a0e211401180c326ae1e142af8a1d182e04d40368c2f048a4eac5fa858b187606cc0ab810f0a8605341a18907014624d2061cc41151e030461a8023182e18d40798c3b2756290406140f38efa2a3c0e883cb1036204440b8853018200c461a40c3943a04d461740c1987a16fc14540a3867e0dfc5ff409984ee06dc145407980f207bc83e408f8306114c22391ac80a31534580853f15fe111445780b2806303dc3a8822c802700c48da4007800e1ba40ca817d031200fc36b808f00a206240be8315000e1ba40cb803f0026070c07a85030696197420d81c1047d004e36b803f00a206240be80070dd2065c08a8099002606240be8115032a002c01f81170caa030414440998b524b2425a408f8516002c06184d880a3062401f82f7050a0264369850300270d3402a8012800f1ba401f805102421ba402880a300020654005817d031200fc360848d011e001caa1408f811e06b2051c195001606249d781370962001a028c03f00a2384437481970dc212d2028c00102fa06241e1803f289a1ba417b80a30cfe1f3c0be818900a217e4002810c80a314741578001249e1f3c0ca800b032e00fc10d8213000e02540498051070e03ca109c001238e0b7a051c11702fa062401f944d032a002c0cb80a3073a001c29d821285bf106c611859b04bd084e33f846104260b7c140413d827a08cca0242df8cb22122154c05f0b59063e0c782a900050b2e1c58389004502ae3c080aa845b141424141358a0e0cb2013c135004d02ee3ae80ba818706cc061400f801e08b2161c5f91569016e00083de8037006400d404380b6010a160c5f7069d0ace04f8568848b0d1412240bb8ed202ea155c33506dd030e0e180c28293052418842a981ca15c2152c0e50451005e026804f002e15da146c35705a109e61528327060909c64fd84eb0daa1622128c3d11785067e19096531721014e56a825115ae014c56c8a890c46067c033839b0a9e2adc13c95e70ea614d20cfcab703be014c56c8a890722094456b86230ef61e242c59239263e14f42868ad315a2126c6ff819f10c9014e544825115ae2adc3bf8ad526361e14033838f00a60784457858b15a614f4455405384a22b5c02989ec84a317e456a8ab7118a17cc2f682710daa0944569846d081d09c600088c504e2056c2de42718bda17cc3c5800100de2b0453a89ed156e076c4628ad90efa09c41e688b3103608443d5831708aa2b3c1fb8d6f254215b2138c77d0f160cd408282a7126e019c17986c307264cec2a7865327be20540e386a110ce1bb438e4251800217e4037808514ea27b40ed88c50a1a1ba4568801d0422094456c877d0dde22cc082806701ee541499d42518daa145a127c04927c9) (ReplayFast.packedGroup 6 0xc4927806d00d6039443784df039208540a580030daa1b9401c833d25d2022c2bc81e7249e01ac000806d006221bc26f92e900061b540a585790f7213ec37281c9067a159c37a8215010600e403e82c1050a3422045c00100da052c0a385ba81071bdc38183b080d70004018924f01ca01a600a8001051101860c684f7001609042f0829e8033001c1e9401788ae0222009c1a70019003e00c885e801b00340078001249e005c05180390cfe536c009803904ba22a200bc00f001a005c33f822d249e04a401c84d70401005e006867b04c60ae2009d0c109ae3f92006c013001e493c33f8001007219ec340800d029604c400b806101ba102418580831735005e00b801c801b003400bc00f2886493c33f81e50006072436f80168027003c927867f0072004c0e48017840204140a382908027004c0f2800d801a0072009c67f001e493c0a580010026094400e824504ba35cc84481051e41004e007924f007219fc0a580dd1d8e05a2007c0130a7a003a009c0390002234c33f8017002649bc31f859a8027005c00980690002086c50f4017802600e433f8017066a01ac3a28001143e035c3d488190cf630640ed83c5011630fa035c017066a004c000837300d6287c60c80d703b604b2035c06b00720004469867f24de18fc15280fc802f493c00980390002005c0358099116a02cc04d8c2b07522fb204dc67f0002032c21281d0802f493c0348013007219fc000874502622fdc60c830b15220d247c780172881026603580010cfe118404a80990452063c9de40999f86134c79b406b8cfe0004a2b80ef05c5004e33f8039002601a4000800f00d649dc0b0800d093d004e09f801280d7003c33f803900d201ac763849e80d700040b0939d0a9e008a034c001249e2ddc2fc8b7902e62e1c3be806914122ddc0ed83cd10361eac2cd80d6801f0004469800f02b6003c00088d305021964035931b0b4614a2035c1730bf2307a007c281249e003c034c863066a00e408280bf028e266a007c68100721964333806916ee03ec60a800f013201ac04140998cfe30641b98b770cce03ec000806b24aa0952007cb770cce03ec01c86590002026c01192610fbe01ac06b823b0f4e08443de800f02f24ef4113406b80d62a12034c001013202b45c18a1b187e1df4034806b151902b601c800111a6026c01181d3078a206c3e0926102f24dbc4cb87c31429026e000937d273a53140a188a881330dcc01c86590cfe026c0458c3f05860952045c6810072000446980831e4207b4a2080da810700049be939d032e155c9508ef705263b1c7df84811e6d01a660a8a1b04320f1a02ec007028d012e201824e80772cc412389d2803f007c31588e8803f22c4685401989ae12fc81d401194ee00ec88580110bc201541e78239003e1b9c02e8323275e012c13b84bd05b2006429084730611017637383cf256e222c13b801900961b04303401f8d0219ec36b804a8023022c7e6814d0eaa0f3c11c805d0bd64f1c942921112625354104822b00aa01a40008681081e148c149801101321e5c12e81ca8023007c0088239000206940c380ac80d31b9c2f580550456535402e893124224a147e681f1079e08e40e38523017601a40d28579030e08342b540698412020c03481688107039c0cf4069879e08e41ba86e307ca1bfc03481dd03be2882034c083075e1e5a025c3cf047212840e3852308d100ee0798233042200ec1fe804b156a3f32025cec7083a01a40a880ae8077044c079803b0466012c37483dd1f99012e119867b0d02012c53b8fcc8097053401b82f104660844763841d094201a40e684d71e7e3cf479984532532176402589411042119441682171e69073601b8fb51fae3f542ec804b08a64a644a0882105ea20b410b403b822603cc108802f0b0600f401a82b109ae01a400e867b0d0219fc15a803b22f614b422984a3128211948c1411381e608cc0b48ec701f903ce07986e9011503ce980802e810b00d400e80010c060214118808b083214b4178811301e64342089d64901e719ec3408607052613a4089408b839a18ca042c035003a021420c910a810b022c00e40358c06038401a8085046a2ad411280f30462135c7944225844a08d611b82352575089607982311ed9021630180e1006a00bc1588085055900d601a802f09ae0ad2070d4e7095a089201ac603006a0c1c07040358cb612b401a850f05f90ad601e81ff08323e62158c02f01ca0ab626b83a0854700c45b88b99172e2e7c4348af68523135c09440e980c203a4a85428f80023422144c14d0b96030a142c4b909a20bc48ed93f5015d09aeaf2866e84c32e0c3118bdc84b3501c084420b868a00ba0afc20b095d045601c89b281a3110428f405780ae0a04062825880af001c0c481150502015c06892b8822b0a04019828b04ca02e432c811502be105400e921100ba0e7419782a284b306240be80330229037607280dc81470534051814a827f1c5c09f42559f8a0ac47cf425386360ad43ec423f807208fa128c5d522d109164d1918a847f43047e38237231908b6177814e84531064152422789ae3f1a10dc06b1521084e1a080528413073441a41f583ee094a0e5c47916e1018e00391f8809f43bc8cd8319211d013604981c88073084c37086df000219fc340867b11a6126403181f50006)))) (q (q (ReplayFast.packedGroup 6 0x16c401c87ad01d6180a021c03906cd00ae0f48062802f00ac00b8f4b00720964092402b802e3d2c173803903f5005e7cf80431f4e114c0158f890dc23ea40dc80431f3e3e9c229802b1f121b847d484d7002d010e7cf814d0cfe3e24015844701e23e72015c04300560b34a0284cb09a212fc26b89091f463e947d0808d0111010e01c8fa8806f002c0008a31006e082c465404181ca034c7cb94e521e100de005800104e9002e005805d00161ba437081688053000409394e2801f00fc0f480b70239002e0728003001e00a400586df08ae010c0208403006e4722020c0290bc2015407280030dbe002c02585c90082003c92780d300da1e7c02282b3028d010e9e380c50456039c01f8155008612c2005c0410016003c07280030dbe00dc22b8fc28053012c020800f01ca000c02680291eca011c7e180511f8e0b343f187cb0fae015c08d8faa80af0394046816480a303941da40478052010400580e500061b7c01bc0e5006e000a014c02908060104007804d008e115c07381470c3647243d6824705ad011e00780e50006015c0a3403787fa039400081c1050900a602585c900820394001804d01a600a436f9109059a1e7c25f8045011643ea014c04b0b9200dc020800f01ca000c014804d00d60004069878d008e336c3e6844500ee0abc19d86250f3a047c3eb824700ae087c32291ca8097039492780030dbe430400784d114aa50d485e4041801e013410a8146801f493c014804d00d60394025805b00e6003c03d80410c4a01e4034812700a2136a020c9e5008224da03dc0bf008205ac5bc400f80e60134025805b01ca00a400a800f13a2008c431854d00ca11ec26d872912e202fa007c0e500060134014801500f2143c039804b00b6493c03586250f360a9c36f807b001d01ce041804d249e012c0398281018a039400187810a1e021c43e800f0d3a130418381b3052d021e13280b90d5e1ac436881ef0202169c11185d70891020e07280030dbe012c02680e500061e04927807326ae016c43e808302020afc22d812f0a25020e3c0887d00ca0c2c18386d50af21a7421f407381ca000c0008015057618dc093863d0502099405c80ab04e20182025c0e500060674014804d00d6000403c804b0502099405c804d01060a04026802900f201ac31180a1014e02d40398bbd068a062c2c78b9e80e7493c014804d01ca0d1c1a4886f0b1e31aa025c24b0692012c08c89d080971894a654029a49e013407280d30072000c44380df00da00a41238215010e06747e290bf23ce04540258073239601142ef84130ade0fe2014c0e5012200a4437409180d629ac52d8a7114f20e3c0ea826b0c4a188c029935714f900a600084df25d2039c06f888701ca000c026806b00d208fc12281150136189404c80530142029c0148091082648442ee85b9040900a602284d7005207a4094409b910e039405f82bd0106084c02086e3150d020e05380828133039443781e50131024606980e900e9022e7099102810f091c0548212810702841408863017e175c2c7857280f303940e7406d855e22d4a288130809b020c02682bb01ca000c000803904e213ac2e580ed00c10136043806d2316039400190890392013412e83c922d24edc26e406d81ca000c01c918d00da01e4a85808b0a8a133a045c03909c6039c5c187ad08ae266203cc0e500021384a85406da49e2de407280030002030c11f84e309ae16742e6806d005a015401782af026201e437280bd01f212f413c4083807246341fe80150106021c03682af116a04c498184d12311021e01c80872319020e0728f8f0006104c8ba8049007200548c583fd231a01ac06986252b56020c043d40709ae00ba041c083039101b629c84d70e86115c017404181ce039400180410dca1b7c00083fd0382144ca7381370962037c29b809100da040c0a49597097901b609b94e70d8613fc134843f05fe06aa020c6df00020ff40e081e10f5a16fc02080df08ae16c4007404187fa00040e080e501be16c407589c48077000410786448017002c072806b007600547e280411f1e040405f86250c46021c23d80b48083002c072803b002a3f14035834d2a620abc9278f51280a18945c1403b801603940358b7900760534927834d1f8a3d441578625280900ee00580e519123e3a005c0e500da002c0518b788017022c7cf800b1f1e05349278fc504ba3d42005c08b1f3e002c1578335007650147a892db1f8a096c7bb80e701be010404981e5078200a4324863102661d7c3b382e90e7e06a201dcf9f00d6000422286251f8a005415d864506a600ea045c06b0002021c22286251f8a19143618586810f0abca028f5105f60be407e406d81ca01b404d8b9116f220c47c7814d010e022a04dc09b014754c45c1409b802a3f14045809b010f021c14082730002137c1558f8f029e493c6d786c30ab5026e000806b0c9e07e49ab8b9a8117049404c406d81ca002c7cf81251ea2000401c8fc705a65014265844500da04447e0406d888a00047e281d104ba193425d81fd2a5a3cda035c00100da493c035814d0116052c1168a770252026437386e927b210440a08aee813327ac7e2408b81260004036848f01ca01ac0a6924f006201f436b86e70dd20ae426f81f5072e4f6488786ff08c60974a75828e81070794271406b8002) (ReplayFast.packedGroup 6 0x15c01989b308260ff406986a307ce012403a4027801e009453c80e501be02a4073803300061b7c00086d50dca143c0148027006a10ac023837505da00b4292827a804b037c05480e700a2039406f80a901ce000c01286df007a16bc014403d81ca015c01180df0152039c0018025005e1b7c01e84d700b500ee01180e5000600cc20983fd00ae00ec0a281ad008900f6007946d051a26a4593403b81ca000c36f8057136644440204023801e00ec01e802301ce037c0288a8c807b02a407280030066104c007800b0aa2161201dc03301ca000c36f800f017e218c36a85f70be255b42cf803b042a2e0a01dc99b053650e401f8642806700ec01980e50006003c00085cf0bb601fc01e403b80660004007800b008628c401d804a8087014c019805f042a010c06780c701ca000c3728061012a565c17f84bd0b25014e02180cf018e00cc000800f09be5514140803d09e20884029820480bf003c01980010086002c0df82c901ca1ebc2eb843b019e031c00186d500be014e05380e708cd010e01980e50006000436a87af001e002c02181bf04860b22021c033006f039400a803708ae101201bc0e500061b7c00080348067014c927800100ae0054072800f001600dc02182bd0dda00cc518804b0302547c0ec85351a1201c44b94043aa8a00dc00080e500061404007800b1462069ca8f80a92af6234201bc0530002015c07280030dbe003c005803304ce069ca8f804328d601942b29303006d010e07280030dca1b7c02b887d0daa0af42bc81668067014c92780e500061b5402b8015001e00cc0218c1f2a8a0af40b685790df64ac42e2404381ca000c02986d5002a010caa285788087002c072840d1f2900ce072800300021ebc02180530dca15440199545057a0d8430f83b106be25ec1fd40538002003c005805300c6019c2a8826680cf019c0298001001e002c034866501520ee2034c06700c60004007800b07221544a8f406780c6014c000805701ca003c005801722ca45c4203806880c7014c000805701ca003c005806700c6005c8b8840d00d3342460f86231a15019e0298057002a039400186df001e002c7ca844b081a342a031c00101ca000c03f85cf0066003c00580670152018c0d3406781ca000c36f800f019a14c43424063818e182a029c00101ca000c37286d50382015c36f800f0016187448f86f90df6014c2ef81070bce300c0b881dd0d1e080c22685d302d9014e07280030dbe015c000891f0df6187400a800f001609246aa868f11a20604a8f805326460f1440d80810f824c5202bc0e500060004275812700ad014e0078c02802b014c29e800f0016018c2c280a1002a118407280030dbe019c372862080cf014c033406381ca000c03184131aaa005429e86df28d6019e00785d1099202a46134063802a14f407280030dbe003c00580010f5e26fc0c08665018e010c054859d0b9e1184050842d0a9251acb1086fb1aaa00cc07380670a6e05bc2dc81e9129a2fca00ac0e50006003c0058001002a172c3d780430301014e29e80e50006015c06f805300c6002c007800126aa02a45808a7901ce0144005800f00024d5405080a701ce0132031c0e50006018c209855080c7003c02580e50006000436a800b037e028405380a90a7a1b7c069846100ce2e6c216954f28d606bc438806305524842025c04b1785019e07280030dca029c054924f0dbe0abc0f383e880a7014c29e806080c70644140406181be039c07280030dca493c36f800f0a2603442b1814908564ba404240598bc2037c92782b3042a02a405280590162042a02dc0d92125014e02d80530152039400186df028e0bc202dc4510015014e03e80e7249e14f407280030dbe016c029809f00c2143c36a86e50be217dc2cc80d1070e10aa030c0e50006104c92786df02f602749e2816302161a8c189819503fe1354017405380fa016c02980e701be0144033405b8a7a039400186df001e08542f184c680af1b7c0008015057609c427585cb00c101460878025005d013614082650172003c210846b13b2062a025c287001500f60058001007a355451840438002070403f8a22807b002c00080d310e2355401dc3492a3d003e927800e8073037c05284bb043a0682013c0430a3d003e14084a503c21eb4072800f004e015407585bf2a621e240f8800b000209dc18886df03821b544e28029191220c425d835b0349009e2f0800f804e00ec0f0803d07fa037c00a8115009a003c01c804a801f037c528800e809b539c2d884ad0b5e16842db828280970394069850b1e723fd41638cda807700f401381e10ae6070c01d8039022a55fc08680e108ae142c163804c807b009ca9880390ae6070c01e810d01c2010a023c0250982160a01ec1e1087203ac01e404581ca0114ac0804907cd010e22b8582805300f4215858301fe057a013c043008e29040f087ad01524d5c01485bf2a62115c06f81150982012c72a8027055e00e4026c00b01ca034c28589c50cd9009e0728001004e0a8c01782a1007204aa025c1e1008e1eb422d90750501011e0f087ad0b7e54c43c4800b00020dec063847505fe011c2ab81850afa05ea023d5970f3604e42d281bd0a6d011600580e501a61574351404181ca250c020403b83c2000401d935709d655fa021c00103c254c40e0804301be)) (q (ReplayFast.packedGroup 5 0x45c33d819902460eb400b82d1008e31b2018c559006101362fc83b680970174763801d0daa051c01f85e1031205f40d18639096214ec3214019801e0a0400c86590bf206dc07b8013069617a200cc00f01aa0052000c0010031007e000801e809300040cf404780020c82022c00107c1010e0008560806300c4279404180020ce201ec001084500ee000839880730004037403780023c8201ac00106f100ce01887c2805b0004474402980622292013c0010b350086018846c803700c43174015800202ca007c0010515002e0f180018052111400a81dd001e002c000801b014a027c06f80210d5a069caa2855102ba0a7c0b6802d03ee481c002401baa6200a42228015001e002c000924f000e0a0413280b90036009c9aa40318b6a0a02014c021005100b600a83f1090d00a600786e9002a02a40148015001e0cd40058001000e493c01681be805300a405480148053003c374800f002a493c0038029001600049aa8335005b1b8400840299082006e00a81dd013e003c00380a5018e0a04aa29075278a006c0ae827f007206442dc834d0bd20e8c1034015801e493c00a8147004f0cd437086e900210056010802905c200540138001006200845dc8a7916022f743bf8175146a2e6c1d28bb0802b002c01080291706565c0009355018e04d4018802d177229e4580877f0a8e05d451a80e705022f5c5cd8bb12c3e0052016c021179200a600080310042003c19a802914f22c04874828104ca02e430d810f01122ee4117881b0f8205e429e829d004229e45808029021e186c5c1800f249e02840a68781035e21f4945824c805300845ee802780421c2416a80212646009c11e8709000200c4007833504ae1c245dc8b8304c24c6443d40278e120084007833526462ee4580839310f6206c3e0936f02ee2ec40a9815717ae1c1416e8e38804b033400b4023866a0042010cab1001d005671c83ef05320d8a007d24f00660394001841300420054007861b004617840f88015001e039406f80a901ce000c36f802506160c1c2dc80970a760d6401980e500060ec436a85f70b3d009601181f1002a003c07380df01ca4ba408082bd0bae0cba011c015001e028405380df01ce013401b8014801f003c313800a802b003c0058001004a4d54013801509be00940058001001e4d5401380150cc2039c02b802301be016402881ea802b015c3e480150075009e07283952b320af200ac0e500061b7c04982b100660ff402b801501ca000c36f80d308ae10d416281f2804b039c02b80df00660ff400a80e5088a02a405380250052009c14a8457055e07940278f948053008c07280030dbe) (q (ReplayFast.packedGroup 4 0xc0008019002e006e3c592772542154ca1080030dc219ec0208293079d005e000800d0036005c01d401b8002006c00181210cf603dc1d6401b8006493c370800105de008a00bc28103ae41d2009c40d0816097a002c40d002d0006001803300061b5c2f685f30f0e004c00681210cf6103c000834d000a16cc00e801b007e001c90f8030803b124c91f401b801a000c370924f2b7601141aa8380800b0084370924f128a20dc19981bb0366070c002802b08ee0714022400180061b5c009840f0cf61e1c370924f0242000400d86990afe001caaf80f48003000c370834b002619ec36b8787001a16bc2d9801d034e000402680070305007600180130b6607dc1a582af001a493c090867f088a05fc13e826d005a007c522813d0275004e00186d70f1648e40da867b00660b6a000c00d00061b84090867f006a1e6c00b84cd00720424000808e8007048433f8027000617e42f985ed0dbe012c36a867b09ba00a49278021003a0154017830b060e25143089229002653d4012402f805217e402340278006144400e8027004b04849278037028e1b7c44585bb13360b440248024804f21149ce819b00864cfc137924f020a19fc017810b004d00961d98024805f0ed47cc852f09ae134401794351f2900d624e803509120562023c125156a) (ReplayFast.packedGroup 3 0x78a770bf2000c3748003000a006400d80050002001c0eb87f0800f000c0028001001a1b84927833501c600ec1168010800b00040058005278e09b2002c00b00060004316800d0dc2493c090867f0cb2005400380170212064c00294eb0fda004c00440158016000400681210f1648e495081b1006e079400280c11115002e00080030dc20484140865900161e2c93b92a1008200540648553052603d2005c659000618b4003800b002f000c2f086810066094a005c0030dc2042400b4007800e002c01e40178006493c3708335029e064c0088b908003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33729 : (runProg 6 (evenMask 217) (s33729,get4 s33729 0) p33729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h116 h124
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,(R Z7075 u104 104),(R u1 Z3 1)⟩,⟨Z887,Z4762,Z887,Z887⟩,⟨(R u34 Z1820 34),(R (R Z5352 u86 86) u96 96),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2707 49),Z6219,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3861,Z7226,(R Z190 u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4939 u76 76) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2036,(R Z5583 u48 48),Z2036,Z2036⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6466 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4194 u84 84),Z7375,(R u65 Z449 65)⟩,⟨Z1335,(R (R Z5069 u48 48) u84 84),Z1335,Z1335⟩,⟨Z2242,(R Z5775 u48 48),Z2242,Z2242⟩,⟨(R u127 Z3164 127),Z6670,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,Z4482,Z7665,Z704⟩,⟨Z1507,(R (R Z5203 u84 84) u86 86),Z1507,Z1507⟩,⟨Z2492,Z6022,Z2492,Z2492⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6811 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7117,(R u65 Z29 65)⟩,⟨Z960,Z4813,Z960,Z960⟩,⟨Z1875,(R Z5379 u86 86),Z1875,Z1875⟩,⟨Z2767,Z6272,Z2767,Z2767⟩⟩,⟨⟨(R u70 Z277 70),(R Z4006 u96 96),Z7247,(R u70 Z277 70)⟩,⟨Z1273,(R Z4976 u76 76),Z1273,Z1273⟩,⟨Z2121,(R (R Z5659 u48 48) u96 96),Z2121,Z2121⟩,⟨Z2965,Z6512,Z2965,Z2965⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4236 u84 84),Z7432,(R (R Z509 u76 76) u106 106)⟩,⟨Z1375,(R Z5098 u48 48),Z1375,Z1375⟩,⟨Z2326,(R Z5811 u48 48),Z2326,Z2326⟩,⟨Z3208,Z6710,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R Z4542 u96 96),(R Z7698 u104 104),(R u15 Z728 15)⟩,⟨Z1525,(R (R Z5236 u84 84) u96 96),Z1525,Z1525⟩,⟨(R u113 Z2527 113),Z6124,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z6833,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3686,(R Z7156 u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1027,Z4871,Z1027,Z1027⟩,⟨Z1922,(R Z5416 u86 86),Z1922,Z1922⟩,⟨(R Z2801 u86 86),Z6318,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4080 u76 76) u96 96),(R Z7277 u104 104),(R u79 Z328 79)⟩,⟨Z1297,(R Z5012 u76 76),Z1297,Z1297⟩,⟨(R u42 (R u34 Z2145 34) 42),(R Z5709 u96 96),(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6587,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z580,(R Z4284 u86 86),(R Z7473 u104 104),Z580⟩,⟨Z1402,(R Z5145 u96 96),Z1402,Z1402⟩,⟨(R u42 Z2354 42),(R Z5863 u48 48),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3226,Z6747,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z750 79),Z4610,Z7729,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5269 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6151,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3456,(R Z6864 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7179,Z141⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4911 u76 76),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5531,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 Z2850 127),Z6408,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4126 u86 86),Z7305,(R u88 Z385 88)⟩,⟨Z1318,(R Z5033 u76 76),Z1318,Z1318⟩,⟨Z2211,(R Z5740 u96 96),Z2211,Z2211⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6627,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4358,Z7629,(R u79 Z647 79)⟩,⟨Z1483,Z5169,Z1483,Z1483⟩,⟨Z2389,Z5966,Z2389,Z2389⟩,⟨(R u127 Z3250 127),Z6770,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4712 u48 48),(R Z7826 u104 104),(R u79 Z793 79)⟩,⟨(R Z1788 u33 33),(R Z5317 u86 86),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6184,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3517,Z7044,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7096,(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4768 u84 84) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1827,(R (R Z5359 u48 48) u86 86),Z1827,Z1827⟩,⟨(R u113 Z2732 113),Z6230,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3874,(R Z7231 u104 104),Z194⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4943 u76 76) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2043,(R Z5598 u96 96),Z2043,Z2043⟩,⟨(R u49 Z2930 49),Z6475,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z462,(R Z4206 u84 84),(R Z7382 u104 104),Z462⟩,⟨Z1339,(R Z5074 u86 86),Z1339,Z1339⟩,⟨(R u42 Z2257 42),(R Z5783 u48 48),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3177,Z6675,Z3177,Z3177⟩⟩,⟨⟨(R u70 Z708 70),Z4510,(R Z7669 u104 104),(R u70 Z708 70)⟩,⟨Z1511,(R Z5212 u84 84),Z1511,Z1511⟩,⟨Z2503,Z6102,Z2503,Z2503⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6818,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7122,(R u65 Z34 65)⟩,⟨(R Z965 u84 84),(R Z4838 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1896 u33 33),(R Z5387 u86 86),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2775,Z6278,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z288 70),(R Z4034 u48 48),Z7263,(R u70 Z288 70)⟩,⟨Z1285,(R Z4982 u76 76),Z1285,Z1285⟩,⟨(R Z2130 u106 106),(R Z5668 u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z2992 124),Z6519,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4244 u84 84),(R Z7437 u104 104),(R u15 Z518 15)⟩,⟨Z1387,Z5112,Z1387,Z1387⟩,⟨Z2330,Z5825,Z2330,Z2330⟩,⟨Z3213,Z6732,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z734 15),Z4554,Z7706,(R u15 Z734 15)⟩,⟨Z1545,(R Z5244 u84 84),Z1545,Z1545⟩,⟨(R u113 Z2531 113),Z6134,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z6838,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z7161,(R u1 Z92 1)⟩,⟨Z1048,(R Z4879 u48 48),Z1048,Z1048⟩,⟨Z1926,Z5453,Z1926,Z1926⟩,⟨(R Z2805 u86 86),Z6330,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4090 u76 76),Z7283,(R u79 Z340 79)⟩,⟨Z1301,(R (R Z5017 u48 48) u76 76),Z1301,Z1301⟩,⟨(R u42 Z2149 42),(R Z5716 u96 96),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,(R (R Z4298 u48 48) u86 86),(R Z7571 u104 104),Z585⟩,⟨Z1411,Z5151,Z1411,Z1411⟩,⟨Z2358,Z5911,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z6752,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4634 u48 48),(R Z7778 u104 104),(R u79 Z754 79)⟩,⟨Z1629,(R (R Z5281 u48 48) u84 84),Z1629,Z1629⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6156,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3465,Z6870,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z155,Z3810,Z7186,Z155⟩,⟨Z1142,(R Z4918 u76 76),Z1142,Z1142⟩,⟨Z2002,(R (R Z5538 u48 48) u96 96),Z2002,Z2002⟩,⟨Z2862,Z6428,Z2862,Z2862⟩⟩,⟨⟨(R u88 Z396 88),(R Z4146 u96 96),(R Z7336 u104 104),(R u88 Z396 88)⟩,⟨Z1323,(R Z5046 u76 76),Z1323,Z1323⟩,⟨Z2218,(R (R Z5749 u48 48) u96 96),Z2218,Z2218⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z6636 u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4406 u48 48),(R Z7636 u104 104),(R u79 Z658 79)⟩,⟨Z1494,(R Z5183 u48 48),Z1494,Z1494⟩,⟨(R Z2396 u106 106),Z5984,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3254 127),Z6775,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4735 u76 76) u86 86),Z7833,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1798,(R (R Z5329 u86 86) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2635 113),Z6191,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3527,Z7048,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7107,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4780 u48 48) u84 84),Z917,Z917⟩,⟨Z1836,(R (R Z5364 u86 86) u96 96),Z1836,Z1836⟩,⟨(R u113 Z2743 113),Z6242,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3881,Z7236,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1256,(R (R Z4951 u76 76) u86 86),Z1256,Z1256⟩,⟨(R Z2052 u48 48),(R Z5607 u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u113 Z2946 113),Z6486,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4214 u84 84),Z7394,(R u42 Z475 42)⟩,⟨Z1355,(R Z5078 u86 86),Z1355,Z1355⟩,⟨(R u124 Z2285 124),(R Z5792 u48 48),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3194,Z6686,Z3194,Z3194⟩⟩,⟨⟨(R u70 Z712 70),(R Z4522 u96 96),Z7674,(R u70 Z712 70)⟩,⟨Z1515,(R Z5225 u84 84),Z1515,Z1515⟩,⟨(R u49 Z2510 49),Z6108,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,Z6823,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3645,(R Z7138 u104 104),(R u34 (R u1 Z39 1) 34)⟩,⟨Z972,(R Z4854 u96 96),Z972,Z972⟩,⟨Z1901,(R Z5403 u86 86),Z1901,Z1901⟩,⟨Z2779,Z6290,Z2779,Z2779⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z4054 u76 76) u84 84),Z7267,(R (R u70 Z296 70) u86 86)⟩,⟨Z1289,(R Z4996 u76 76),Z1289,Z1289⟩,⟨Z2135,Z5679,Z2135,Z2135⟩,⟨(R u124 Z3004 124),Z6530,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4262 u86 86),(R Z7454 u104 104),(R u79 Z551 79)⟩,⟨Z1392,Z5128,Z1392,Z1392⟩,⟨Z2341,(R Z5832 u48 48),Z2341,Z2341⟩,⟨Z3218,Z6737,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z742 79),Z4572,(R Z7714 u104 104),(R u79 Z742 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5254 u48 48) u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2535 113),Z6139,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,Z6852,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,Z7166,(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R Z4894 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u34 Z1935 34),(R Z5495 u48 48),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u63 Z2826 63),Z6336,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4102 u76 76),Z7289,(R u79 Z346 79)⟩,⟨Z1305,(R Z5023 u76 76),Z1305,Z1305⟩,⟨(R u42 (R u34 Z2153 34) 42),(R Z5722 u96 96),(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,⟨(R u124 Z3100 124),Z6610,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z590,Z4314,Z7586,Z590⟩,⟨Z1452,Z5157,Z1452,Z1452⟩,⟨(R Z2372 u48 48),Z5939,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3237 63),(R Z6757 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4678 u48 48),(R Z7798 u104 104),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5298 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z6166,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,Z6876,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3826,(R Z7195 u104 104),Z161⟩,⟨(R u88 Z1158 88),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),Z5551,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2883 u24 24),Z6434,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z423 1),Z4158,Z7341,(R u1 Z423 1)⟩,⟨Z1327,(R (R Z5053 u48 48) u76 76),Z1327,Z1327⟩,⟨Z2229,Z5756,Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6654,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4432,Z7641,Z671⟩,⟨Z1499,(R (R Z5194 u84 84) u86 86),Z1499,Z1499⟩,⟨Z2401,(R Z6004 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z6782,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4746 u76 76),Z7842,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,(R Z5334 u86 86),Z1809,Z1809⟩,⟨(R u124 (R u116 Z2681 116) 124),(R Z6207 u104 104),(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3538,Z7056,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7112,(R u65 Z25 65)⟩,⟨Z935,(R Z4789 u86 86),Z935,Z935⟩,⟨(R u116 Z1864 116),(R (R Z5372 u86 86) u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2753,Z6258,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),(R Z3976 u76 76),(R Z7241 u104 104),(R u65 Z237 65)⟩,⟨Z1262,(R Z4969 u76 76),Z1262,Z1262⟩,⟨Z2083,(R Z5643 u48 48),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z6506 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z502,(R Z4222 u84 84),Z7425,Z502⟩,⟨Z1366,(R Z5083 u86 86),Z1366,Z1366⟩,⟨Z2316,Z5804,Z2316,Z2316⟩,⟨Z3198,Z6696,Z3198,Z3198⟩⟩,⟨⟨Z716,(R Z4534 u96 96),Z7681,Z716⟩,⟨Z1519,(R Z5230 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z6118,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z6828,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3668,Z7151,(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z992 u24 24) u52 52),Z4863,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1917,(R (R Z5408 u48 48) u86 86),Z1917,Z1917⟩,⟨Z2791,Z6302,Z2791,Z2791⟩⟩,⟨⟨Z300,(R Z4062 u76 76),(R Z7272 u104 104),Z300⟩,⟨Z1293,(R (R Z5006 u76 76) u96 96),Z1293,Z1293⟩,⟨(R u42 (R u34 Z2141 34) 42),Z5699,(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,⟨(R u63 Z3035 63),Z6579,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4274 u86 86),Z7466,(R Z562 u76 76)⟩,⟨Z1396,Z5137,Z1396,Z1396⟩,⟨Z2345,Z5856,Z2345,Z2345⟩,⟨Z3222,Z6742,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z746 79),Z4588,Z7722,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5264 u48 48) u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z6146,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3437,Z6858,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,Z7173,(R u65 Z128 65)⟩,⟨Z1083,(R Z4900 u48 48),Z1083,Z1083⟩,⟨Z1958,Z5511,Z1958,Z1958⟩,⟨(R u127 Z2841 127),Z6347,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4112 u76 76),Z7298,(R (R Z377 u6 6) u24 24)⟩,⟨Z1311,(R Z5028 u76 76),Z1311,Z1311⟩,⟨Z2189,(R (R Z5728 u48 48) u96 96),Z2189,Z2189⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6616,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u15 Z632 15),Z4332,(R Z7617 u104 104),(R u15 Z632 15)⟩,⟨Z1479,Z5164,Z1479,Z1479⟩,⟨Z2382,Z5960,Z2382,Z2382⟩,⟨(R u63 Z3244 63),Z6763,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4694 u48 48),(R Z7821 u104 104),(R u15 Z764 15)⟩,⟨Z1765,(R Z5304 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6172,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,Z7037,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3832,Z7215,Z165⟩,⟨Z1171,(R (R (R Z4933 u48 48) u76 76) u84 84),Z1171,Z1171⟩,⟨Z2029,Z5572,Z2029,Z2029⟩,⟨(R u88 Z2889 88),Z6446,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4178,Z7351,(R u65 Z440 65)⟩,⟨Z1331,(R (R Z5062 u84 84) u96 96),Z1331,Z1331⟩,⟨Z2237,Z5763,Z2237,Z2237⟩,⟨(R u127 Z3153 127),Z6659,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4466,Z7658,(R Z696 u6 6)⟩,⟨Z1503,(R (R Z5198 u84 84) u86 86),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6011,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z6788,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z875,Z4756,Z875,Z875⟩,⟨Z1815,(R Z5340 u86 86),Z1815,Z1815⟩,⟨(R u124 (R u116 Z2690 116) 124),Z6214,(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3553,Z7066,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z7078,(R u1 Z4 1)⟩,⟨Z888,Z4763,Z888,Z888⟩,⟨(R u34 Z1822 34),(R Z5353 u86 86),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2719 49),Z6220,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3866,Z7227,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4940 u76 76) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2037,(R Z5587 u96 96),Z2037,Z2037⟩,⟨Z2912,Z6470,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),(R Z4196 u84 84),(R Z7377 u104 104),(R u65 Z450 65)⟩,⟨Z1336,(R Z5070 u84 84),Z1336,Z1336⟩,⟨(R u42 Z2244 42),Z5778,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3165 127),Z6671,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4494,Z7666,(R u70 Z705 70)⟩,⟨Z1508,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1508,Z1508⟩,⟨Z2493,Z6023,Z2493,Z2493⟩,⟨(R u127 Z3292 127),Z6813,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7119,(R u65 Z30 65)⟩,⟨Z961,(R Z4815 u96 96),Z961,Z961⟩,⟨(R Z1892 u33 33),(R Z5381 u86 86),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2768,Z6274,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z282 70),(R Z4008 u96 96),(R Z7258 u104 104),(R u70 Z282 70)⟩,⟨Z1274,(R Z4978 u76 76),Z1274,Z1274⟩,⟨Z2122,(R Z5660 u96 96),Z2122,Z2122⟩,⟨(R u42 Z2982 42),Z6514,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4238 u48 48) u84 84),Z7433,(R Z510 u106 106)⟩,⟨Z1376,Z5103,Z1376,Z1376⟩,⟨Z2327,(R Z5813 u48 48),Z2327,Z2327⟩,⟨Z3210,Z6711,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),(R Z4544 u96 96),Z7700,(R u15 Z730 15)⟩,⟨Z1532,(R Z5237 u84 84),Z1532,Z1532⟩,⟨(R u113 Z2528 113),Z6126,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z6834,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R Z7157 u104 104),(R u65 Z69 65)⟩,⟨Z1044,(R Z4872 u48 48),Z1044,Z1044⟩,⟨Z1923,Z5418,Z1923,Z1923⟩,⟨(R Z2802 u86 86),(R Z6322 u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4084 u76 76),Z7278,(R u79 Z331 79)⟩,⟨Z1298,(R Z5013 u76 76),Z1298,Z1298⟩,⟨(R u42 Z2146 42),(R Z5711 u96 96),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6588,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z581,(R Z4290 u86 86),Z7481,Z581⟩,⟨Z1405,(R Z5147 u96 96),Z1405,Z1405⟩,⟨(R u42 Z2355 42),(R Z5865 u48 48),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3227,Z6748,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z751 79),Z4618,Z7770,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5273 u48 48) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6152,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R Z6865 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R Z7181 u104 104),Z146⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z4912 u76 76),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1977,(R Z5532 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6416,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z390 70),Z4130,Z7306,(R u70 Z390 70)⟩,⟨Z1320,(R Z5042 u76 76),Z1320,Z1320⟩,⟨Z2212,(R (R Z5743 u48 48) u96 96),Z2212,Z2212⟩,⟨(R u124 Z3113 124),Z6628,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4366,Z7632,(R u79 Z648 79)⟩,⟨Z1490,Z5178,Z1490,Z1490⟩,⟨Z2390,Z5967,Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z6771,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4718 u48 48),(R Z7828 u104 104),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1789 u33 33),(R (R Z5323 u48 48) u86 86),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2632 113),Z6186,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,Z7045,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3594,Z7101,(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4770 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u34 Z1829 34),(R Z5360 u86 86),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2733 113),Z6231,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,Z7232,(R u1 Z211 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4946 u76 76) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2046,(R Z5599 u96 96),Z2046,Z2046⟩,⟨(R u49 Z2932 49),Z6476,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u42 Z469 42),(R Z4208 u84 84),Z7387,(R u42 Z469 42)⟩,⟨Z1340,(R Z5075 u86 86),Z1340,Z1340⟩,⟨Z2273,(R Z5785 u48 48),Z2273,Z2273⟩,⟨Z3182,Z6676,Z3182,Z3182⟩⟩,⟨⟨Z709,(R Z4516 u96 96),(R Z7671 u104 104),Z709⟩,⟨Z1512,(R Z5222 u84 84),Z1512,Z1512⟩,⟨(R Z2504 u104 104),Z6103,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),Z6820,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7123,Z35⟩,⟨(R Z966 u84 84),(R Z4845 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u33 33),(R Z5389 u86 86),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2776,Z6280,Z2776,Z2776⟩⟩,⟨⟨(R u70 Z291 70),Z4040,Z7264,(R u70 Z291 70)⟩,⟨Z1286,(R (R Z4987 u48 48) u76 76),Z1286,Z1286⟩,⟨(R Z2131 u106 106),Z5669,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z2995 124),Z6520,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4250 u84 84),Z7439,(R u15 Z519 15)⟩,⟨Z1388,Z5114,Z1388,Z1388⟩,⟨Z2338,Z5827,Z2338,Z2338⟩,⟨Z3214,Z6733,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z737 15),Z4560,Z7708,(R u15 Z737 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5246 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2532 113),Z6135,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z6849 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,Z7162,(R u1 Z104 1)⟩,⟨Z1064,Z4889,Z1064,Z1064⟩,⟨Z1927,Z5464,Z1927,Z1927⟩,⟨Z2806,Z6331,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),(R Z4092 u76 76),Z7285,(R u79 Z341 79)⟩,⟨Z1302,(R Z5018 u76 76),Z1302,Z1302⟩,⟨(R u42 (R u34 Z2150 34) 42),(R Z5717 u96 96),(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,⟨(R u127 Z3062 127),(R Z6604 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,(R (R Z4300 u48 48) u86 86),Z7573,Z586⟩,⟨(R u124 Z1424 124),(R Z5153 u48 48),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u42 Z2365 42),Z5931,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3233 63),Z6753,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4636 u48 48),(R Z7780 u104 104),(R u79 Z755 79)⟩,⟨(R Z1630 u24 24),(R Z5282 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6162,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3488,Z6872,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,Z3813,Z7187,Z158⟩,⟨(R Z1153 u24 24),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2015,(R Z5541 u96 96),Z2015,Z2015⟩,⟨Z2873,Z6430,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z411 1),(R Z4148 u96 96),Z7337,(R u1 Z411 1)⟩,⟨Z1324,(R (R Z5047 u48 48) u76 76),Z1324,Z1324⟩,⟨Z2219,(R Z5751 u96 96),Z2219,Z2219⟩,⟨(R u124 Z3120 124),(R Z6640 u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4412,Z7637,(R u79 Z659 79)⟩,⟨Z1495,(R Z5187 u48 48),Z1495,Z1495⟩,⟨(R Z2397 u106 106),Z5986,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3255 127),Z6777,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4737 u76 76),Z7835,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1799,(R Z5330 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z6192,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,Z7049,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7109,(R u65 Z22 65)⟩,⟨Z922,(R Z4785 u86 86),Z922,Z922⟩,⟨(R u116 Z1852 116),(R (R Z5367 u86 86) u96 96),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2744 113),Z6246,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3882,Z7237,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1257,(R (R Z4962 u48 48) u76 76),Z1257,Z1257⟩,⟨Z2053,Z5611,Z2053,Z2053⟩,⟨(R u113 Z2947 113),Z6491,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4216 u84 84),Z7412,(R u42 Z478 42)⟩,⟨Z1356,(R Z5079 u86 86),Z1356,Z1356⟩,⟨(R (R Z2290 u76 76) u106 106),Z5795,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3195,Z6687,Z3195,Z3195⟩⟩,⟨⟨Z713,(R Z4524 u96 96),Z7677,Z713⟩,⟨Z1516,(R Z5226 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6110,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6824,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7139,(R u1 Z43 1)⟩,⟨Z973,(R (R Z4855 u48 48) u96 96),Z973,Z973⟩,⟨Z1905,(R (R Z5404 u48 48) u86 86),Z1905,Z1905⟩,⟨Z2781,Z6291,Z2781,Z2781⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4056 u76 76) u84 84),Z7268,(R (R u70 Z297 70) u86 86)⟩,⟨Z1290,(R (R Z4998 u48 48) u76 76),Z1290,Z1290⟩,⟨(R u42 Z2137 42),(R Z5683 u48 48),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u124 Z3006 124),Z6531,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4266 u86 86),Z7455,(R u79 Z555 79)⟩,⟨Z1393,Z5129,Z1393,Z1393⟩,⟨Z2342,(R Z5834 u48 48),Z2342,Z2342⟩,⟨Z3219,Z6739,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z743 79),(R Z4574 u48 48),(R Z7716 u104 104),(R u79 Z743 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5257 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2536 113),Z6140,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,Z6854,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7168,(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),Z4895,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u34 Z1936 34),(R Z5499 u48 48),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u127 Z2834 127),Z6342,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,(R Z4104 u76 76),Z7292,Z353⟩,⟨Z1306,(R Z5024 u76 76),Z1306,Z1306⟩,⟨(R u42 (R u34 Z2154 34) 42),(R Z5724 u96 96),(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,⟨(R u124 Z3101 124),Z6611,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z618,Z4322,Z7587,Z618⟩,⟨Z1470,Z5159,Z1470,Z1470⟩,⟨Z2376,Z5951,Z2376,Z2376⟩,⟨(R u63 Z3238 63),Z6759,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4680 u48 48),(R Z7799 u104 104),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5299 u48 48) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),Z6167,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,Z6877,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3827,Z7197,Z162⟩,⟨(R u88 Z1159 88),(R (R Z4927 u76 76) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),Z5553,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6436,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,Z7342,(R u1 Z426 1)⟩,⟨Z1328,(R Z5055 u76 76),Z1328,Z1328⟩,⟨Z2230,(R Z5757 u48 48),Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z6655,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z693 u6 6),Z4450,Z7642,(R Z693 u6 6)⟩,⟨Z1500,(R (R Z5195 u84 84) u86 86),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6006,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6784,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4747 u48 48) u76 76),Z7845,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,(R (R Z5336 u48 48) u86 86),Z1812,Z1812⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6210,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3539,Z7057,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z7113,(R u65 Z26 65)⟩,⟨Z938,(R (R Z4795 u48 48) u86 86),Z938,Z938⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5373 u86 86),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2757,Z6262,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z238 65),Z3978,Z7243,(R u65 Z238 65)⟩,⟨Z1264,(R Z4970 u76 76),Z1264,Z1264⟩,⟨(R u42 Z2084 42),(R Z5653 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2956 113),(R Z6508 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4224 u84 84),(R Z7427 u104 104),(R Z506 u76 76)⟩,⟨Z1369,(R (R Z5084 u48 48) u86 86),Z1369,Z1369⟩,⟨Z2318,Z5806,Z2318,Z2318⟩,⟨Z3199,Z6698,Z3199,Z3199⟩⟩,⟨⟨(R u70 Z717 70),(R Z4536 u96 96),Z7683,(R u70 Z717 70)⟩,⟨Z1520,(R (R Z5231 u48 48) u84 84),Z1520,Z1520⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6120,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3327,Z6830,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7152 u104 104),(R u65 Z63 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4864 u48 48),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1918,(R Z5409 u86 86),Z1918,Z1918⟩,⟨Z2793,Z6306,Z2793,Z2793⟩⟩,⟨⟨(R u15 Z308 15),(R Z4070 u76 76),(R Z7273 u104 104),(R u15 Z308 15)⟩,⟨Z1294,(R (R (R Z5008 u48 48) u76 76) u96 96),Z1294,Z1294⟩,⟨(R u42 Z2142 42),(R Z5702 u48 48),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3037 63),Z6580,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z567,(R Z4276 u86 86),(R Z7469 u104 104),Z567⟩,⟨Z1397,(R Z5138 u96 96),Z1397,Z1397⟩,⟨Z2347,(R Z5857 u48 48),Z2347,Z2347⟩,⟨Z3223,Z6743,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z747 79),Z4598,Z7725,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5265 u84 84) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6147,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z6861,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7175,(R u65 Z129 65)⟩,⟨Z1085,(R (R Z4904 u76 76) u84 84),Z1085,Z1085⟩,⟨(R u70 Z1959 70),Z5515,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z2846 127),Z6348,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4118 u76 76),Z7299,(R Z378 u24 24)⟩,⟨Z1314,(R Z5030 u76 76),Z1314,Z1314⟩,⟨Z2191,(R Z5729 u96 96),Z2191,Z2191⟩,⟨(R u124 Z3109 124),Z6622,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4334,Z7622,(R u15 Z634 15)⟩,⟨Z1480,Z5166,Z1480,Z1480⟩,⟨Z2383,Z5962,Z2383,Z2383⟩,⟨(R u63 Z3247 63),Z6764,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4698,(R Z7822 u104 104),(R u15 Z766 15)⟩,⟨Z1770,(R (R Z5307 u48 48) u84 84),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6174,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3508,Z7040,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z174,Z3847,Z7216,Z174⟩,⟨Z1174,(R (R Z4934 u76 76) u84 84),Z1174,Z1174⟩,⟨Z2031,(R Z5573 u48 48),Z2031,Z2031⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6448,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R Z7363 u104 104),(R u65 Z441 65)⟩,⟨Z1332,(R Z5063 u84 84),Z1332,Z1332⟩,⟨Z2238,(R Z5764 u48 48),Z2238,Z2238⟩,⟨(R u127 Z3154 127),Z6660,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4470 u96 96),Z7659,(R Z697 u6 6)⟩,⟨Z1504,(R (R Z5199 u84 84) u86 86),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6012,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6791,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z877,(R Z4757 u96 96),Z877,Z877⟩,⟨Z1817,(R (R Z5341 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6215,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3557,Z7067,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7081,(R u1 Z5 1)⟩,⟨Z889,(R Z4764 u48 48),Z889,Z889⟩,⟨Z1823,(R Z5354 u86 86),Z1823,Z1823⟩,⟨(R u113 Z2727 113),Z6226,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3868,Z7229,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2040,(R Z5594 u48 48),Z2040,Z2040⟩,⟨(R u49 Z2920 49),Z6472,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4200 u84 84),(R Z7378 u104 104),(R u65 Z452 65)⟩,⟨Z1337,(R Z5072 u84 84),Z1337,Z1337⟩,⟨(R u42 Z2246 42),(R Z5779 u48 48),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3166 127),Z6672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4498 u48 48),(R Z7667 u104 104),(R u70 Z706 70)⟩,⟨Z1509,(R (R Z5205 u84 84) u86 86),Z1509,Z1509⟩,⟨(R Z2501 u104 104),Z6027,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3293 127),Z6816,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7120,(R u65 Z31 65)⟩,⟨Z962,Z4816,Z962,Z962⟩,⟨(R Z1893 u33 33),(R Z5382 u86 86),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2769,Z6275,Z2769,Z2769⟩⟩,⟨⟨(R u70 Z284 70),Z4012,Z7259,(R u70 Z284 70)⟩,⟨Z1282,(R (R Z4980 u76 76) u96 96),Z1282,Z1282⟩,⟨Z2125,(R Z5662 u96 96),Z2125,Z2125⟩,⟨(R u42 Z2984 42),Z6516,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4240 u48 48) u84 84),Z7435,(R (R Z511 u76 76) u106 106)⟩,⟨Z1381,(R Z5104 u96 96),Z1381,Z1381⟩,⟨Z2328,Z5823,Z2328,Z2328⟩,⟨Z3211,Z6712,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),(R Z4550 u96 96),Z7703,(R u15 Z731 15)⟩,⟨Z1533,(R Z5238 u84 84),Z1533,Z1533⟩,⟨(R u113 Z2529 113),Z6127,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,Z6835,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z7158,Z88⟩,⟨Z1045,Z4877,Z1045,Z1045⟩,⟨Z1924,Z5419,Z1924,Z1924⟩,⟨(R Z2803 u86 86),Z6326,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4086 u76 76),Z7279,(R u79 Z334 79)⟩,⟨Z1299,(R Z5015 u76 76),Z1299,Z1299⟩,⟨(R u42 (R u34 Z2147 34) 42),(R (R Z5713 u48 48) u96 96),(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,⟨(R u127 Z3056 127),Z6595,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z583,(R Z4292 u86 86),Z7484,Z583⟩,⟨Z1406,Z5148,Z1406,Z1406⟩,⟨Z2356,(R Z5870 u48 48),Z2356,Z2356⟩,⟨Z3228,Z6749,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z752 79),Z4626,(R Z7776 u104 104),(R u79 Z752 79)⟩,⟨(R Z1627 u24 24),(R Z5274 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6154,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3460,(R Z6867 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z149,Z3765,Z7183,Z149⟩,⟨Z1129,(R Z4915 u76 76),Z1129,Z1129⟩,⟨Z1978,(R Z5533 u96 96),Z1978,Z1978⟩,⟨Z2855,Z6420,Z2855,Z2855⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4138,Z7331,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1321,(R (R Z5043 u48 48) u76 76),Z1321,Z1321⟩,⟨Z2214,(R Z5744 u96 96),Z2214,Z2214⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z6632 u104 104),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4370,Z7634,(R u79 Z656 79)⟩,⟨Z1491,(R Z5179 u48 48),Z1491,Z1491⟩,⟨Z2394,Z5970,Z2394,Z2394⟩,⟨(R u127 Z3252 127),(R Z6772 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z811,Z4726,(R Z7829 u104 104),Z811⟩,⟨Z1796,(R Z5327 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2633 113),Z6188,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R Z7046 u104 104),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7102,(R u65 Z19 65)⟩,⟨(R Z914 u84 84),(R Z4771 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u34 Z1831 34),(R Z5362 u86 86),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2738 113),Z6232,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,Z7233,(R u1 Z213 1)⟩,⟨Z1235,(R (R (R Z4948 u48 48) u76 76) u86 86),Z1235,Z1235⟩,⟨Z2049,(R (R Z5604 u48 48) u96 96),Z2049,Z2049⟩,⟨(R u113 Z2940 113),Z6479,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,(R (R Z4210 u84 84) u96 96),Z7390,Z471⟩,⟨Z1341,(R Z5076 u86 86),Z1341,Z1341⟩,⟨(R u124 Z2274 124),Z5790,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3186,Z6682,Z3186,Z3186⟩⟩,⟨⟨Z710,(R Z4518 u96 96),(R Z7672 u104 104),Z710⟩,⟨Z1513,(R Z5223 u84 84),Z1513,Z1513⟩,⟨(R Z2505 u104 104),Z6104,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3317,Z6821,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7126,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4848,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R (R Z5393 u48 48) u86 86),Z1899,Z1899⟩,⟨Z2777,Z6286,Z2777,Z2777⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4046,(R Z7265 u104 104),(R (R u70 Z294 70) u86 86)⟩,⟨Z1287,(R Z4988 u76 76),Z1287,Z1287⟩,⟨(R Z2133 u106 106),Z5671,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2998,Z6526,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z531 15),(R Z4254 u86 86),Z7440,(R u15 Z531 15)⟩,⟨Z1389,Z5115,Z1389,Z1389⟩,⟨Z2339,(R Z5828 u48 48),Z2339,Z2339⟩,⟨Z3216,Z6735,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z739 15),Z4568,Z7710,(R u15 Z739 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5247 u84 84) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2533 113),Z6136,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,Z6850,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,Z7163,(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R Z4890 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u34 Z1929 34),(R Z5469 u48 48),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u63 Z2814 63),Z6334,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4098 u76 76),Z7286,(R u79 Z343 79)⟩,⟨Z1303,(R Z5020 u76 76),Z1303,Z1303⟩,⟨(R u42 (R u34 Z2151 34) 42),(R Z5719 u96 96),(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,⟨(R u127 Z3063 127),Z6607,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z587,(R Z4302 u86 86),Z7574,Z587⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5154,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u42 Z2366 42),Z5935,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3234 63),Z6755,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4646,(R Z7781 u104 104),(R u79 Z757 79)⟩,⟨(R Z1631 u24 24),(R Z5284 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6163,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3489,Z6873,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3817,Z7190,Z159⟩,⟨(R Z1154 u24 24),(R (R Z4923 u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2016,(R Z5547 u48 48),Z2016,Z2016⟩,⟨(R (R Z2881 u24 24) u52 52),Z6431,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z4152,Z7338,(R u1 Z414 1)⟩,⟨Z1325,(R Z5048 u76 76),Z1325,Z1325⟩,⟨Z2223,Z5753,Z2223,Z2223⟩,⟨Z3124,(R Z6646 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4422,Z7638,(R u79 Z660 79)⟩,⟨Z1496,(R Z5189 u48 48),Z1496,Z1496⟩,⟨(R Z2399 u106 106),Z5995,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3256 127),Z6778,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4742 u76 76),Z7836,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1800,(R Z5331 u86 86),Z1800,Z1800⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6199,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3531,Z7052,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7110,(R u65 Z23 65)⟩,⟨Z924,(R Z4787 u86 86),Z924,Z924⟩,⟨Z1853,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1853,Z1853⟩,⟨(R u113 Z2745 113),Z6247,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3885,Z7239,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1259,(R Z4966 u76 76),Z1259,Z1259⟩,⟨(R Z2054 u48 48),Z5626,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u113 Z2952 113),Z6492,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z480,(R Z4218 u84 84),Z7422,Z480⟩,⟨Z1362,(R Z5080 u86 86),Z1362,Z1362⟩,⟨Z2295,Z5802,Z2295,Z2295⟩,⟨Z3196,Z6688,Z3196,Z3196⟩⟩,⟨⟨(R u70 Z714 70),(R Z4530 u96 96),Z7678,(R u70 Z714 70)⟩,⟨Z1517,(R Z5227 u84 84),Z1517,Z1517⟩,⟨(R u49 Z2514 49),Z6111,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,Z6825,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3663,Z7144,(R u34 (R u1 Z44 1) 34)⟩,⟨Z978,(R Z4858 u96 96),Z978,Z978⟩,⟨Z1911,(R Z5405 u86 86),Z1911,Z1911⟩,⟨Z2782,Z6292,Z2782,Z2782⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z4058 u76 76) u86 86),Z7270,(R (R u70 Z298 70) u86 86)⟩,⟨Z1291,(R (R Z5002 u76 76) u96 96),Z1291,Z1291⟩,⟨(R u42 (R u34 Z2138 34) 42),Z5693,(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨Z3009,Z6532,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4270 u86 86) u96 96),Z7459,(R u79 Z556 79)⟩,⟨Z1394,(R Z5134 u48 48),Z1394,Z1394⟩,⟨Z2343,(R Z5853 u48 48),Z2343,Z2343⟩,⟨Z3220,Z6740,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),(R Z4576 u48 48),(R Z7717 u104 104),(R u79 Z744 79)⟩,⟨Z1553,(R (R Z5258 u84 84) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2537 113),(R Z6142 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,Z6855,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,Z7169,(R u65 Z126 65)⟩,⟨Z1075,Z4897,Z1075,Z1075⟩,⟨Z1938,Z5509,Z1938,Z1938⟩,⟨(R u127 Z2837 127),Z6343,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z4106 u48 48) u76 76),Z7295,(R (R Z374 u6 6) u24 24)⟩,⟨Z1307,(R (R Z5025 u48 48) u76 76),Z1307,Z1307⟩,⟨(R u42 Z2155 42),(R Z5726 u96 96),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6612,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4326 u96 96),Z7611,(R u15 Z621 15)⟩,⟨Z1471,(R Z5161 u48 48),Z1471,Z1471⟩,⟨Z2377,Z5958,Z2377,Z2377⟩,⟨(R u63 Z3239 63),Z6760,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4684,(R Z7801 u104 104),(R u15 Z761 15)⟩,⟨(R u42 (R u34 Z1723 34) 42),(R Z5300 u84 84),(R u42 (R u34 Z1723 34) 42),(R u42 (R u34 Z1723 34) 42)⟩,⟨(R u113 Z2576 113),Z6168,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,Z6880,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z163,Z3829,Z7198,Z163⟩,⟨(R u88 Z1161 88),(R (R Z4928 u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),(R Z5555 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2885 u24 24) u52 52),Z6442,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4170,Z7345,(R u65 Z434 65)⟩,⟨Z1329,(R (R Z5057 u84 84) u86 86),Z1329,Z1329⟩,⟨Z2235,Z5758,Z2235,Z2235⟩,⟨(R u127 Z3151 127),Z6656,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,(R Z4454 u48 48),(R Z7653 u104 104),Z694⟩,⟨Z1501,(R (R Z5196 u84 84) u86 86),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6007,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z6785,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4750 u76 76),Z7848,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R Z5337 u86 86),Z1813,Z1813⟩,⟨(R u116 Z2685 116),Z6211,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3540,Z7062,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7114,(R u65 Z27 65)⟩,⟨Z940,(R Z4796 u86 86),Z940,Z940⟩,⟨Z1871,(R Z5377 u86 86),Z1871,Z1871⟩,⟨Z2762,(R Z6266 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),(R Z3984 u84 84),Z7244,(R u65 Z239 65)⟩,⟨Z1265,(R Z4973 u76 76),Z1265,Z1265⟩,⟨Z2102,(R Z5654 u96 96),Z2102,Z2102⟩,⟨(R u113 Z2958 113),Z6510,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4232 u84 84),Z7429,(R (R Z507 u76 76) u106 106)⟩,⟨Z1370,(R Z5085 u86 86),Z1370,Z1370⟩,⟨Z2319,(R Z5807 u48 48),Z2319,Z2319⟩,⟨Z3200,Z6699,Z3200,Z3200⟩⟩,⟨⟨Z720,(R (R Z4538 u48 48) u96 96),Z7684,Z720⟩,⟨Z1521,(R Z5232 u84 84),Z1521,Z1521⟩,⟨(R u113 Z2525 113),Z6122,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z6831,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7153 u104 104),(R u65 Z64 65)⟩,⟨Z1023,Z4867,Z1023,Z1023⟩,⟨Z1919,(R (R Z5412 u48 48) u86 86),Z1919,Z1919⟩,⟨Z2796,Z6307,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z309 15),(R Z4074 u76 76),(R Z7274 u104 104),(R u15 Z309 15)⟩,⟨Z1295,(R (R Z5009 u76 76) u96 96),Z1295,Z1295⟩,⟨(R u42 Z2143 42),(R Z5704 u48 48),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6583,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z576,(R Z4278 u86 86),(R Z7470 u104 104),Z576⟩,⟨Z1399,(R Z5139 u96 96),Z1399,Z1399⟩,⟨Z2348,(R Z5859 u48 48),Z2348,Z2348⟩,⟨Z3224,Z6744,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),Z4602,Z7726,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5267 u84 84) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨Z3452,Z6862,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,Z7176,(R u65 Z130 65)⟩,⟨Z1094,(R (R Z4905 u76 76) u86 86),Z1094,Z1094⟩,⟨(R u70 Z1960 70),(R Z5521 u96 96),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u127 Z2847 127),Z6404,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R Z4122 u84 84),(R Z7300 u104 104),(R (R Z379 u6 6) u24 24)⟩,⟨Z1315,(R Z5031 u76 76),Z1315,Z1315⟩,⟨Z2197,(R Z5738 u96 96),Z2197,Z2197⟩,⟨(R u124 Z3110 124),Z6623,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4350,Z7623,(R u79 Z645 79)⟩,⟨Z1481,Z5167,Z1481,Z1481⟩,⟨Z2384,Z5963,Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z6767,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4706,(R Z7823 u104 104),(R u79 Z786 79)⟩,⟨(R Z1786 u33 33),(R (R Z5309 u48 48) u84 84),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6175,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3510,Z7041,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3848,(R Z7220 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1181,(R (R Z4936 u76 76) u84 84),Z1181,Z1181⟩,⟨Z2033,(R Z5577 u48 48),Z2033,Z2033⟩,⟨(R u116 Z2896 116),Z6452,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4190 u84 84) u86 86),Z7368,(R u65 Z446 65)⟩,⟨Z1333,(R Z5064 u84 84),Z1333,Z1333⟩,⟨Z2240,Z5767,Z2240,Z2240⟩,⟨(R u127 Z3162 127),Z6667,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4472 u96 96),(R Z7660 u104 104),(R u70 Z702 70)⟩,⟨Z1505,(R (R Z5200 u84 84) u86 86),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6015,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z6792,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z885,Z4759,Z885,Z885⟩,⟨Z1818,(R (R Z5348 u48 48) u86 86),Z1818,Z1818⟩,⟨Z2700,Z6216,Z2700,Z2700⟩,⟨Z3559,Z7070,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7095,(R u1 Z8 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4767,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1825,(R Z5358 u86 86),Z1825,Z1825⟩,⟨(R u113 Z2731 113),Z6227,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3873,Z7230,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4942 u76 76) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2042,Z5597,Z2042,Z2042⟩,⟨(R u49 Z2921 49),Z6474,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,(R Z4204 u84 84),(R Z7381 u104 104),Z459⟩,⟨Z1338,(R Z5073 u86 86),Z1338,Z1338⟩,⟨Z2251,Z5780,Z2251,Z2251⟩,⟨Z3175,Z6674,Z3175,Z3175⟩⟩,⟨⟨Z707,Z4502,(R Z7668 u104 104),Z707⟩,⟨Z1510,(R (R Z5207 u84 84) u86 86),Z1510,Z1510⟩,⟨(R Z2502 u104 104),Z6028,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6817,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7121 u104 104),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z4822 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u33 33),(R (R Z5386 u48 48) u86 86),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2773,Z6276,Z2773,Z2773⟩⟩,⟨⟨(R u70 Z286 70),Z4014,Z7260,(R u70 Z286 70)⟩,⟨Z1283,(R Z4981 u76 76),Z1283,Z1283⟩,⟨Z2128,Z5663,Z2128,Z2128⟩,⟨(R Z2987 u60 60),Z6518,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z512,(R Z4242 u84 84),Z7436,Z512⟩,⟨Z1382,(R Z5111 u48 48),Z1382,Z1382⟩,⟨Z2329,(R Z5824 u48 48),Z2329,Z2329⟩,⟨Z3212,Z6731,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z732 15),(R Z4552 u96 96),(R Z7705 u104 104),(R u15 Z732 15)⟩,⟨Z1536,(R (R Z5243 u48 48) u84 84),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6128,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,Z6837,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7159,(R u1 Z91 1)⟩,⟨Z1046,Z4878,Z1046,Z1046⟩,⟨(R u34 Z1925 34),(R Z5450 u48 48),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2804 u86 86),Z6328,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4088 u76 76),Z7282,(R u79 Z335 79)⟩,⟨Z1300,(R Z5016 u76 76),Z1300,Z1300⟩,⟨(R u42 Z2148 42),(R Z5714 u96 96),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3057 127),Z6599,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z584,(R Z4294 u86 86),Z7567,Z584⟩,⟨Z1408,Z5149,Z1408,Z1408⟩,⟨Z2357,Z5883,Z2357,Z2357⟩,⟨Z3229,Z6751,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z753 79),Z4630,(R Z7777 u104 104),(R u79 Z753 79)⟩,⟨(R Z1628 u24 24),(R Z5277 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),Z6155,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,(R Z6868 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z152,Z3774,Z7184,Z152⟩,⟨Z1141,(R (R Z4917 u48 48) u76 76),Z1141,Z1141⟩,⟨Z2001,(R Z5536 u96 96),Z2001,Z2001⟩,⟨Z2859,(R Z6424 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4142,Z7332,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1322,(R Z5044 u76 76),Z1322,Z1322⟩,⟨Z2217,(R (R Z5747 u48 48) u96 96),Z2217,Z2217⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z6634 u104 104),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4384,Z7635,(R u79 Z657 79)⟩,⟨Z1492,Z5180,Z1492,Z1492⟩,⟨(R Z2395 u106 106),Z5982,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3253 127),Z6774,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4734 u76 76) u84 84),(R Z7832 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1797,(R Z5328 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2634 113),Z6190,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,Z7047,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,Z7106,(R u65 Z20 65)⟩,⟨(R Z915 u86 86),(R Z4775 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u34 Z1833 34),(R (R Z5363 u86 86) u96 96),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2739 113),Z6234,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3879,Z7234,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1236,(R (R Z4949 u76 76) u86 86),Z1236,Z1236⟩,⟨(R Z2051 u48 48),(R Z5605 u96 96),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u113 Z2943 113),Z6480,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4212 u84 84) u96 96),Z7391,(R u42 Z472 42)⟩,⟨Z1343,(R (R Z5077 u86 86) u96 96),Z1343,Z1343⟩,⟨(R u124 Z2276 124),Z5791,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3191,Z6683,Z3191,Z3191⟩⟩,⟨⟨(R u70 Z711 70),(R Z4520 u96 96),Z7673,(R u70 Z711 70)⟩,⟨Z1514,(R (R Z5224 u84 84) u96 96),Z1514,Z1514⟩,⟨(R u49 Z2509 49),Z6106,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z6822 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7127,(R u1 Z38 1)⟩,⟨Z969,(R Z4853 u96 96),Z969,Z969⟩,⟨Z1900,(R Z5394 u86 86),Z1900,Z1900⟩,⟨Z2778,Z6287,Z2778,Z2778⟩⟩,⟨⟨(R u70 Z295 70),(R Z4050 u76 76),Z7266,(R u70 Z295 70)⟩,⟨Z1288,(R Z4990 u76 76),Z1288,Z1288⟩,⟨(R Z2134 u106 106),Z5674,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3002 124),Z6527,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4258 u86 86),Z7442,(R u79 Z550 79)⟩,⟨Z1390,(R Z5127 u96 96),Z1390,Z1390⟩,⟨Z2340,Z5831,Z2340,Z2340⟩,⟨Z3217,Z6736,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z741 15),Z4570,(R Z7713 u104 104),(R u15 Z741 15)⟩,⟨(R Z1549 u96 96),(R Z5248 u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2534 113),Z6138,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,Z6851,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z7165,(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),Z4893,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u34 Z1930 34),(R Z5484 u48 48),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u63 Z2815 63),Z6335,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4100 u76 76),Z7288,(R u79 Z344 79)⟩,⟨Z1304,(R Z5021 u76 76),Z1304,Z1304⟩,⟨(R u42 Z2152 42),(R (R Z5721 u48 48) u96 96),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6608,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨Z588,(R Z4310 u86 86),Z7577,Z588⟩,⟨Z1447,Z5156,Z1447,Z1447⟩,⟨(R u42 Z2367 42),Z5938,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3235 63),Z6756,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4676,Z7789,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5288 u48 48) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6164,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3491,Z6874,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3823,Z7191,Z160⟩,⟨(R u88 Z1156 88),(R (R Z4924 u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2022,Z5550,Z2022,Z2022⟩,⟨(R (R Z2882 u24 24) u52 52),Z6432,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z4154,Z7339,(R u1 Z415 1)⟩,⟨Z1326,(R (R Z5051 u48 48) u76 76),Z1326,Z1326⟩,⟨Z2224,Z5755,Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R Z6652 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R Z4426 u96 96),Z7639,Z669⟩,⟨Z1497,(R (R Z5193 u84 84) u86 86),Z1497,Z1497⟩,⟨(R Z2400 u106 106),Z5999,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3257 127),Z6781,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4745 u76 76),Z7839,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,(R Z5332 u86 86),Z1808,Z1808⟩,⟨(R u116 Z2679 116),Z6200,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3536,Z7053,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7111 u104 104),(R u65 Z24 65)⟩,⟨Z926,(R (R Z4788 u86 86) u96 96),Z926,Z926⟩,⟨(R u116 Z1854 116),(R (R Z5370 u86 86) u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2750,Z6250,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3886,Z7240,(R u65 Z232 65)⟩,⟨Z1260,(R (R Z4968 u76 76) u96 96),Z1260,Z1260⟩,⟨(R Z2056 u48 48),(R Z5639 u48 48),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u113 Z2953 113),Z6500,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z491,(R Z4220 u84 84),Z7423,Z491⟩,⟨Z1364,(R Z5082 u86 86),Z1364,Z1364⟩,⟨Z2300,(R Z5803 u48 48),Z2300,Z2300⟩,⟨Z3197,Z6695,Z3197,Z3197⟩⟩,⟨⟨(R u70 Z715 70),(R Z4532 u96 96),Z7680,(R u70 Z715 70)⟩,⟨Z1518,(R Z5229 u84 84),Z1518,Z1518⟩,⟨(R u49 Z2515 49),Z6112,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z6827,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3665,Z7146,(R u34 (R u1 Z45 1) 34)⟩,⟨Z984,Z4859,Z984,Z984⟩,⟨Z1912,(R Z5407 u86 86),Z1912,Z1912⟩,⟨Z2787,Z6300,Z2787,Z2787⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4060 u76 76) u86 86),Z7271,(R (R u70 Z299 70) u86 86)⟩,⟨Z1292,(R (R Z5003 u76 76) u96 96),Z1292,Z1292⟩,⟨(R u42 Z2140 42),(R Z5694 u48 48),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3016 u106 106),(R Z6576 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4272 u86 86) u96 96),Z7460,(R u79 Z557 79)⟩,⟨Z1395,Z5135,Z1395,Z1395⟩,⟨Z2344,Z5854,Z2344,Z2344⟩,⟨Z3221,(R Z6741 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z745 79),Z4580,Z7718,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5259 u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6144 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3436,(R Z6856 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,Z7172,(R u65 Z127 65)⟩,⟨Z1081,(R Z4898 u48 48),Z1081,Z1081⟩,⟨(R u34 Z1941 34),(R Z5510 u96 96),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u127 Z2840 127),Z6346,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R (R Z4108 u48 48) u76 76),Z7296,(R (R Z376 u6 6) u24 24)⟩,⟨Z1308,(R Z5026 u76 76),Z1308,Z1308⟩,⟨(R u42 (R u34 Z2156 34) 42),(R Z5727 u96 96),(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6615,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4328 u96 96),(R Z7613 u104 104),(R u15 Z622 15)⟩,⟨Z1478,Z5162,Z1478,Z1478⟩,⟨Z2378,Z5959,Z2378,Z2378⟩,⟨(R u63 Z3241 63),Z6762,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4692,(R Z7818 u104 104),(R u15 Z763 15)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5303 u48 48) u84 84),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2594,Z6170,Z2594,Z2594⟩,⟨Z3498,Z6883,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3830,Z7200,Z164⟩,⟨(R u88 Z1162 88),(R (R Z4931 u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),(R Z5562 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u116 Z2886 116),Z6444,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4174 u48 48),(R Z7346 u104 104),(R u65 Z437 65)⟩,⟨Z1330,(R Z5059 u84 84),Z1330,Z1330⟩,⟨Z2236,Z5762,Z2236,Z2236⟩,⟨(R u127 Z3152 127),Z6658,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4456 u48 48),Z7655,(R Z695 u6 6)⟩,⟨Z1502,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6008,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6786 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z864,(R Z4752 u86 86),Z864,Z864⟩,⟨Z1814,(R Z5339 u86 86),Z1814,Z1814⟩,⟨(R u124 (R u116 Z2687 116) 124),Z6212,(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,⟨Z3542,Z7063,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7116,(R u65 Z28 65)⟩,⟨Z941,(R Z4798 u86 86),Z941,Z941⟩,⟨Z1873,(R (R Z5378 u48 48) u86 86),Z1873,Z1873⟩,⟨Z2766,Z6270,Z2766,Z2766⟩⟩,⟨⟨(R u70 Z275 70),Z4002,Z7246,(R u70 Z275 70)⟩,⟨Z1268,(R (R Z4975 u48 48) u76 76),Z1268,Z1268⟩,⟨(R Z2109 u33 33),(R Z5657 u96 96),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2961,Z6511,Z2961,Z2961⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4234 u84 84),Z7430,(R (R Z508 u76 76) u106 106)⟩,⟨Z1371,(R Z5087 u86 86),Z1371,Z1371⟩,⟨Z2321,Z5808,Z2321,Z2321⟩,⟨Z3201,Z6700,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4540 u48 48) u96 96),Z7687,(R u15 Z726 15)⟩,⟨Z1522,(R Z5234 u84 84),Z1522,Z1522⟩,⟨(R u113 Z2526 113),Z6123,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z6832 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3684,(R Z7154 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1025,Z4870,Z1025,Z1025⟩,⟨Z1920,(R (R Z5414 u48 48) u86 86),Z1920,Z1920⟩,⟨Z2800,Z6314,Z2800,Z2800⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4078 u76 76) u96 96),(R Z7276 u104 104),(R u15 Z320 15)⟩,⟨Z1296,(R (R Z5011 u76 76) u96 96),Z1296,Z1296⟩,⟨(R u42 (R u34 Z2144 34) 42),(R Z5708 u96 96),(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6584,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z579,(R Z4282 u86 86),(R Z7472 u104 104),Z579⟩,⟨Z1400,(R (R Z5144 u48 48) u96 96),Z1400,Z1400⟩,⟨(R u42 Z2353 42),Z5861,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3225,Z6746,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z749 79),(R Z4606 u48 48),Z7728,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5268 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6150,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R Z6863 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3746,Z7177,Z139⟩,⟨(R Z1098 u24 24),(R (R Z4910 u76 76) u96 96),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u70 Z1970 70),(R Z5528 u48 48),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u127 Z2849 127),Z6406,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4125 u86 86),Z7302,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1317,(R (R Z5032 u48 48) u76 76),Z1317,Z1317⟩,⟨Z2209,(R (R Z5739 u48 48) u96 96),Z2209,Z2209⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6626,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4354 u48 48),Z7626,(R u79 Z646 79)⟩,⟨Z1482,(R Z5168 u48 48),Z1482,Z1482⟩,⟨Z2388,Z5964,Z2388,Z2388⟩,⟨(R u127 Z3249 127),Z6768,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4710 u48 48),(R Z7825 u104 104),(R u79 Z788 79)⟩,⟨(R Z1787 u33 33),(R Z5311 u84 84),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6182,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3514,Z7042,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3854,Z7222,(R Z189 u76 76)⟩,⟨(R u88 Z1218 88),(R (R Z4938 u76 76) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2034,(R Z5581 u48 48),Z2034,Z2034⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6462,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4192 u84 84) u86 86),(R Z7370 u104 104),(R u65 Z447 65)⟩,⟨Z1334,(R Z5068 u84 84),Z1334,Z1334⟩,⟨Z2241,Z5774,Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6668,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,Z4478,Z7662,Z703⟩,⟨Z1506,(R (R Z5202 u84 84) u86 86),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6016,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z6807,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z886,Z4760,Z886,Z886⟩,⟨(R u34 Z1819 34),(R Z5349 u86 86),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2706 49),Z6218,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,Z7071,Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33729 ok33729)
