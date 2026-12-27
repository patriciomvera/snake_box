import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s34420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 8707854085975643488294) (lf 57349)) (node (lf 303139) (lf 83570400428056) (lf 303139) (lf 303139)) (node (lf 1089990970954113218) (lf 107758515421192) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 972885277557686280) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 136352529055760) (lf 8560181064089500958776) (lf 10403029131)) (node (lf 133603213598867) (lf 10469900316) (lf 133603213598867) (lf 133603213598867)) (node (lf 1567320846489067548) (lf 107764957872164) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329235005) (lf 9002812825677532119052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321931657363) (lf 13826023502) (lf 8707773038774536716358) (lf 86321931657363)) (node (lf 855786745484361882) (lf 1116992771199991862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 1044942878508122180) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 828743699323617300) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 981886979388424208) (lf 14698111115) (lf 14698111115)) (node (lf 128106595147973) (lf 1117010368754810966) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484331) (lf 882786895388639240) (lf 16980484331) (lf 16980484331)) (node (lf 3178813) (lf 945857082320945188) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1335435) (lf 3482023) (lf 8117459198623085019178) (lf 1335435)) (node (lf 10847144907794593103878) (lf 119856968712216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061571222) (lf 134153237331976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 972892974139195400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1206980094371930116) (lf 13087506460) (lf 945863679390810172) (lf 1206980094371930116)) (node (lf 30239992635415) (lf 1638446) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 134153237332004) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256988) (lf 1098955282677465100) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10268893331) (lf 16913031292) (lf 9003056064037875679324) (lf 10268893331)) (node (lf 516151) (lf 12483166266) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 972888576562495562) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 1062930883168141332) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280076) (lf 1117005965339246608) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15772278987) (lf 9150548944137946316878) (lf 15772278987) (lf 15772278987)) (node (lf 62129856946281) (lf 120952453365768) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 990899676335603748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 1044932977064640562) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 10469359644) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 136904298930377) (lf 909832137485139980) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812360888) (lf 7231790286609372577804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 113259295359110) (lf 1008906383028650038) (lf 990907372917112892) (lf 113259295359110)) (node (lf 1515577) (lf 900822192269770806) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 1044928579018416170) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 9002983962463372509196) (lf 2056383) (lf 2056383))) (node (node (lf 48929945329673) (lf 136352529055856) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 113257214492736) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 1062968272133914712) (lf 15638257865) (lf 15638257865)) (node (lf 3227941) (lf 9003074038853966594068) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 702645109048705048) (lf 221199) (lf 221199)) (node (lf 15906414733) (lf 138553498501216) (lf 15906414733) (lf 15906414733)) (node (lf 16577896691) (lf 1062942977795899400) (lf 16577896691) (lf 16577896691)) (node (lf 3342673) (lf 1062968266563715108) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 89620398407696) (lf 9003074055346641010738) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 10469507100) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733439131) (lf 860280997248581652) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 1044912086343516172) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 13422321728) (lf 7969903274725300846660) (lf 10403094675)) (node (lf 2039993) (lf 109963377508406) (lf 2039993) (lf 2039993)) (node (lf 1990891) (lf 107764957872188) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 1098959680723779604) (lf 8657838145) (lf 8657838145))) (node (node (lf 972878685320454292) (lf 1008892084880637968) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12027736546106338197510) (lf 138546787516480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 747674506507681800) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 990885382684229668) (lf 3162419) (lf 3162419))) (node (node (lf 1318945) (lf 6863008534118911098904) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 1135030259722092640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675407238955417700) (lf 945857082320945160) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3473755) (lf 882796790993616934) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 90119) (lf 3211625) (lf 7231952432688632627242) (lf 90119)) (node (lf 1368227) (lf 13423018008) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 111057050353672) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1098986069003108360) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 89620398735384) (lf 8560199078488010473528) (lf 13624270987)) (node (lf 16443138197) (lf 981870488190664732) (lf 16443138197) (lf 16443138197)) (node (lf 16980353243) (lf 111063492804644) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 7969822179145682452492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537345173) (lf 1135020366734786638) (lf 9003002008747719229510) (lf 10537345173)) (node (lf 9224227823600260169882) (lf 12482773050) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 1062957271447494724) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 7748461254658811691028) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 524304) (lf 15944730714125) (lf 15944730714125)) (node (lf 118760746303684) (lf 123158725001312) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980484325) (lf 1044916484389896200) (lf 16980484325) (lf 16980484325)) (node (lf 3375425) (lf 1062950674377408548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3228021) (lf 8707773023381373927466) (lf 872488965)) (node (lf 15503515783) (lf 138548666662936) (lf 15503515783) (lf 15503515783)) (node (lf 66526963769431) (lf 76972189581324) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554793) (lf 990910671452045320) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537246853) (lf 89620667564060) (lf 1062957271447273532) (lf 10537246853)) (node (lf 93696104730989123407855654) (lf 1117005965339246638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 882810541465698342) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 7969876222341210996748) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 117658683834454) (lf 12282159251) (lf 12282159251)) (node (lf 70922862567481) (lf 1008908578629353530) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577781927) (lf 1062960575552520266) (lf 16577781927) (lf 16577781927)) (node (lf 3277083) (lf 8560172037099036901396) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682645) (lf 917520) (lf 121506840682645) (lf 121506840682645)) (node (lf 15772246155) (lf 1117005965339525198) (lf 15772246155) (lf 15772246155)) (node (lf 7584194665) (lf 828753594659684360) (lf 7584194665) (lf 7584194665)) (node (lf 3293511) (lf 990900775847247908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 8560172053591711318066) (lf 1543577607)) (node (lf 15771984011) (lf 100066027552796) (lf 15771984011) (lf 15771984011)) (node (lf 1117015867454570696) (lf 972882532268441612) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9445854496202495295672) (lf 9002677717688710758412) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1140957193) (lf 102265520652346) (lf 1062968266563715132) (lf 1140957193)) (node (lf 66524816023577) (lf 927841584031465526) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 882810542271004722) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 9003056020057410568204) (lf 1958079) (lf 1958079))) (node (node (lf 84626873552489231146975240) (lf 819738698689216528) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 178127595151426) (lf 14630469696) (lf 178127595151426) (lf 178127595151426)) (node (lf 16712016073) (lf 1044956066809110620) (lf 16712016073) (lf 16712016073)) (node (lf 3162407) (lf 891803990382395428) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614215221262) (lf 8043483061248158040088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129755929673868) (lf 8265123247394833252438) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577880275) (lf 882803388063301640) (lf 16577880275) (lf 16577880275)) (node (lf 3277139) (lf 1062977062656868388) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188963496839159814) (lf 102265520603152) (lf 972878680487854136) (lf 1188963496839159814)) (node (lf 11289668611578869858322) (lf 927851484870721564) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675210) (lf 909832138022010900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 7305658327697637818380) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 117658683621440) (lf 8560235113882099269700) (lf 14161207443)) (node (lf 33539064487979) (lf 8265069186607118663734) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 127556167467068) (lf 1876069) (lf 1876069)) (node (lf 141304157634784) (lf 8117315071340380995604) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 6107144219) (lf 376848) (lf 6107144219) (lf 6107144219)) (node (lf 113812943986823) (lf 1008919579651211342) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 882782497342062600) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 97860561813540) (lf 3326259) (lf 3326259))) (node (node (lf 6509830173) (lf 8043600154838469885976) (lf 6509830173) (lf 6509830173)) (node (lf 7584096273) (lf 105012755791880) (lf 7584096273) (lf 7584096273)) (node (lf 16980582645) (lf 1062950674377408520) (lf 16980582645) (lf 16980582645)) (node (lf 3277149) (lf 990883183661121574) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 882798990016872490) (lf 1106053)) (node (lf 160535408844834) (lf 109961364242456) (lf 160535408844834) (lf 160535408844834)) (node (lf 103367511432038939215052822) (lf 118760074313736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150697582724241866934) (lf 1044943972181000200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 1008895936929988632) (lf 8707836081472738623544) (lf 7453250302387237781643)) (node (lf 134152768077972) (lf 1134992876326748188) (lf 134152768077972) (lf 134152768077972)) (node (lf 139103322218653) (lf 118760074313764) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 9002839847275296391180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 15033172003) (lf 8707836091368343273546) (lf 1237015)) (node (lf 68723839311901) (lf 1116994970222854202) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 909835982755938374) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 8707691946493453205524) (lf 3293453) (lf 3293453))) (node (node (lf 33537319477261) (lf 138546787123216) (lf 33537319477261) (lf 33537319477261)) (node (lf 127557845983428) (lf 138551887888496) (lf 127557845983428) (lf 127557845983428)) (node (lf 7584211023) (lf 93461307228168) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 111055640952868) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 9003074050948594499626) (lf 1409392645)) (node (lf 1908903) (lf 981868289167409176) (lf 1908903) (lf 1908903)) (node (lf 1549304248956297302) (lf 860285394758287372) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283625) (lf 1062970465587003400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1171471) (lf 1597486) (lf 972886377069330492) (lf 1171471)) (node (lf 100617327796375) (lf 15033172014) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890961569) (lf 1098969576328912934) (lf 123709890961569) (lf 123709890961569)) (node (lf 115457138689183988937637950) (lf 8560181039900245147660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 1117012565295038554) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 113263120072768) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 972892981051457618) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 8707773011286746021908) (lf 3522845) (lf 3522845))) (node (node (lf 8117288054694580748428) (lf 1008926169741606928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14832722117) (lf 136353804124246) (lf 14832722117) (lf 14832722117)) (node (lf 1990771) (lf 1044926379994693640) (lf 1990771) (lf 1990771)) (node (lf 3244363) (lf 990902974870536228) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 9002902918560800620594) (lf 4765048839)) (node (lf 15906201741) (lf 900822190524940316) (lf 15906201741) (lf 15906201741)) (node (lf 1117015867454455960) (lf 1044912086343737356) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389615707) (lf 828739301008506892) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 13087752250) (lf 1062977062656868412) (lf 1812111379)) (node (lf 1405189058732695576) (lf 1008906378532094006) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1892581) (lf 1044940128856637490) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 801722100888141844) (lf 8658067569) (lf 8658067569))) (node (node (lf 119307817394325) (lf 981868287690473488) (lf 119307817394325) (lf 119307817394325)) (node (lf 1459221259480481796) (lf 16912449600) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 1062977068226936936) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 1062940778772611108) (lf 3162411) (lf 3162411))) (node (node (lf 1564833) (lf 819738698689396760) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 1117010363386036310) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 990889780730806280) (lf 16309182643) (lf 16309182643)) (node (lf 3490135) (lf 7231889380094826070054) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1812045835) (lf 1335312) (lf 1098979471933276216) (lf 1812045835)) (node (lf 92487031319406406267060242) (lf 1117002669220626460) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956382669815962) (lf 1044940126843371540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 8707610877302113878028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7748434236364146507923) (lf 136350381572160) (lf 8707836088069808390212) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 12214730806) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 909834889686761540) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 765693304540315668) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957988797898440714) (lf 109963377033232) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127008023109831) (lf 14362935382) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 990868890009567240) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 990889780730806308) (lf 3506487) (lf 3506487))) (node (node (lf 4362346513) (lf 900822190256504856) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 12818087944) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 118753161871368) (lf 2023543) (lf 2023543)) (node (lf 3375457) (lf 7305793449980110340134) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1044928579018129450) (lf 1138823)) (node (lf 1368103) (lf 8043708241229526974488) (lf 1368103) (lf 1368103)) (node (lf 119311441649815) (lf 127556167467016) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 990902974870536200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887580933094851559428) (lf 837759151358033948) (lf 8707908139066776682552) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 12482723886) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 127556167467044) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 972854491232043020) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3691175943) (lf 917571) (lf 8560280160873489334360) (lf 3691175943)) (node (lf 1423205656265465884) (lf 8265069188806141919290) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 6912794663) (lf 1062958370959122502) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 909808493555843092) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569869) (lf 13422690320) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328513094792527882) (lf 123159127523406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 107756703219720) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 127550328635428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 882803388063383602) (lf 4630683653)) (node (lf 32438747488267) (lf 1116976278525575192) (lf 32438747488267) (lf 32438747488267)) (node (lf 123709622509721) (lf 882810539720867852) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303956185305) (lf 1099008059235991560) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3154239495) (lf 927841589735833654) (lf 972888576092618812) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 981902372551442478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9445746397716005191840) (lf 882798991828877354) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105535) (lf 8707809035685718540300) (lf 2105535) (lf 2105535))) (node (node (lf 31337759301653) (lf 1117015863829921888) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 13422690368) (lf 581699) (lf 581699)) (node (lf 1621361844068098150) (lf 1062964973599031378) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490079) (lf 8560280123490093989908) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489035404) (lf 1135043453861691408) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14832722061) (lf 136354072559706) (lf 14832722061) (lf 14832722061)) (node (lf 7852679219) (lf 882798990016725000) (lf 7852679219) (lf 7852679219)) (node (lf 3211601) (lf 990907372917112868) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 89620667195420) (lf 9002983983354093436978) (lf 13355901063)) (node (lf 61026049810471) (lf 9150422815860589019164) (lf 61026049810471) (lf 61026049810471)) (node (lf 104575551798932480008470554) (lf 1062926485121916940) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 909804095509135372) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422773267) (lf 102265521045562) (lf 8117459212916736180292) (lf 3422773267)) (node (lf 12416639129) (lf 13423263798) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 1004421476508172344) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 972858889278357524) (lf 8658034785) (lf 8658034785))) (node (node (lf 972865490711134356) (lf 837755296490422288) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026930679425286276) (lf 123152819290176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255266859) (lf 1099008064269221996) (lf 8255266859) (lf 8255266859)) (node (lf 3440943) (lf 93462515236900) (lf 3440943) (lf 3440943))) (node (node (lf 1237135) (lf 1008889885857529880) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 1117012562409291866) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867109) (lf 101159096745992) (lf 68727597867109) (lf 68727597867109)) (node (lf 3227993) (lf 828753594928267302) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2885902347) (lf 119857706909712) (lf 8560172056890246201400) (lf 2885902347)) (node (lf 12550824083) (lf 927827292662120476) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 105014769303588) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558077) (lf 801717703512834060) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1243008891927830546) (lf 123158725419104) (lf 8707908145663846449220) (lf 1243008891927830546)) (node (lf 94905178124558541550600218) (lf 963870383332311094) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 972885284470063172) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 6789203541226405904404) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 1116992771199516688) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 16644636792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639371844329750628) (lf 81366276538376) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309881) (lf 101159096746020) (lf 3309881) (lf 3309881))) (node (node (lf 15100813469) (lf 109961363849240) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668770955282) (lf 105015708942344) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896951) (lf 134148203708424) (lf 7986896951) (lf 7986896951)) (node (lf 3514795) (lf 9002893904764476096550) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 8707908129171172032550) (lf 90117)) (node (lf 319523) (lf 1116976278525181976) (lf 319523) (lf 319523)) (node (lf 981902380672499858) (lf 108864469516296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 990899676335603720) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 138549404860432) (lf 8707755016679445807160) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 136349911810076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305051) (lf 107758515421220) (lf 15101305051) (lf 15101305051)) (node (lf 68726792364093) (lf 828739301277106188) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876947) (lf 963883583041880142) (lf 8707809067571555745862) (lf 10268876947)) (node (lf 1126004372998078634) (lf 1135007169977909302) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241477) (lf 1044942872669577284) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 7231952420594004721684) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 1008908577555300368) (lf 14698373275) (lf 14698373275)) (node (lf 128107668906183) (lf 1008926176720978010) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980484331) (lf 891794094777597960) (lf 16980484331) (lf 16980484331)) (node (lf 3277117) (lf 972878680487821348) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1335443) (lf 3506545) (lf 8707755008982864412714) (lf 1335443)) (node (lf 10847144912192639614982) (lf 123155503644696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9076798002144061472918) (lf 134148203995144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 990907372917112840) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537246859) (lf 963859940924637212) (lf 972885277557686332) (lf 10537246859)) (node (lf 65424633258023) (lf 123158724870190) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 134148203995172) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 7305793435686459179020) (lf 1056887) (lf 1056887))) (node (node (lf 10268893319) (lf 981902377450422358) (lf 9003074085033454960744) (lf 10268893319)) (node (lf 516143) (lf 138550948364346) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 990902981514461258) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 7453367392674450538516) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 14362001424) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893197963) (lf 8265123242996786741326) (lf 13893197963) (lf 13893197963)) (node (lf 7584211053) (lf 127550328438792) (lf 7584211053) (lf 7584211053)) (node (lf 3211591) (lf 1044942872669356068) (lf 3211591) (lf 3211591)))) (node (node (node (lf 107762072780933) (lf 3391869) (lf 1062947375842558002) (lf 107762072780933)) (node (lf 10994736881380117200906) (lf 6863008536317934354460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709622395033) (lf 909804096918732812) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445854497302812229816) (lf 7969660049559096819724) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9346855575561) (lf 100066497790006) (lf 1062964968028782652) (lf 9346855575561)) (node (lf 35737953558553) (lf 102266795671606) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 1062942977796333610) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 8560280119092047478796) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846101) (lf 138549404860528) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 1117005965339246656) (lf 1663171) (lf 1663171)) (node (lf 136904835899593) (lf 1062968266563772504) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 828753594659684388) (lf 3260709) (lf 3260709))) (node (node (lf 778267) (lf 900805697581842456) (lf 778267) (lf 778267)) (node (lf 15906611341) (lf 16643981424) (lf 15906611341) (lf 15906611341)) (node (lf 16846332147) (lf 1098971775351734280) (lf 16846332147) (lf 16846332147)) (node (lf 3162451) (lf 1098997064119549988) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9739988966106397196292) (lf 89620666875920) (lf 882806686598266936) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 1008892084880932892) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733373595) (lf 105013293056020) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 1062926485121433612) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 113260637044800) (lf 8560199085085080240196) (lf 12013707411)) (node (lf 16711622809) (lf 1117002670965456950) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 107758515421244) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 6789149498030877360148) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269787) (lf 85769423388688) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 1135043453861691456) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 801717702841434120) (lf 15906726059) (lf 15906726059)) (node (lf 3195187) (lf 1044928579017981988) (lf 3195187) (lf 3195187))) (node (node (lf 2214830105) (lf 819738699360550936) (lf 2214830105) (lf 2214830105)) (node (lf 7584096335) (lf 1135043453861691504) (lf 7584096335) (lf 7584096335)) (node (lf 1675407239156768868) (lf 972878680487821320) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3490139) (lf 891803990382575654) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155655) (lf 3228009) (lf 7969822195638356869162) (lf 155655)) (node (lf 1400995) (lf 963880281621315608) (lf 1400995) (lf 1400995)) (node (lf 48934106587207) (lf 115461539381256) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 909835981346619400) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 109962102767640) (lf 8707773031077955321912) (lf 11476885643)) (node (lf 16443187349) (lf 9150566931048665137180) (lf 16443187349) (lf 16443187349)) (node (lf 14832853149) (lf 111057050353700) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 8117396131735627300876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268876933) (lf 14362894422) (lf 8707908146763358076998) (lf 10268876933)) (node (lf 35738222026781) (lf 981886979388473402) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008067021611204) (lf 1098986074036666436) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195149) (lf 7969822183543728963604) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025429) (lf 119852807749648) (lf 33537051025429) (lf 33537051025429)) (node (lf 127556839325892) (lf 1117015866312949856) (lf 127556839325892) (lf 127556839325892)) (node (lf 1941733) (lf 1062930883167813640) (lf 1941733) (lf 1941733)) (node (lf 3408193) (lf 1098979471933243428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 8707836073776157229098) (lf 1409359877)) (node (lf 127005875298439) (lf 8043744270026546003992) (lf 127005875298439) (lf 127005875298439)) (node (lf 53332287348761) (lf 860278797688422412) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554777) (lf 1044953867785797640) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537246853) (lf 1116999920441557020) (lf 1098986069003108412) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 1135020364117164078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321753) (lf 909832139229970470) (lf 6510321753) (lf 6510321753)) (node (lf 974959) (lf 8117450174931155845132) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 1135024764781297750) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 9298167921729048674362) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 1062960569982378058) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 8707745989688981749780) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682637) (lf 16643981328) (lf 121506840682637) (lf 121506840682637)) (node (lf 129207314800843) (lf 119861129461846) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969261) (lf 882796790993436680) (lf 8657969261) (lf 8657969261)) (node (lf 3342663) (lf 1062958370958917668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 8707746006181656166450) (lf 2617319431)) (node (lf 1053944578863022218) (lf 9150404801462079504412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1008925627905540248) (lf 972854491702034444) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056315) (lf 747674506507878412) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 109963646361658) (lf 1098997064119550012) (lf 10035172900632860393480)) (node (lf 1405158271937331224) (lf 12214337590) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942187) (lf 909832140035276850) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 9003074034455920082956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054252200188107210772) (lf 83567178874896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 178125514752004) (lf 15033172032) (lf 178125514752004) (lf 178125514752004)) (node (lf 1117020816129425608) (lf 1062970471157170268) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211559) (lf 972868784883023908) (lf 3211559) (lf 3211559))) (node (node (lf 1319067) (lf 702645112269930520) (lf 1319067) (lf 1319067)) (node (lf 129757137682572) (lf 981902374027870294) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577880243) (lf 909824986230177800) (lf 16577880243) (lf 16577880243)) (node (lf 3342675) (lf 1099005860212703268) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1188963496839159812) (lf 10939269136) (lf 990893079265771576) (lf 1188963496839159812)) (node (lf 11289920815357227327522) (lf 13423050780) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8191345281055680184474) (lf 945860935041040404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 7969741114352389636108) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 119857706909760) (lf 8707809066472044118084) (lf 12013756563)) (node (lf 33539064487963) (lf 9150512902146787754038) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315726437) (lf 129755190755388) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 8707610881700160389140) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 136347495284752) (lf 3959644179) (lf 3959644179)) (node (lf 127008023060679) (lf 113263120351310) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 891789696731021320) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 882803388063301668) (lf 3359031) (lf 3359031))) (node (node (lf 2214797329) (lf 8264961083723387158552) (lf 2214797329) (lf 2214797329)) (node (lf 184725470445646) (lf 76972189384712) (lf 184725470445646) (lf 184725470445646)) (node (lf 16712114405) (lf 1098979471933243400) (lf 16712114405) (lf 16712114405)) (node (lf 3293533) (lf 1044926379994873894) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 909820588183748650) (lf 1138821)) (node (lf 1315106069256880132) (lf 1117002668952191000) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311441748167) (lf 118753631862792) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 1062958370958917640) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 89620399128600) (lf 9002983986652628320312) (lf 1155085)) (node (lf 16376021140) (lf 9298275991627431346204) (lf 16376021140) (lf 16376021140)) (node (lf 16980353181) (lf 118753631862820) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653533) (lf 882782497342455820) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691192343) (lf 15033720928) (lf 8560280153176907939914) (lf 3691192343)) (node (lf 1423172670715281436) (lf 1008916280176803898) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7047274567) (lf 990900776048754758) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 9002839851673342902292) (lf 3326221) (lf 3326221))) (node (node (lf 33537050976269) (lf 113263120072720) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 1135043458961997944) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 97859890610184) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 115454224334884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 828760191998033970) (lf 2483134469)) (node (lf 1908921) (lf 9298140881439586730008) (lf 1908921) (lf 1908921)) (node (lf 1549291054346977304) (lf 860288693293219852) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 141303956283609) (lf 1098999263142838280) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3154255887) (lf 837769597188259894) (lf 990900775847247932) (lf 3154255887)) (node (lf 135801968418983) (lf 917550) (lf 135801968418983) (lf 135801968418983)) (node (lf 141302345441441) (lf 860285396771553322) (lf 141302345441441) (lf 141302345441441)) (node (lf 2105595) (lf 8707754992490189996044) (lf 2105595) (lf 2105595))) (node (node (lf 7896026202252887867526) (lf 1117012567442522202) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705568800) (lf 1638464) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 990907379560972370) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 8117540251321749930004) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489084564) (lf 1117012562409111568) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15906463941) (lf 138552827412566) (lf 15906463941) (lf 15906463941)) (node (lf 7986913395) (lf 1062940778772611080) (lf 7986913395) (lf 7986913395)) (node (lf 3260747) (lf 1044946171204288548) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8560199075189475590194) (lf 11208351879)) (node (lf 1941645) (lf 102265050841116) (lf 1941645) (lf 1941645)) (node (lf 1794139) (lf 1044940126306500620) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 76969840771084) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 963872585778118714) (lf 1099005860212703292) (lf 3422724115)) (node (lf 1515703) (lf 100063074844726) (lf 1515703) (lf 1515703)) (node (lf 1925349) (lf 1062954527366152242) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 828743699055018004) (lf 8658067553) (lf 8658067553))) (node (node (lf 119309428007061) (lf 1008889885857349648) (lf 119309428007061) (lf 119309428007061)) (node (lf 15369576645) (lf 981902372551442496) (lf 15369576645) (lf 15369576645)) (node (lf 7315742795) (lf 1062977062656868447) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 1098969576328445988) (lf 3244331) (lf 3244331))) (node (node (lf 1269911) (lf 109961363701784) (lf 1269911) (lf 1269911)) (node (lf 5302214727) (lf 9298276023513268551766) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056519836713138) (lf 1044932977064558600) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539287) (lf 801731997163995174) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2885787659) (lf 548880) (lf 7305793459875714990136) (lf 2885787659)) (node (lf 12550856883) (lf 1135017067730141212) (lf 12550856883) (lf 12550856883)) (node (lf 1810525) (lf 1062954525352886292) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 765688906493804556) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1220629) (lf 138549404860480) (lf 9002983993249698086980) (lf 1220629)) (node (lf 67623924949035) (lf 136351656640566) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 909834883244310596) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 7231889370199221420052) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 12214255632) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 14631370842) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 1044912086343319560) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178809) (lf 1044932977064558628) (lf 3178809) (lf 3178809))) (node (node (lf 6509830161) (lf 837753101091291160) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668972421186) (lf 6375637000) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147479) (lf 120952453562376) (lf 8121147479) (lf 8121147479)) (node (lf 3408225) (lf 7748515307749944885286) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 7969876238833885413418) (lf 1204359)) (node (lf 30239724199943) (lf 9150512885654113337368) (lf 30239724199943) (lf 30239724199943)) (node (lf 135804116164807) (lf 127550328922120) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305946681) (lf 1044946171204288520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1206973497100812292) (lf 89620667170844) (lf 9003074058645175894072) (lf 1206973497100812292)) (node (lf 31339772796951) (lf 13422297134) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 127550328922148) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 990868890009960460) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838659591) (lf 1597552) (lf 8707908156658962727000) (lf 5838659591)) (node (lf 1564735) (lf 927843785336537146) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 1098987168514957382) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 972858889278554132) (lf 3293461) (lf 3293461))) (node (node (lf 85835946946058649289785356) (lf 136352864600080) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175328519691862294538) (lf 13825343566) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 108856349065224) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 129749620326436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 891810587452342322) (lf 4630814725)) (node (lf 58827831894059) (lf 1134990677303492632) (lf 58827831894059) (lf 58827831894059)) (node (lf 136903762043081) (lf 882782499154460684) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956054201) (lf 666609713080860684) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5301985295) (lf 13087719478) (lf 990902974870536252) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 1117012562409111598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564941984) (lf 891817740988891178) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 8117540246923703418892) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301641) (lf 1117015865977405536) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 136352864600128) (lf 614467) (lf 614467)) (node (lf 1621361844068098148) (lf 1062964968028889170) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522847) (lf 8707854076080038838292) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 702645107840745496) (lf 270351) (lf 270351)) (node (lf 15906463885) (lf 138553095848026) (lf 15906463885) (lf 15906463885)) (node (lf 7986896947) (lf 909820588183601160) (lf 7986896947) (lf 7986896947)) (node (lf 3244369) (lf 1062964968028782628) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 123156241842243) (lf 8560280139982768406578) (lf 13356032135)) (node (lf 61026049810447) (lf 9297996768450533867548) (lf 61026049810447) (lf 61026049810447)) (node (lf 104576584825608357357961242) (lf 1098983321835044876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 945832893064970252) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 1116994973108994106) (lf 8560181070686570725444) (lf 5570256915)) (node (lf 16711622839) (lf 963880283634581558) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 1044940129259290680) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 990873288056274964) (lf 8658034753) (lf 8658034753))) (node (node (lf 7969822190145161576596) (lf 85766202163216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 1117015860944044096) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1099008059235991647) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 882798990016725028) (lf 3457327) (lf 3457327))) (node (node (lf 1564823) (lf 83570400280600) (lf 1564823) (lf 1564823)) (node (lf 999912930287337614) (lf 1135026961187209306) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 882806686598234120) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342681) (lf 7231952430489609371686) (lf 3342681) (lf 3342681)))) (node (node (node (lf 5033385995) (lf 123156241842192) (lf 8707746009480191049784) (lf 5033385995)) (node (lf 16308986035) (lf 117658213859356) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 105015306240036) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492541) (lf 7231925394598193938444) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1243006692703223812) (lf 136352864952440) (lf 9003056050843736145988) (lf 1243006692703223812)) (node (lf 102816351084699) (lf 8265123229802647207990) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 972885278027612228) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 8560090972305744085012) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 1135007169977434128) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 16913072252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441600868458) (lf 765693303332175880) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359035) (lf 882806686598234148) (lf 3359035) (lf 3359035))) (node (node (lf 15100813465) (lf 10201071640) (lf 15100813465) (lf 15100813465)) (node (lf 133605361377491) (lf 12818284552) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798679) (lf 891820483057057800) (lf 7986798679) (lf 7986798679)) (node (lf 3162467) (lf 8707755006783841157158) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 801734196187250730) (lf 155653)) (node (lf 352291) (lf 1134990677303099416) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 108858027065352) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 1044942872669356040) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 819744752580083736) (lf 9002902921859335503928) (lf 13624254603)) (node (lf 12416606357) (lf 138548935098396) (lf 12416606357) (lf 12416606357)) (node (lf 139103322218715) (lf 108864469516324) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 7231952416195958210572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312403) (lf 1008919577168183374) (lf 8560280150977884684358) (lf 10537312403)) (node (lf 1126004372998078618) (lf 109963645550650) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 1062957271447273535) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 7305739396888977145876) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 1135009369000722448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107668906181) (lf 119860190117978) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941739) (lf 909808493555515400) (lf 1941739) (lf 1941739)) (node (lf 3326269) (lf 990893079265738788) (lf 3326269) (lf 3326269)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 8117477213021594533930) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 10201464856) (lf 12282290311) (lf 12282290311)) (node (lf 9076798001593970114710) (lf 860268902083624972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 1044950569250865160) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537246859) (lf 981874339434151964) (lf 990899676335603772) (lf 10537246859)) (node (lf 65424633258007) (lf 136352864600110) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827031) (lf 860280998456541222) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 7453367388276404027404) (lf 1056863) (lf 1056863))) (node (node (lf 12282175639) (lf 981902379597906006) (lf 12282175639) (lf 12282175639)) (node (lf 1564859) (lf 8043744288718243676218) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1044946177043005514) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 7969876226739257507860) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230805) (lf 14630469648) (lf 121506572230805) (lf 121506572230805)) (node (lf 15772377291) (lf 9150566958536455831630) (lf 15772377291) (lf 15772377291)) (node (lf 7584211049) (lf 129749620129800) (lf 7584211049) (lf 7584211049)) (node (lf 3227975) (lf 1062957271447273508) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3416479) (lf 7453367409167124955186) (lf 1105927)) (node (lf 12550758539) (lf 819740898383806492) (lf 12550758539) (lf 12550758539)) (node (lf 136904298930329) (lf 945860934504169484) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 8559955859918876213260) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1140973581) (lf 1116992774085738550) (lf 990910671452045372) (lf 1140973581)) (node (lf 66524816023607) (lf 9297996782744185028662) (lf 66524816023607) (lf 66524816023607)) (node (lf 827459) (lf 1098983323848310826) (lf 827459) (lf 827459)) (node (lf 2023615) (lf 8707854071681992327180) (lf 2023615) (lf 2023615))) (node (node (lf 31338296188937) (lf 1135043458626453624) (lf 31338296188937) (lf 31338296188937)) (node (lf 1728707) (lf 1135020364117164096) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 1098997069152944216) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 91263491948580) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 85772107743256) (lf 188431) (lf 188431)) (node (lf 129757137682628) (lf 16912449648) (lf 129757137682628) (lf 129757137682628)) (node (lf 16443662547) (lf 828760191729549320) (lf 16443662547) (lf 16443662547)) (node (lf 3195219) (lf 1062970465587003428) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188959098322862084) (lf 85766403489808) (lf 891813885987225656) (lf 1188959098322862084)) (node (lf 1466419) (lf 85769423683612) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 882810540257738772) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 747674507984289804) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 1335360) (lf 7969939303522319876164) (lf 14161191059)) (node (lf 16711622809) (lf 113261912113206) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 108858027065404) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 747678906030800916) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946378251) (lf 1134992876326060048) (lf 1946378251) (lf 1946378251)) (node (lf 118211393167559) (lf 13826064462) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 828739301008310280) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 1062942977795899428) (lf 3227955) (lf 3227955))) (node (node (lf 2214830097) (lf 900819991233216536) (lf 2214830097) (lf 2214830097)) (node (lf 6510206993) (lf 12818571300) (lf 6510206993) (lf 6510206993)) (node (lf 16712114419) (lf 990893079265738760) (lf 16712114419) (lf 16712114419)) (node (lf 3539291) (lf 909818389160493094) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 8560118005998136262698) (lf 155659)) (node (lf 1466531) (lf 981894680130830360) (lf 1466531) (lf 1466531)) (node (lf 48934106587159) (lf 115455096930312) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 972886377069330440) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 927848735823216664) (lf 8117540271112959230008) (lf 13624369291)) (node (lf 12349489300) (lf 1008892085954936860) (lf 12349489300) (lf 12349489300)) (node (lf 16980386013) (lf 115461539381284) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 8560117989505461846028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537312389) (lf 14631067738) (lf 8117540281008563880010) (lf 10537312389)) (node (lf 68723839311931) (lf 1008908577555349562) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 1098986069003329604) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 8117396136133673811988) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025421) (lf 123151745286160) (lf 33537051025421) (lf 33537051025421)) (node (lf 1044953874296258756) (lf 1135030264822464608) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2072813) (lf 1098959680723648520) (lf 2072813) (lf 2072813)) (node (lf 3440961) (lf 107756703416356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 8560280135584721895466) (lf 2483101701)) (node (lf 1035927981061849222) (lf 963853890657894424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526426882073) (lf 860280996711710732) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 1062968266563715080) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1155205) (lf 1134996726765027356) (lf 909835981346619452) (lf 1155205)) (node (lf 93696104730989123407757334) (lf 14362001454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095537184) (lf 990896932522786854) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974943) (lf 8560172032700990390284) (lf 974943) (lf 974943))) (node (node (lf 12282159239) (lf 1008926174237950042) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 1135009369001164858) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 1098989372571549770) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 9002893894868871446548) (lf 3391773) (lf 3391773))) (node (node (lf 121506572181645) (lf 16912449552) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206509461643) (lf 123159664394326) (lf 129206509461643) (lf 129206509461643)) (node (lf 8657969257) (lf 909818389160312840) (lf 8657969257) (lf 8657969257)) (node (lf 3162443) (lf 945866977925742628) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 9002893911361545863218) (lf 4764803079)) (node (lf 1400973) (lf 9297978754052024352796) (lf 1400973) (lf 1400973)) (node (lf 1117015867454570648) (lf 990896930777956364) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615731) (lf 765688905285795852) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 927843788759089210) (lf 1044956066809086012) (lf 1204243)) (node (lf 1405189058732695606) (lf 963870381587300406) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942147) (lf 972882534818578482) (lf 942147) (lf 942147)) (node (lf 2105473) (lf 747678904554389524) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210760) (lf 109961363521552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459221259480481796) (lf 917568) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 1062970465587028060) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 990883183660941348) (lf 3309863) (lf 3309863))) (node (node (lf 1319063) (lf 9150287705672744402968) (lf 1319063) (lf 1319063)) (node (lf 1062970471896088716) (lf 9150566962934502342742) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846315731) (lf 945853783786012680) (lf 16846315731) (lf 16846315731)) (node (lf 3359063) (lf 1099008059235991588) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138699) (lf 13423108112) (lf 1044936275599523896) (lf 1138699)) (node (lf 11289920813158002606098) (lf 1008916278163537948) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675162) (lf 972882532805312532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 8117315066942334484492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 123156241842240) (lf 8117540277710028996676) (lf 14161240211)) (node (lf 33539064422427) (lf 119858981978166) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852597349) (lf 891820491177246788) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 9002758786880050085908) (lf 3187075) (lf 3187075))) (node (node (lf 3959644171) (lf 837769590141796368) (lf 3959644171) (lf 3959644171)) (node (lf 118210990497927) (lf 1117005970708299854) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 909804095508938760) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 909824986230177828) (lf 3424567) (lf 3424567))) (node (node (lf 4362346521) (lf 819738702581776408) (lf 4362346521) (lf 4362346521)) (node (lf 184724396556304) (lf 105013292728328) (lf 184724396556304) (lf 184724396556304)) (node (lf 16980549861) (lf 107756703416328) (lf 16980549861) (lf 16980549861)) (node (lf 3342685) (lf 1062940778772791334) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 972870983906459690) (lf 1204357)) (node (lf 1315106069256880132) (lf 1135017067461705752) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311441748119) (lf 120959097602056) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393833) (lf 945866977925742600) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944059559941) (lf 1134996726496591896) (lf 8707854095871248138296) (lf 15944059559941)) (node (lf 16376070292) (lf 12214255662) (lf 16376070292) (lf 16376070292)) (node (lf 1135030266232520860) (lf 120959097602084) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 891789696731414540) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838675991) (lf 15033983072) (lf 8707908148962381332554) (lf 5838675991)) (node (lf 1423205656265465914) (lf 1117002671233892410) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047274535) (lf 1044943978019749958) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 882786895388966932) (lf 3490065) (lf 3490065))) (node (node (lf 51129237020685) (lf 1638416) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519692063694914) (lf 117661569302606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960527) (lf 101158828146696) (lf 7449960527) (lf 7449960527)) (node (lf 3178821) (lf 118753161871396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 7231952437086679138354) (lf 4630618117)) (node (lf 15570763942) (lf 1008889886931681304) (lf 15570763942) (lf 15570763942)) (node (lf 123709622509769) (lf 105012756185100) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238745) (lf 1062977062656868360) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5301739535) (lf 100066497396790) (lf 1044943972181000252) (lf 5301739535)) (node (lf 135801968320663) (lf 16643981358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564942040) (lf 860288695306485802) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105591) (lf 8560199054298754662412) (lf 2105591) (lf 2105591))) (node (node (lf 1253401) (lf 1135026963804553306) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 119860189937728) (lf 1597507) (lf 1597507)) (node (lf 1621357445551800420) (lf 1044950575089516626) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440927) (lf 8560262109091584475156) (lf 3440927) (lf 3440927))) (node (node (lf 990879889489084556) (lf 1117015860944044048) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713357) (lf 123159932829786) (lf 13624713357) (lf 13624713357)) (node (lf 8255348851) (lf 828755793682972680) (lf 8255348851) (lf 8255348851)) (node (lf 3293515) (lf 1062960569982205988) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 9002920932959310135346) (lf 13355835527)) (node (lf 15839084684) (lf 8264979100320919928860) (lf 15839084684) (lf 15839084684)) (node (lf 51133398278219) (lf 1044912086343999500) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 882782497342259212) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 981886984287633466) (lf 1099008059235991612) (lf 5570207763)) (node (lf 12416639129) (lf 1135007169977516086) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 882810542673657912) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 81367887282196) (lf 8658067521) (lf 8658067521))) (node (node (lf 119309428072601) (lf 83570400100368) (lf 119309428072601) (lf 119309428072601)) (node (lf 13490495621) (lf 1008926169741606976) (lf 13490495621) (lf 13490495621)) (node (lf 7315742763) (lf 1099005865245966440) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 801734195516096548) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 10200924184) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 1008926170815397978) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 1062947375842476040) (lf 2007157) (lf 2007157)) (node (lf 3178841) (lf 7231925408891845099558) (lf 3178841) (lf 3178841)))) (node (node (node (lf 5033271307) (lf 1597456) (lf 7748515317645549535288) (lf 5033271307)) (node (lf 12282388627) (lf 113260167282716) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057755) (lf 1098959680724262932) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019261) (lf 7231889365801174908940) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182728842672787832836) (lf 1638435) (lf 8560280149878373056580) (lf 10182728842672787832836)) (node (lf 67623924883483) (lf 138550679928886) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693637) (lf 945863686705791044) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 7969759133148945661972) (lf 3252619) (lf 3252619))) (node (node (lf 10537361547) (lf 963870381587218448) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 15034024032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 1062926485121237000) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211577) (lf 1062947375842476068) (lf 3211577) (lf 3211577))) (node (node (lf 6510092321) (lf 9150422813661565763608) (lf 6510092321) (lf 6510092321)) (node (lf 12470404365078690807826) (lf 105014500835336) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 127550328635400) (lf 8121147447) (lf 8121147447)) (node (lf 3440993) (lf 8560172046994641551398) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 8560172049193664806954) (lf 1335431)) (node (lf 56628540203047) (lf 9298086838244058185752) (lf 56628540203047) (lf 56628540203047)) (node (lf 9076798002144061571270) (lf 129755190755336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 1062960569982205960) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1206980094371930122) (lf 927831143905607708) (lf 891820483057057852) (lf 1206980094371930122)) (node (lf 31339772698647) (lf 524334) (lf 31339772698647) (lf 31339772698647)) (node (lf 778327) (lf 129755190755364) (lf 778327) (lf 778327)) (node (lf 1153060609606910172) (lf 1044912086343712780) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838921751) (lf 16643981347) (lf 9003074076237361938520) (lf 5838921751)) (node (lf 532543) (lf 119859250413626) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 945866978798223434) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 990873288056471572) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 138551887888400) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233317385788735498) (lf 136353267253326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 111055640756232) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 134148203708452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 945853783786094642) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 9298275989428408090648) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311441666201) (lf 891817738975625228) (lf 119311441666201) (lf 119311441666201)) (node (lf 136904835801273) (lf 6789068428839538032652) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 13892706443) (lf 963870386754863158) (lf 1044946171204288572) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 1135043453861691438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564909216) (lf 972882534281707562) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056431) (lf 8560262104693537964044) (lf 2056431) (lf 2056431))) (node (node (lf 18143619751945) (lf 1135030262339436640) (lf 18143619751945) (lf 18143619751945)) (node (lf 680003) (lf 138551887888448) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 1098993770618060882) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 8707908119275567382548) (lf 3178789) (lf 3178789))) (node (node (lf 778273) (lf 6715317487938654404632) (lf 778273) (lf 778273)) (node (lf 15906611397) (lf 15033303136) (lf 15906611397) (lf 15906611397)) (node (lf 8255332403) (lf 972870983906312200) (lf 8255332403) (lf 8255332403)) (node (lf 3260753) (lf 990910671452045348) (lf 3260753) (lf 3260753)))) (node (node (node (lf 891803995751956615) (lf 10939662403) (lf 8707908135768241799218) (lf 891803995751956615)) (node (lf 11142112669538808283150) (lf 109961632284700) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 104576584825608357357895706) (lf 1098955282677751820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 972854491231846412) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 1135009371618508858) (lf 8707755023276515573828) (lf 5570453523)) (node (lf 136901614297241) (lf 981894682144096310) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 1062950674377728056) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 1044916484390027284) (lf 8657969249) (lf 8657969249))) (node (node (lf 972878684850667668) (lf 109961631989776) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12027736550504854511682) (lf 1135030259721961536) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 666609712007053320) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 909820588183601188) (lf 3506479) (lf 3506479))) (node (node (lf 1564815) (lf 1116976278525034520) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 9298276025712291807322) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681444) (lf 891813885987192840) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3359067) (lf 7969822193439333613606) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033517067) (lf 10939662352) (lf 9002893914660080746552) (lf 5033517067)) (node (lf 16308920467) (lf 119857237147676) (lf 16308920467) (lf 16308920467)) (node (lf 1567320846489067610) (lf 105015708942372) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366109) (lf 8560090967907697573900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1243008891726479364) (lf 138551888207996) (lf 9003074065242245660740) (lf 1243008891726479364)) (node (lf 138001260109995) (lf 1008906379606097974) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 990899682979577924) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 8707664924895688933396) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 102258876825616) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 981902379933450326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 828743699054886920) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3391803) (lf 891813885987192868) (lf 3391803) (lf 3391803))) (node (node (lf 123156108116120) (lf 981868287690801176) (lf 123156108116120) (lf 123156108116120)) (node (lf 120410953375891) (lf 6375833608) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 909834881834975240) (lf 7986667575) (lf 7986667575)) (node (lf 3195235) (lf 8707836071577133973542) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 828755793951522858) (lf 548869)) (node (lf 417827) (lf 927851484602286104) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 111063492804616) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 1062957271447273480) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 837759151089598488) (lf 7969903268128231079992) (lf 11476787339)) (node (lf 16443187379) (lf 8043744272225569259548) (lf 16443187379) (lf 16443187379)) (node (lf 123709890977949) (lf 108858027065380) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 7748461250260765179916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86321931657349) (lf 1008919579315667022) (lf 8707854103567829532742) (lf 86321931657349)) (node (lf 1126004372998013082) (lf 927843783054721082) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676933) (lf 1062957277017636932) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 7453313349478921994260) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 13422297104) (lf 1286173) (lf 1286173)) (node (lf 1044953874296258756) (lf 1117012567778066522) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16980484325) (lf 990873288056143880) (lf 16980484325) (lf 16980484325)) (node (lf 3350935) (lf 1044936275599491108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3178869) (lf 8560199070791429079082) (lf 1089541)) (node (lf 15503646887) (lf 136349643374616) (lf 15503646887) (lf 15503646887)) (node (lf 1777753) (lf 105012755988492) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 1098993765584617480) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1155211) (lf 1008895937198424092) (lf 1044942872669356092) (lf 1155211)) (node (lf 65424633159703) (lf 13825065006) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827023) (lf 105014501015590) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 7748515293456293724172) (lf 1007727) (lf 1007727))) (node (node (lf 14429659287) (lf 1008923975214694486) (lf 14429659287) (lf 14429659287)) (node (lf 1564855) (lf 9150566947541339553850) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1044946171204460618) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 8117450179329202356244) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 15033171984) (lf 88521223348365) (lf 88521223348365)) (node (lf 14698504331) (lf 9150593980134220103758) (lf 14698504331) (lf 14698504331)) (node (lf 70926084186217) (lf 134148203511816) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260743) (lf 1098986069003108388) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 7969876243231931924530) (lf 1006706695)) (node (lf 15772115115) (lf 900819991501651996) (lf 15772115115) (lf 15772115115)) (node (lf 136903761928345) (lf 945832893937762316) (lf 136903761928345) (lf 136903761928345)) (node (lf 9445854497302006923448) (lf 8707529812508821061644) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1140973577) (lf 1135007172595253302) (lf 1044953867785797692) (lf 1140973577)) (node (lf 66524279136281) (lf 109963377115190) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 828760194346844210) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8707908114877520871436) (lf 1958111) (lf 1958111))) (node (node (lf 48932092846089) (lf 702645106632753168) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 14362001472) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 1044956072647655516) (lf 15638241481) (lf 15638241481)) (node (lf 3326245) (lf 882796790993436708) (lf 3326245) (lf 3326245))) (node (node (lf 778263) (lf 7895909108658213191704) (lf 778263) (lf 778263)) (node (lf 120959836651660) (lf 138555109113976) (lf 120959836651660) (lf 120959836651660)) (node (lf 16443662515) (lf 97860561813512) (lf 16443662515) (lf 16443662515)) (node (lf 3227987) (lf 1098999263142838308) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1188963496369373188) (lf 100066497314832) (lf 909828284765143096) (lf 1188963496369373188)) (node (lf 32439284424723) (lf 1116978477548437532) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 882786897200971796) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 7231871351402665394188) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 1597504) (lf 8117513256112264724548) (lf 12013723795)) (node (lf 1531963) (lf 7896134305132256542774) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 118760074313788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 7231871355800711905300) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 13422149648) (lf 3959660571) (lf 3959660571)) (node (lf 127007486189767) (lf 963883583377424462) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 76969840574472) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 828760191729549348) (lf 3277107) (lf 3277107))) (node (node (lf 4362346525) (lf 100065759117336) (lf 4362346525) (lf 4362346525)) (node (lf 7583948817) (lf 107764958093380) (lf 7583948817) (lf 7583948817)) (node (lf 16980549875) (lf 1044936275599491080) (lf 16980549875) (lf 16980549875)) (node (lf 3244381) (lf 972868784883204134) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 8707691958588081111082) (lf 77978150488493595035746308)) (node (lf 160531180961796) (lf 1008916277895102488) (lf 160531180961796) (lf 160531180961796)) (node (lf 103366625961301253300994070) (lf 118753161895944) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 990900775847247880) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 13087473688) (lf 8560262128882793775160) (lf 13624500363)) (node (lf 16376070322) (lf 9298167905236374257692) (lf 16376070322) (lf 16376070322)) (node (lf 15101304989) (lf 115455096930340) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 8707691942095406694412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 702645114753925252) (lf 14631329882) (lf 8560262138778398425162) (lf 702645114753925252)) (node (lf 68723570860061) (lf 102262098100282) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 909835989198389318) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 8560117993903508357140) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477269) (lf 136347495432208) (lf 33537319477269) (lf 33537319477269)) (node (lf 127557845983430) (lf 136352864600176) (lf 127557845983430) (lf 127557845983430)) (node (lf 1957999) (lf 91262015537160) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 108856349261860) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 8707908131370195288106) (lf 4630585349)) (node (lf 1515687) (lf 8265123213309972791320) (lf 1515687) (lf 1515687)) (node (lf 66526963769369) (lf 765688908842614796) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775325369) (lf 1044956066809085960) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286285) (lf 1335342) (lf 945864778902454332) (lf 1286285)) (node (lf 93696104730988573316399126) (lf 14630469678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 141302345474265) (lf 1062954526560845862) (lf 141302345474265) (lf 141302345474265)) (node (lf 909407) (lf 8707745985290935238668) (lf 909407) (lf 909407))) (node (node (lf 14429642887) (lf 119857707090010) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 9298276008120105762874) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1098989367538212938) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 8560199058696801173524) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 1117010363385823248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 14362214486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 972868784883023880) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195211) (lf 972888576092618788) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 8707755013380910923826) (lf 2617434119)) (node (lf 1941675) (lf 837755296893321244) (lf 1941675) (lf 1941675)) (node (lf 1117012018962432152) (lf 990868890211549196) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389615723) (lf 801717702841630732) (lf 8389615723) (lf 8389615723))) (node (node (lf 1543675923) (lf 12483584058) (lf 1062970465587003452) (lf 1543675923)) (node (lf 1405189058262908952) (lf 981884780365217846) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 106994141370981130044981282) (lf 990896933328093234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 765693303332306964) (lf 8658067577) (lf 8658067577))) (node (node (lf 119307280507029) (lf 10200743952) (lf 119307280507029) (lf 119307280507029)) (node (lf 1459221259480481796) (lf 16643981376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 1098999268176199772) (lf 7449976939) (lf 7449976939)) (node (lf 3326247) (lf 1044926379994693668) (lf 3326247) (lf 3326247))) (node (node (lf 1319055) (lf 9297861658262689251352) (lf 1319055) (lf 1319055)) (node (lf 129757137633420) (lf 9298140915524447191126) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846315699) (lf 972875381952888840) (lf 16846315699) (lf 16846315699)) (node (lf 3424599) (lf 765703200144965670) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006739467) (lf 113260637044752) (lf 1062950674377441336) (lf 1006739467)) (node (lf 11289920815357025861650) (lf 109961632677916) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029609626) (lf 990896931314827284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 8560036924712169029644) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 10939662400) (lf 8560262135479863541828) (lf 14161436819)) (node (lf 67624059232283) (lf 123157516910646) (lf 67624059232283) (lf 67624059232283)) (node (lf 7047258181) (lf 891820484734795844) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 6789167512429386874900) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 100059853537296) (lf 6107389979) (lf 6107389979)) (node (lf 127007083520135) (lf 1135020369217814606) (lf 127007083520135) (lf 127007083520135)) (node (lf 9224444023324234301610) (lf 972854491231649800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473719) (lf 972875381952888868) (lf 3473719) (lf 3473719))) (node (node (lf 6509830169) (lf 837753097870065688) (lf 6509830169) (lf 6509830169)) (node (lf 184725470298128) (lf 81370235961352) (lf 184725470298128) (lf 184725470298128)) (node (lf 1135043461982863588) (lf 111055640952840) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3318163) (lf 1098969576328626214) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 990885382684377130) (lf 1335429)) (node (lf 1315106069256880132) (lf 113259898847256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804250415303) (lf 120952655151112) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 972888576092618760) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9887580933094851559428) (lf 819744752848519196) (lf 9003002001051137835064) (lf 9887580933094851559428)) (node (lf 1499191) (lf 1116992771199516718) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 120952655151140) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 909804095509331980) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691175955) (lf 917539) (lf 9003074068540780544074) (lf 3691175955)) (node (lf 1423205656064114716) (lf 1135017069743407162) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7986798631) (lf 1062958376529264710) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 891794094777925652) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569877) (lf 123158724870160) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175256455500754599946) (lf 119860592590926) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927759) (lf 4026826760) (lf 7449927759) (lf 7449927759)) (node (lf 3195205) (lf 120952453562404) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 9002839868166017318962) (lf 2483200005)) (node (lf 1400875) (lf 9150593950447406153752) (lf 1400875) (lf 1400875)) (node (lf 136904298930391) (lf 76972189777932) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 1099005860212703240) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3154239499) (lf 109963377926198) (lf 1062958370958917692) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 16912449582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1013431976714764448) (lf 882810541734133802) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105583) (lf 8560235083095773691916) (lf 2105583) (lf 2105583))) (node (node (lf 13745439023113) (lf 123156241973344) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 123158724870208) (lf 565315) (lf 565315)) (node (lf 1621361843598311524) (lf 1044950569250971730) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473695) (lf 8707836061681529323540) (lf 3473695) (lf 3473695))) (node (node (lf 990878240020267148) (lf 136347495825424) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906611403) (lf 14630649946) (lf 15906611403) (lf 15906611403)) (node (lf 7852679251) (lf 93462515236872) (lf 7852679251) (lf 7852679251)) (node (lf 3178833) (lf 972892974139195428) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 10939293712) (lf 8707836078174203740210) (lf 11208417415)) (node (lf 25841409253391) (lf 837755300114546716) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626206978131) (lf 1062954524816015372) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255266875) (lf 891789696731217932) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570224147) (lf 1008908582051905594) (lf 7969885260326791331908) (lf 5570224147)) (node (lf 16711622839) (lf 927851486615552054) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 972882535221231672) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 882786895388770324) (lf 8658034801) (lf 8658034801))) (node (node (lf 828750302635278484) (lf 1116976278524854288) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369543813) (lf 1117012562409111616) (lf 15369543813) (lf 15369543813)) (node (lf 7449960491) (lf 1099005860212703327) (lf 7449960491) (lf 7449960491)) (node (lf 3359023) (lf 828755793682972708) (lf 3359023) (lf 3359023))) (node (node (lf 1564827) (lf 981868287690653720) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 9150593986731289870426) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 1098976173398310920) (lf 68727597867123) (lf 68727597867123)) (node (lf 3211609) (lf 9002812839971183280166) (lf 3211609) (lf 3211609)))) (node (node (node (lf 5033287691) (lf 117658683621392) (lf 7969876246530466807864) (lf 5033287691)) (node (lf 16308953267) (lf 8265069172313467502620) (lf 16308953267) (lf 16308953267)) (node (lf 53332555816989) (lf 105014500835364) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558125) (lf 8560054939110678544396) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182728842672787832836) (lf 1638595) (lf 8707854102468317904964) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 8043744286519220420662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 945863680263340100) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 8707628896098669903892) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 1008906378532012048) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 1638512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408036) (lf 1098955282677071880) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277113) (lf 1098976173398310948) (lf 3277113) (lf 3277113))) (node (node (lf 10805813401) (lf 9297996766251510611992) (lf 10805813401) (lf 10805813401)) (node (lf 12470512451469747699730) (lf 105014769303560) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896983) (lf 129749620326408) (lf 7986896983) (lf 7986896983)) (node (lf 3490145) (lf 8707745999584586399782) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 8707746001783609655338) (lf 1204363)) (node (lf 56628540137479) (lf 117657945423896) (lf 56628540137479) (lf 56628540137479)) (node (lf 8191327264458147414166) (lf 129749620613128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943288) (lf 1098989367538040840) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1206980094170578948) (lf 10940022812) (lf 909834881834975292) (lf 1206980094170578948)) (node (lf 65424767508519) (lf 136347495432238) (lf 65424767508519) (lf 65424767508519)) (node (lf 778319) (lf 129749620613156) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 1062926485121630220) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84023517546404981246148614) (lf 16912769148) (lf 8707908158857985982556) (lf 84023517546404981246148614)) (node (lf 516155) (lf 123157785346106) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 972888583004946506) (lf 15638257863) (lf 15638257863)) (node (lf 3227927) (lf 1044916484390223892) (lf 3227927) (lf 3227927))) (node (node (lf 85837127663781805736280084) (lf 13825064976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698537163) (lf 138552290541646) (lf 14698537163) (lf 14698537163)) (node (lf 131407344877774) (lf 118753161674760) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342661) (lf 945863679390810148) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 990889780730888242) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 927827290380156956) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 136903762043033) (lf 891789698409218060) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302812360920) (lf 666609714691473420) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13892706439) (lf 981884785264377910) (lf 972892974139195452) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 837769590544482358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1044940128319766570) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 8707836057283482812428) (lf 2056415) (lf 2056415))) (node (node (lf 31337759285257) (lf 136350381572208) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 13825065024) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 990910678095855704) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 9003056024455457079316) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 6862891440528599253016) (lf 221207) (lf 221207)) (node (lf 14832672909) (lf 136354475212896) (lf 14832672909) (lf 14832672909)) (node (lf 7718199347) (lf 1044928579017981960) (lf 7718199347) (lf 7718199347)) (node (lf 3293521) (lf 1044953867785797668) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13745036271623) (lf 138549404860483) (lf 9003056040948131495986) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 927827290380304412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733439179) (lf 105013292859412) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 990868890009763852) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 13423108160) (lf 7748542345840383574084) (lf 10134659219)) (node (lf 1515673) (lf 1008916279908368438) (lf 1515673) (lf 1515673)) (node (lf 1892515) (lf 1098979471933562936) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 1062930883167944724) (lf 8657969217) (lf 8657969217))) (node (node (lf 972878685320454294) (lf 10469212176) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12027664488512300269574) (lf 136347495825472) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 76968229961736) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 972870983906312228) (lf 3522863) (lf 3522863))) (node (node (lf 8191210140627507527822) (lf 1134990677302951960) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998018190) (lf 1117015860944175200) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675405039932162148) (lf 909828284765110280) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3391835) (lf 8707691956389057855526) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597722763) (lf 136350381572112) (lf 7969885253729721565240) (lf 9597722763)) (node (lf 133602945163411) (lf 123155772080156) (lf 133602945163411) (lf 133602945163411)) (node (lf 1567305453124927516) (lf 12818284580) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329366077) (lf 8707664920497642422284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243008891927830532) (lf 13825761358) (lf 8117477228414757322822) (lf 1243008891927830532)) (node (lf 138001260109979) (lf 9150593966940080570422) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 990899676537126980) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 9002812830075578630164) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 12482723856) (lf 12550627467) (lf 12550627467)) (node (lf 119310502125765) (lf 1008923977697722454) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441600868452) (lf 81367887151112) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3522875) (lf 909828284765110308) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 1008889885857677336) (lf 1335331) (lf 1335331)) (node (lf 133605092909203) (lf 107764957872136) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 945863679390810120) (lf 16712130803) (lf 16712130803)) (node (lf 3228003) (lf 8560280133385698639910) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p34420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424a8ddc55b23750d4619b8350a43713dc8c3508d863e4232404c339101148662818358a2930c948a443e1894e0f82234c4a308d10ebe1a183ae87b7129c1ed43d9894e0f621efc4a707bd0ae619382b8857b0c9c15e42bf864e0afa200c34508010c26192830886070c941814301864a0c02116c2090459100e1a2840286f70d041bd4425894a1092211c4a5084510862528420856f0c9c15b42bb864e0aea141c20d0505092e105824a86fb0d041be437986820de21bac34106e90dde1a08376880f0d14203441d894a107220fc4a5083d12e625084b888e3128c238446d894611b2235c4a308d511be251846e896f128425b44b5894212d225dc4a10975480e1a09202a4030b749005163894a458a3d6c3270f591c8e41b8722a42f00e406a921581fa484e8d9834e8fa31fe43e8476d906e1db2908c05303bd483e2ef834f241b1e74416520b832639c2904c71b1059481e29485210c8148160fd844302bd480e02d852b06f90d3e19b834ea4030c9c3028125057547fe24c86e1095944be0bf912e880b0d1420251fd83ce0c2c8fdc167033d1cc63c98730a3d707d48f551f98cc20c0a8fbc327024a0ada41ac837106947d66fa8d73032636226aed1f523ee065c0cc8d5ca3ef361c0c98d70a3eb35fc6b381951be547ce3b08794a3e30cdc01c80fb23660d3a202c5d1080947be0ba80a3035d47b6252860b06d6108a202c0ef080947ae24c86e1095a45bc1984ee9868615b42734e6d9dd239b40c98fe8a3d3128422181fb0dca12e2182c3250609479e0e581d302ad47968ef81f703a606ca8f1c0e5080d478629485250d9509b6103826ca3bf07dc0ab51dd868a039420251db8cc20c128ecc3450809475e289804d0a6e475603391d3901a1c163f78704a3a302cc13151cf8a2e16ec15184cf04461bf44024307864a0c1a8e6c3250cc20c1a8e5c17703694726277853686970cdc1a551c7840a01cc12151c5885a10ac5c551c38d761acc32351c18da21a1a8dfc12708411d5619d855b0eaa46ea1a6c035069946f619285c30b8e0c0a8ddc20500fa090a3cec7ef0f3946e60e581d302bd46de06a803722ca46d68b080fa8e371fbc38d51b38f3e1c763c3871c8d7f07e435f86b3091e12ea8d8c4db09ba19b28d7c593064602cc13051ad8daa0cba8d5c337069b13d41a651a9805a084a8d3c07323214696279867f0af9468e0a381411e051d8641e876082c3058427d84f721f905867d284f31f4d05760ae81cd02c10aae19082aa80c700bc1a6806323431bc43cb5093863a424a8cbc02f069909fe012913b04fe0aea8c5c7890eaf212c3ab472d908a1cb232ec12702bd196e32e865b09cd45ce2b2859ea2e305a422e516f8f1e1fde3fc87f6a12707d4199508d8cb205bc17b41b989460c9433586ca836f06dc0e581b8902b133c8c5857c842b13c410a48098a3201441b1470184261bee03286f58e7e1bc641f87008c931bc4324908f0e8a1bec3ce850320ee0cdc7c1803b22e11bc6324908f0a0641dc8b78f828c93378c40486f1210e1924283909109d23e0c10987410dea20542a9908d0c92141c8489173212619fc834508d8b5215da324cde31f06202427482131bc641dc40486f1210e0cec27487450df61e741a646458c921ad43224809805a3e0a378d173212613a4378833720ee141c7c1908d21211bc6274919720ee141c7c19091042616a4274873f0e821bc437a8809102a467e29a84c70af142361d8908d0cfa16a48cec213233715ec8ccd17d0e81465e8b884e90f3a1bec3a282131f0546563a086f50e1a46428c9c67d0af9464601480c90135463e1298e88a31b133c8c5c811107a1fea8c4c67d0bc108461008210a30f08040198216a30b154c2bc51838aaa15e28c0c34d0afa45fe3cc917d906220528bdc67f0bc145e62d48534a2e745cc7c1850920ee45be01d916ea2ef1e7437d91758e8a084a8b9c7450df61e747c1850920ee00ec19b917189d20d3237bc6f7105617828b7c4e904251eb6307813105751bb63d686ed22db1cf4109516b8f5a20f43ca51698b5215e21a8c4f900720d428b3c0d501f9459627d8216a2c7183c09884208fe307a40e484ad0e66212c3f851618e861c6640d8718a2bf18a431886caa2bb0654050515b8e4e1fe441c462d8cbe11b225ec4a1097915fe31686390d9515ee2bf84c10af545662a9857ca2af051c30d895686b30cfc1c28358a29319a41815145898e14d2350c0e101be077a34fc69f0d661a82003c007000645223a7c12505aa055a1eec4a707b91bf637e874e8e9b1d343d4c7ef0f511d468a28750a2ab20f43d647a18dda1e827aec5550aa63d728a9c83d0ea145463d187ae8f931bdc3e4514f800e00048a6c51306c1452e37888088ecf1bdc3b347a38de21e8a8a4c55307311ed619f83588e971d2c41f87628eab0e643da8754a28f15f43d69145907a20428a1c83f0e951ed637d87b48e9320f43a451418eca1d4e4188752a27f145429b513d825604bc012513b825a04a4012513982460484012513789460e7c1ee4331863a0cc289ac1cd03a606d2899c12502bd44c60e781d50369084e1008212a25f1ae43598245060d44b635c86b302ee0c12895d06d0b5241ba894c05300ae077a893d127225200a40168e3aa253449c6bc80331ab9449e0158031006e357a892c1f5065d) (ReplayFast.packedGroup 6 0x4c364cc8b6b07ca2e228bbc03b22ee0d22985c3ff084949b62e7926ca613194c3445307806e083a982c6b508454c0e35b84bca6031c5c07d52ff83a611c297ec02d09f64bee03392f98dea084a97bc04b005e019c8d0834aa5eb060c335846ca5e71b9c32152e78dce4b9a978c1fb25071b9494152ef82ce4bb632982f6a5d7123437292e98b1a1a72973c1f909714b962fe811d05594b8e13292e18baa0a4a96fd13b004a09d415d52dd88f22f0296dc3e314dd4b6616392d7822617d415652d5a5aa426430d9122a5ab185c30e909aa5a710b45d651c5941e47145bf52d1832e066472152cf826210925c0d2cf170210bc50552cf885210ac50952cd8be61882074c0ed01d2077a965c177035d4b26192817703bd4b1e0bb83069753266c5c783e716d92e9e22187b4936f05e41d2846e881f07541ad83d7081e0fc423549b5936a2f7c4db83e5175126d64da83e907ce2e9a4dac9b507c62682962c175244302f491052b1823a4ac2961c3e917151df63be878aa52f4a5c1a751b783ea46da960c2550d3e06dc1e58289011e15b412592bf82ee476a95ec1f923954aee0f891af0dbe1d5c3c48332a57304742fe81c90ee20aaa95bc04b04454ad605781ae9553049c21140b5816a02cc55452b3868a0d0c23552b18bfa0aaa957c3a7030211ba956c39f25514aae08e85fd22994aa635986b7254f11bc0ea83dc964f194c3288b26a54b48f40d052a38e461c7a950c04b0a2a457294fc12710a94a7618f877b0df20bdc088826505754a6e0ea846ea533026c389879ea52f14dc94ad14b0f2d4a4e360869ca52302bc8e5528f8cd2091c183526f864a49ba3f9c7f309594a36391878d066548a632f9228881b1e1c0b486510392103422d528b86d20f6a944c12502b54a1e0bc848703694a161b28386a507123425d52818662068493fc72f0f1d495e0b39256a4fb05cc0ba8024a4af0c3c92b527b8b8a477293cc6b50d761a7293bc713103149d61258254a4e71b94330869ca4e3181c365526f8cca0c14936c5cb0d9549ae2cc8260a4d314dc933d14b0e7d49962b5824aa4c719a418352618cbe121434e516d8dd645b292fc1670616068291ac31124694976372925b891a1a7292cc237235d495e32982f8a4ab14243da52538daa041e198868910361e2a080c1070202009232ec4390cb912463728490a4a305e4914524fa296204a926c7470f3d492e0ec8156a49307ec25c5247a2760af2922c66b08e1490e2fe811d0821490609282baa47f1f74395523d8e62211a91dc1cf03b2056291cc125057948de1cf846a829b04540a652358daa0cc2248c1f9092212ea919c1f9091e12ea918c51f07b148be0bc846ea45b14ac1bd522b82d211e422ec65108b948a61cf846ea44f13dc912d21b244746642be52218746024290fc36507b548761b283df23ff1b0c21151d183ce473e36f8330a36f1b8419851ad8f2220928cbc1fb088612f28c9c7270f1d46262cc8262a3031f243cd517183b2057a3f9c81b0fe545961e783c9073e12528aec00f0e6945360e48800a24b0e04211485586ca108a429c6d308f612b213fc32704fd1fc624c87f090a30cdc8c0484f8406473a031c33700c521360168700909700c48ae484989e64622422c4fb22f5210e27991928eab01f43aa483f8646474241ec31d235920de10091b690630cdc8cb4821893645c23fcc33922991fbe01b91648fc713ec109421584020852134c20704d1083e100820e86670c7419942618646098211fc205047d090e102824284830814120439d86760e721aec33906b90d8e19c8362855b0c8415642238406088a110c2030441098e191826284bb0c8c12e439986760e62157c321055d0aa619082a884bf0c8c12f423d840a08f2138c20704e109be103826e84d7081c1354793863a4492197c31d065d0cb618e832c86570c741954349866e0d221fbc33d07ed0d7e19c835e86c30ce41b043f3867a0fca1fac33d07e9116624d845888bb126c22e47298f261ca23c8c7930f211dfe3c9877e8ebf1e4c3af41c98ff20722397c7f90e5d1e1e3fc87e28e2b1fe438a47278ff21c9a3c2c7870f091d1e3c387468e271e1c38947078f0e1c1a3b4c7870ed1003e3f7800e8fd71fbc3f547bf8fde1efa388c7ef0e211d6e410875a8f9f20dc3e7481b908a210a3efc8450fbd1df6422877c8ffb212c3fe46f990961be23eec84b0fb91f3642587cc8ef7212c3bd476b90961daa0b8c81b02e120ae40d882a8fd3206c3f4478390361e0a3bbc81b0eed1f9e41887e68f7720c43dd47b190621ec2386c8310e191f5e41f87d68f7320fc3dc4775907e1dd239cc83d0e711bae41e86ea8f8720f43e146b190a21ac2402c8550d61200e42686b09003214c35847ff909e1ac23fec8490d61133e40084ce8ff71ffc267473b8ffa133a39cc7fb099d1cde40284ce8e6b200c26741c98e720722399c73703911ca639d81c88e3f1cd40e446f98e6607220b8c72902e1047e38f811e801f1be400746f38de6003a377c6ef001d1bae375800e842f0804279821685ef0c7c17b42f9863e0be222dc49b08b5103e24e840e88231274208439786760e5a1cdc33b07350e5619d839487f30cf41fc44ad893212b28fcc1f523fd18b619291f88947128c31651bf894a46fa774c20b1dd1476e19291daa3c70d148f150938dc2)) (q (ReplayFast.packedGroup 6 0x1c148a5937e97eb01349d34b4196824654278937b17ea084c39f914b279e4d6c61e83b507824df460e4bf5a6b630f41da83c126f62d048ca84f117ea329468b8d0f27b716a42a993d98af232ee9b58818987b32ec9bd8b41232a13c4109873f229630f49e7c51322f130f65a0937b232a13c45fa82130e8a1c443828ca5180630f49e6d19101924ebe0048064997732ec9bd8b41232a13c45fa8ca518ae345c9d78c1c99774d6c5fa824f19760ecc1de937b168246542788ca504261cf43a287a10e224f6461e93cd279e31029ecd38b2666032460a819917f532ee9bd8b41232a13c45fa8ca5185a32ec5fb93af809a1c060648700a70301948e98534a6fb46545a08bf5194a345c9be8d290a2601341e987a106c14d6e9bd935b17fe46545fa8ca519da144c5a084f1009a4e029add37b16824654278821316824654278935aa49b493410a537b968200ec019802d17d22ffc1e08b41005a00cc01d919517ea32945ff8be9180630741da914f180d4db61c787b4a32b4db45a08c19005a46549d7937b1aa20f049ee537ba6da30648ca93af27b234049bd879f0e8e46a45a053d9a6da4f1c8ca93af17ea329468a8c19168200b41da8d2507a64f6c65f807d27b20e629edc24d23294f663768b40a75f2d049b693af09ee0f046a85195a6da306462991951aa24f6426093daa7b34db48ca8d511682306401693d9049e32fc2ad8d2507664f766808213249a4dea9edd36d17ea329468a804d097e4ebc1d98d2507a601d49e48360a7b34db48ca8d5118a62d0460c802d04264db45fa8ca51a2a1cf43a291550f3a4dec68083b31a4a0f4c9e9c07507314dee5a0802d069d46569b68c5318324dec6928075232a2d0427b91a8a6f74db45a08c5309ee3064016937b197e084c0399194a7971c448c853c78aaa154c65f937b1a492d065a093caa2a30ba499c514f87a6001c8a8914e96834f4c9e3936d17ea329419286c903ba3264642939b19020ed41ef8c890b520f4c0578c7f16362d041858a78a7a74f1c9e5939b27b14f2e9e38c2700522fc29e3d3c727964f4c9eccc81078232729e9d3cb278e4db45fa8ca51932321464083b527a54f5e616937b18814f562898534a7974f2c64e936d19322fd46528c8527aa31e49e8c55527a14f569b68c9917ea3294642937b27a732242a993d189d6144c2d48535249e15e29e5d3cb049e31e29e7c3d30ff14f365f4804d18794f2e9e3936d17ea329464c8c851902309c1d9807319120f4c2ad83990f5e1e8c3fc804d17e14f268a88398a78f4db464c84ef17ea32941a7879722961e7c38387950f4232145f8937f809a144c9bf53c58dea4c1a9e1c03726be2fb29e0c5c523b10d662808358a77f1a0c9b7539b80764e6a9decac7058e2cea9ddc4e104954ee631a854aa76f0354192832726820a0c2e38d3ca76b034c06a8c7b268232329d9c07300ea32dc9bd8cf0a76300bc1a791a100c94ebe9d784f109de32029d7cd0109fa32629d6c76d0e3d4eae06a819701f94ea614a93a1051d4e9e1e98360a74b4d9440753a3805a2ffa9d0c325064e4e7e0718282a73b0454966915ba2b6052a9cdc02f17e14e6628286950bdd4e5e0268066a72b00dc09f92faa727013409f8066a72304fc5f8538f8106092a9c6c7450f3a20c29c5c07301354e269b58736a70f136c1165385805e4e0e3a2879d23554e06109873d0e8a1cfc3d0870522964dfe3fc806507ce14d29bec02d0e7a08529bdc32526f315b4047824aa6ef00b410a53758e8245f42bc5373a4ce14d29b8c5550e714db61188bf4a6c7156c1cc535f805a00ac62f436386c613241fb52698f921e9a8ebc4f124d20852657c6f70e8532b6276861723ad32ae24f80bb039125264a482c5129532a627d8d54994f003c3a24ca5864e31de295805b045930ae00c822c97eb31dc5fa935f19524d8c6568ca5195e0f041d98c2b195601d49b687450e22027c0cc8ca6a6db083c63b4ca5a6be32a463b8ca518560ed4655936d26df13dc109919922b14db69b1936d195932966528c7709ee4d8c656921b0e8245f42be936d8d06329a9b5c74704254da62bc936790324d963a38210a6c731dc9af8ca9077a0ec41df8caf195630ac27b8ca50066486c03a93618e7a1d143a091550e2245f41cc809b07ce15e29afcc7726bb13f48bb535b8e8a1e741a75359a4fe067a9abc14700cd4d5603a93538e8a1c4404f435d8a260d729a8c07d0ab60e6a9a7c07523214d3603a809ea6970c2c1888b22a693084c3a0917d22d11dc616f89ee8e4f1dc4393814aa68f1d0c41585dca68b03f438c8743260d4d0e2e285eea6830c94193933f81de174414153318e5e1d7290cc041243132962aa933119494cf68be8576a677083c996809aa673000c0028243228209ba569cb5f058e2b4a99bc59304be4cd63af8804a41303ec90485dea66701cc04f5331864a15342a9824b011e32aa997c2e90aaa471a996c70d0e814cae0ca80fca653144c0268362a64f08d498bc1db03a24c5c1c2815ea64b00dc07d9323a2c2084a98bc50303b6074498b53218826477298fc51f06f54c760ed81d102bd2fd60168bf4a637084c2ef931990561d0a98bc7b50082055a98ac5c523c54c4e18f86530ff94ad60e781d525694c463b58788a61f1e44402530da61a4c3c5b483e7132d4c3e1f483e31325) (q (ReplayFast.packedGroup 6 0x38ac71483b12812385a2edc3571b46009c27986ed06aa00442d487fb076236840ca867d0bb6205c2bd45db8b6e035441587190f9203dc2ed83f7026a184c30b84091b07113c6cf47fb89e636743fd940b28091fee1e883d306f2366a1abc0270dda0d5c279917b1b2d0d5e27985b706aa0d5c90d87431056177c309854a8ddb0d54020802700220cf46bc8d8d040213ec2db91691b12361c1de83b11b1636143fd86ed280a0f441e983791b051fee2a9850d0a3e1fec6c187b107a650126c3c0411b1a00fc6c3919d1b1619f434f8d5d036e2a128cec0411af200fc01383b3233945a60208d8d1af200fc01391691b160ecc1de919d9b0a01d46ae9422a2d301046c680411af216dc27d8201004e0cf42d4934922d2154c6c283b11b0e19f48ce534989f6131c9a45169a31a45a2a11c4fb26a6084aa10c6170861507e0c99166a83b064c3b8541b8e8e1fbaa0cc19522ce1c64a0bc7430fdd505627593cf24ce084aa09c2e108a1017e02f8096a8230324050540f80ea026a06dc33d01b601c437553afa75e4642380c70100124642a06c4510c06112aa05d155102250262a99168a80f14540258220a80b01d42a98398a807144c026836097eb144c5fa517ba2f6064c416871b22cd500628a92b6a7ff144c29b53fd8b6e035410088370fde04d439e87430f8620ac1fb85df0812184c22753fba36a486a9fcc6bb0d6a4f9e2f68698a59f183c967514780ea154c8a38398a71f00cc0168d68a67309140bf8300a503037413792810425130e99c84c304221cf48a9876127cd4ce613593390ece1d0c1074c3598624e3c61a53eda2861cfa9c7c28b007613f4109873d22a61d849c793d722aa1d245a08c3305324fe413684cb099216c42df8223188a00249f653f99682003400580dd0446311426385c527db478c229839aa71f2d04174938f27cf09ac13484cb001a090a9c7c28b053230ca9bdc32f26471d9431052818ec21cf25f2d35d0ea52c8e00f824a961348d437c87889587079c9404771a64603f22ddc0dd0b7519ee27e803b042516ee2df83f882e31d4c0b8935d19c108fe655880082e31d4c0b8935d187105c63a984c526ba05c20c7c299059d05c6632803719922f9c14682531a0e13dc109873d0e8a1d0c3a091530ec21c6c8be93ed0f060b040698b4106360ba42aa818f04de09a411f82430cf619d42dd82a104b2095c03c88010ee207240f181708aef0504033418f81a62d0418d82e90aaa08fc121826f062a0c5c134857704b2095c03c85bb0b7a1b7c0c782a1229927d6006826e82e30ba43c1831303da1b54199878f0f1207243fe80d900f219440b84771864a03d4188877090531d143ce876989fa00ec1a747658f2220ea3a9c4c51902309c5618c7f18fa31ec3b48c5f0516328427c85b90ea631e49bd938f193a1534414475398fa0a2c65085b909f200f463f86c1064a1ae41748753019a03643b285e1104e1d8413589f5035a1a6c59149f598fe0ba463e8be516820c9454c8b09021e294c12b81e7026a0b8c4fa4765864a1a0464a81ad14a60c44584475385d216e413787650ec21d4c41385e10cfe32748dd83bb19111da69f38c7a8e6f09bc3b48736a7ef1b6c310883b0f220cca4facb41064a0c6c15081c90f1e0b7c4f789f527e71b6c19953e781a64fdc26584c327ce4fcc63f53f798fe034c9fc8c7905d200e4137876927ed4fe69bd938f193a153427a93f2a7ef1e7c8d593e6a76f134c27085eea7230c941938abf158a0c445214cfd8aaa15f2561cc7b16820a646138cfd09ea32749bd8c7915860ba463f4ac3864a0c9c5614cfd98f62d0414c8325064e33f49c88acb15860b2457993b70bd231fc1868af4a76f0b0414751a1869e4684033539198be2d0414c8325064e2b2c4f38ac3021231fc1858a4899fb31ec06980392722484c07d46fd8dfa1e7a646c4c904d9131667e84c51902309c6468ca10512317c9db825318be31fc1268c79193a15549f9c039064a0d3c3cf87990e3a45f407e857d06224fc61878b08991b33f461393e719fa4d0464684c5184e32049f993a127e2317a9fac6eb0e2d4fce9f384e1271e31e42aa9341191a16dc63f88298cfe1784414917d23494fc62db93f1105a178433f8c7ea7e31e741a853e784a632729f2c7490441131667e84c509f23202262ccfd064a0c9c6408ca10b8e0a0c14480cd18be00e427784f509d213145a082030b8e0a1c63f8c99184e327463e937b18f24f9438b83bb191201f4375804b17e14f9607d80fd0286065c64893e5192933f667e84fd09f6342c143828919aa319401b93b7260e1d1438d93e701f533f68bb8cfca7df137426a854a8af30d3c8bf8578a76f03349db53eb858e0b2456553e58d2a18d42f74cfda7ca30e467e8c64a7d3012c09f806099fb094c6838ce1006e4d0467a82130e7a1d143a1874122a61c6c415917d22f6342c1438cd527d2065c67e83b919e24fac9f6c24d196d4fae2aa857d061e46ea9f4c0d501ea4f9e09f8bfea2f716dc8bd53e585124e84270917718724e3c65b82110e8245f46708d0b04a6341c2aa91a4a7c70c342ee53e18aaa15da9efd36b105d274616282c913a14e3e192938ea7bb4df45a053a78096019a9bec21904694dee1928563271d4d6e28a873f229645e28cac7470429343e22a839a987b1cf43a2873f0f42) (ReplayFast.packedGroup 6 0x1882a6cc01f00360302a6bc2730f59535609882bea9a711bca5e54d1809a4ca4a67d43f00c953360e5846ca9970b241618b00a99311ec1888792a98f04ac20354c584e6476aa61c1d3057d530608994688ddf1bc437754bf88de11a40be91d8882317cc20854bda3c646faa5dd203071552e6097822ca96f144c8eb54b588562ebaa45c04d29164f52a59c6a10265360e0168d82a9630d942cf52a3a546052a84bc6830cfe425a338c6710ff952be0c1817b080d52b62038420a95700b49bb804d0df552a609882bca94f10dc32353e5a7ca1cf2a52c02d006635d299ed33d0e81528e0e68422907b079c188883c8fbf1f7c3c5435780660d5c9c554a180660d5c04e53e78d7a1adc9f3549f8eda51a2570cb3915c20b0c508549d97862d341628af0a92b52545e1549b83060c22a47c6db03da523aa4cc7650c49525e08a811315f15256512842f177951dea3b8a08a9271bfc03254918bea044c8a6414d885a0532a47d2d926220cbaa46c6b70d8617ac2a28640a2df00ac6cc4793a3f245bc3c9548ba3a6019288ec6192239522631b8450814317d4312409d8142000c04e548782ee0c12a42d40b0c49520e174905ca8ff1daca3f47c98f920d3aa40c0fd001a027aa3fc8330c41018601680608e6f0cf439b536989ee4da2940c5bf25014e76216939ca573127495c427f89c609fa428c4f510a151be303946e986b131461a547d80665052a3dc07328695076019941ca82300a4a0854618a365182a2bc1e928ad507e018941ea8f300d41a753cf89d64f3aa04c4eb281132ae1918caaa5bb11dc96e5477885e2de2a2dc12d28b51f2e09287caa71f00ec9c7530b8c0e4c2a977c30f25dd4bae33092ea936f122c4db523583ce48d2943c1f9250d48a624492288cbb07ec32e5251891649421a6c33706991fbe10087ee8f271b843c95475a8ea51dc46e830b115951de1868311113151d646488f3061e226aa39c4ef106151c627c834e80bf0cec03a805f0dd551be27284e3227a00941b68422a8db0e8c05e83daa8d7146c28e86caa8d317d4155546782f211b2a32c1f9096d518e02c8376a8c3157427f84e6a8bf122c203545d80aa077aa2dc22505794be6069877080c34be40304c35986a30e2a2cc1ed0295515e23b84ac928f079c0f881ed128d5136214944ca8ab166c27352ad89060e7c95684bb0396073c23786bd07b9514e2e385eea8a31b8c31f544f83d2068292fc1e724bd28de16282c3146d513636c92cca89716e4136544994fe29d41f18a80a88f2dc42158b74a4d703549924771806e1dc2687cd0f14fd1c3e5cd926b17791bb622a86ed0e1d51161e987a9a6ee500c3d48744a72700ac9c95195805a46544075373a6e6084aa21c03704254db601e850926d95106022822ca6934d241c5543f8e0e1eaaa1ec02d00964beaa1dc4f122ed50e601f87b4a86f144c40a5371840a13ac9b84bdb97b62a4239bc0dd0b7e1cdaa1ac199013d50ce23d8bb4a8634a548e44be1809621325edcbdb08ee2f82a17c3d326c150b63b0826aa2f313ac8bc5175830e45d2a15c07509d6502493b9190a85313bc1a754278a2a14d2a12c1f50dc20ccc8b791f8a2d745ac1a7542386b60e2aa0dc04b01924ec2a0cc4f1230d16ee22a85baa82f0ba48dd540b906a1ffa9fdc029019250446c38064a6c3014428c8360a693480c11a52db97822e7c1f18bc4a5a71bcc916c7b12809129e21792d289431284253922d17322ef41f389a6a45b48b41f1926b87ca26a2916c4a7173647c61f4899ea36700b497c93968def1bdc3cd47198e321e6c1a5519d81aa47c22b6c08f0ada0eba8bdc0c912bd45d63378494a2d3288c50b83e31449457615d82bd04ee38ae11384e69c5302ec93540f7a36603da3ebc7d70f2d362606a85b722b9361e3868702865b1b7c1964d83a5f201aa201c0e50805343e542847514f9303e3358183060d20de188830f13dd041e36a8651020d20b627a8578902f016c91647fba5b629a23e5c2d905791f2694a85348e1f01d468746ed89960fe233bc2130bb701d42a99360899f147c1bc409981321bb406a8027099e387c03a8df90326027c07e87190e1d133e04c8da70dda035401383b31c7213dca0e8df886af1c448ba40998dda0d5401385b706ae0ecc1de80990402506427d85b701aa133c3e5882f07ee177c41b8613081204d4216844f1c51133e100941a813303546ce8da100ea065422a83f90f961f1c38987b10fce02641cb83e508fd0d5e37685b701aa0cf41ab850d0bb63694279867707ee1f1c3e487c30f62209c4248da1076236742a99405099e0f4c1018d9b0a56363a33bc5b701aa0d540138011081219dc413882d22aa1c6c8b381951b420ec43fd4677881213cc1aa80270022212433b8da10e2e0ec48aa87fb9b3a50141e883d306ee366a33bc4090bbe03ec309842d026a360a2edc50d0b6e03541aa8027067a080427d85db27fa486c9fd873d0e8a1d0c3e187390e3620ac1fb83f90a9e154c2a89167109217842ef849d104219dc21685f30f0e303c40045db89f608041aa80270bb6505a1abc6ed06aa009c1ab8da509f6176c3a182128bb716dc06a882b0e321f242ef80fb07ee184c21681350812113c71643578dda16dc06a8355004e13cc1ab85db27fa486c9fd873d0e861d043e1882b22fa0fdc42485df085a)))) (q (q (ReplayFast.packedGroup 6 0x2154af6c1d907bd104608a842d082157ae21a8365071d464e8c99568abd3180c211406b86222b0a034c06b000201a2af3c03f2bcb140c3da55e3821a02ac0db45618ac20ebaaf0c5270d95577ea35854aabbb0f2c1e395db8a0e1ed2aecc443096d575e37384450971575626887b4aba702bc24795ceaba307c419855cf821206da99ac49f0646166499a8262ab9b04940ab5161806e084c8b080f4ab9756f41ec55c98b8a1002ae3c4dd0a95571628f854aab87123ca3255c18b8e0a0aadfc3752b7b0dec02a83dca933526419955bb8b1a1a7a311c78d0f121db43bd8623055556e616c9240ab6f197c4d255b183f61114935c6e7097903fe27e926a81f303fc00280f8994f08040258b45994e083a586c1d303b2024228dc51b27712c1e1a095b094bf297c583830f16892a461868a90951f2a3c58655b5971a2cdc1888a6ca7d300ac9f455a7848a569aad1c5672b45564627e9590ab1706b4ac555738ae255ca5aec6d916b9554e0f5955296b31b5c5ac54e98c1253a2a60c2c7298156ce01794708d47182435154878cca521aa54c60f29514c2e095930a936f199c4db405f8052017a206c49b08194cde1919336ab63148c27355af8db212b299dc0332675557e253955f177d56b65ba8b7908522dc2ad5d0a326ba3e52a5ac51b0b3d4c66a5a8bbc8bc7084498c85e2ab532a6454e830b1481569e0bf8306ab435684ab454b5a96a2892ad2c2730c59568e292859eab4346b4ab2559f8bd211429b1c07d26c556761749280a7eb01cc10293f48deb1bd4107559b89f23f2aaccc04b009a3d22acbc51522f1565614a9567051d564e2789122ab2313d42778fc8ab1f13c427b84fd21f137362db85b91b995636212844cab1700f4a9b55898b6e1782ac3c18323b556162288449024e1092ab6c30b2ad951462f49450ab07012cac0c4f710993b6676c813f1f0555fe1ea9172aafb3c9409f9076aaf744e40af4e69809a012c7344ffb809a012c7fd45dd8b6e1772aa6c5d12a994cee039933aaaf300dc6c0557789ee084aabac807279d55ce27a8160aae337dc8688f9b21524936017924d28e555be2f6850aaadb059c56154db889246e2564c2c71591292e16394da937b26f4525552b83da0b24ab4551984660a3257fcb4f2a3227ea111c6db04460cca4dec2c9137928de504952b16f122460fa81ed112127ae51b8aff059227aaab5c4f106ad55a636f83329703108c5c042a98bea0aa2ab3c0e3021d559636f85aeaac7050478055618bd21902aafcbb10856289aaaec51523ad556e36f85af235a473a50fd5370ba5129e2538a1f14454576169950122b938ae1699501026252a4a748e2aaab30e2ca98839096570d0419f8388951f2a3c186831114a92a3e595830b151d1a2632981670d1148f6328816908f2116a344d23d0d11292e52582c3139952c6141829295ff28dc57f4b2f965e0c341888a58965f2a4c1858b2e9323148ca58497d92b226424adc1d303b2024489c46c78d921b1c2b3824b2a76021c0ef4623837e0bda111c7650c450146028822292b325644ad830f12f9555e8f684e696bb1b6c5ae4959861a0c444ac55558eca4b324abc58d12ad554e0f681e312b555463288b0aaa9f043c146552f8b12139a908c6c90d8e54bc908822ca53f10f494f554d81de101aaa5c10923bd54760848294a9471af4361925b84e65474182496fa94612f24abc6bd0d6e496a4a4c95712920b24163896e92af263c4ab82c312f155264dd831113bd551e1b9805caa8b07e425e49758be625d2a3bd47716e9550e1b4805caa830fa44ce54df8d7a1b0ca6f49bd93820b144de49e193de0b144f04b5d8d9e2d723f9c47b0fe554fe1399338aa7b179c13b828eaa77022ca94464988a21922a9cc6db065d2c365318b0d061e2d72a9bc0e5021d54d61868a50aa67104c1c5553186ca11325acc6d90db62d62a65c9ed058a2802569d4cb15a51bee01686fb041d54be02b952095f317cc2fa8af8aa5b516c96f5509893a5422a95c42d16e154a62b3824aaa4f1404a7f51c58a0653fa5b0c01d00320044112913b00b92c3e5b08a65061e2c3a5c0cb8123892b6e08a811315b55496a2d827e8c4f53c4313552389ea4ec2a90c6c90d7a1b1c35b952080ff020403f81deaa4347841165513a272544c01251e582120b7c8f24a1f8852287aa8fc27323b654760e982baaa37007c0875519885e2d2aa4dc20b041a23aca4d88c88fa31f443c7515b8be604548ad8624aa2f1af435b869907861a6aa43c27b290d545616f815caa27040c0ab46a385aa1a8aa88c3fb0ba5543e0b18308aa1b1374270859ea9b7044c2fa94daaa170734210549fa93e1c7aa84c5f326251cde1038736aa0f0d9420e550582ee540e1398304aa03082410682b890834c4c329830f10821a1aa7fc51b0a9553f601686fb26ed51562ce9454a9f709ec18254f985c2179497954f7807a043aa7ac6b70d860b842f28640a9e7108420e812f06f153c61a28341083953be10683450ba2139aa76c5490c8d53ae0238064a9d309dc15d40a1858a0282351c2772481189e89e84228c47189c3518622a9cf1adc36185eb05c61902a72c0c103bd538e0f4895aa9c3122423754c78846531c20e54df88e2074c21254dd8ca205a4343923da47a067a3f9c7f326111dc606a8770a91b0b84a4654dba2b6) (ReplayFast.packedGroup 6 0x141c64f84e90fb630a46a147db8f7a1f6c3a391a9183d30a624f849b093230a45ba8b73255a2d92614c507193e13a41bf8c1f1a3200b41ae87aba6d61eaa60dc01b021d2fce24d849908fd1ef624e849928410fce283849f09320fcc64f8c290b520fac3db87bd22aa1fa41cb8c8b0762328c64b43f38a0e0fcc62c85a9093e12641f587c10e8e4ddc5f543f38a0e0fcc24f849928321d143df83ed0863032460f43f3893e12642d483f307d50eee12885030776315428185071936354c90d8503093e12643a287bf08620fb222fc49b0932122c2478b828863032460d43bb84a2140c2838d5309d2308c1df83b51a92349c33e962722aa20448ac425184a20eec63a8c8309fe340c24f849908be50621ddc3bb04a2308c684843117e620441dc8cf30aa646946714bf3a2aa589c1dc8cf28863094468484311875117e5f987448863320c218845e98cf186c98d445f893e12641f683f38f821d1c90d43bb84a2308c67f83bb1a060fcc22f8c3a97e71efc21883ec88bf13fc684849f093210c422f83ec8863032460043f384a230041288c230776340c27f8d09190613a40168cff0cfa093465c82170aaa488a1ddc251184633fc24d849d09320eec67d861708622fcc3ec43bb99fe126c24e8499077633dc2db83f30f8e2fce3f3847d0d02338a1ddccff1926135424f849d07760d746778413190e10021ddcbf31a120eec61d849b09321e9c3f4847f032a319a649c3c719fe2fcc1298d0898cf319c26a932119de320c1ae87ab0e8e094ca0c8c3a98eb094c61d4bf3893e12642d483eb08bf1ef43f48ca284a3308c26a84e904a2117c5f987d706921e5463a87c31a3531d63ca87970f421ee41ae8c751a7634646a184130802323e24f849d078a321e1cf8b9498eb127c24c962297e713a41a487950f3e1e848aa874706ba2fcc1cb867b04a630a25f9c49b09322fcc6438d130ed21e6c3f4847d0d0233925f9c4e90fae31d46498cc117e6323c01d8d5704a6311a647cc8f1a3646041a44cc184a6312a649d35d191531d627487d7012600d46ab834f0f3e1d1c63a8c9317e60f1a649d419191d31d6a0c8c9297e7104c26a84d10802476400d839f06f9117e1288c2309aa13a46868bf3006a1f5c6ab834f0f2a1e848aa835d072e323c6438c8b1926117c209840097e7343461483c304a214bc28547d7893a126430b83490fae10c21cbc49f093634ba128cc2309aa094427f8d370f2a1e7c66091550e8e0e5c60f8bf32c4e00ec63a8c09181a117c8f187ef17dd0e5e23987970f721e548aa849f09320e5cb1383ed0192343461483b9191534362749176872f127c24d8d0d2c2e032462c8d4d072e01f4661c24d198534de2748831183e2fcc01d91aa99831e6c3f48cc119464d7464b4cc1a6ba3432128c4e9183609446a4883119be1e6c06487e918aa328c1298d5284a313a40178d571a6e0e1c24f849b08be349c418879522aa589c1cb8d5300ea01f462a825119810e1e24f849b093a12645b98b9717562ed41b28435070d34366868c9a9aaf0d3c8c08d1a9a9b353462c83b91a55346e24d849d0b6e0fca686c4ff193d337e24f849907da57f41a44ca3893612646514cb18036476263ac49b093a16dc63a91aa994719f423e4c75a3020fca62ec0c92c19308e611962119be346c63a8c5d1aae328c9e2813f0056019c025823119613176b108cdf1a3631d409f96191a1a586c3e087070e8e01a40648c5d0782356c65184eb28855886b109624ac4f127c24d8553072958961198d571846586eb0c8d0d093e12641f583ed0b52586ab10d621045e32c2b10c2331aae1efc40687c10e0e346c63a8c2300565864686804b0a2a01948bc961b8192586ab0ec7070f810d7624f849d06b953362098b709a5f01d41cb4d1bac323434a668d2f2c3a1edc24f849907da346c6ad96191a1a0f0461180c918b9346eb0c8d0d2c42355c28194cd1a5e010424f849b093a154c1ca87af0f46346c3da5621ac323434a668d2f2c3a1edc24f84992c42356cb11c5a907d55886b0c8d0d299a34bcb0e87b7093e12641e08c5d07da0324611561d893e126c8aa8395072e154c03a961b9ab60f0462e54cdac3234341d8961b093e1264b0e839f299a2e62aabc33f06a6555aa66cd5b2c32343402094cd2432355c2d4849f1735533625a960728ca12dc359953729995876b0c8d0d0082126c24e961f2c3a12d4b039465096e1ad4a9b81cd08422eaab0ed61b1ab6586468692191aae16a4b0f849b093a2f2cb0d8d5b2c32343490c8d570b5210d4b0e561f893612645da561d89362e1268dc3811846346c026835eac3758641d98d0cac334d746515617893e12643b495fd07d958568a98079048605ac375426d8b7e09b2b09c61d0a75584624995baac1f154c1cd560d80520192a16c43f2bd1130e14c820f09861cf4265942ca93f034406780d3293d582e9bc83dcac130c9c30286caac07016cb01560783f612dab02c6b707bd44a6894822cac0714ac1bc56018c16108a98dc4fb263517262e685c90d9557fe30386cb0b9a1092afec7bb0f3155562e185c10d9546260f886db2aaa0cca66cc0bb2311335e66c8cd703bd57ee27f854aabf318042ff84e6abef1a64a97c5832a5d0b7609281fb0c0a480416e815b05124bcaafac5f3085a1892af9c2dd247157c630195ef86ca)) (q (ReplayFast.packedGroup 6 0x126c24e8b53059228aa627c5c30b8a519a621c1830f4e10146214c4ba54a4702623c183188719ac1824c3f908e1e441984c3b807e0d9c3da4c3783a212ea614c49b093a2df242ac60308762152611c3330eca187a60fc6bb083611fa26cc4d909ca17ba60bc5090f6a005c2734bfd8a0217ba567c2c9166923fe2ce837107bd1f1e0d2810e8c4b14042a543bb858e2b3a1a4d5550b8a17040ed842084a30d241dd862504a20fee24184b484a32ff41a483bb0c4a094424f86b50d6653c43e38c17183e12dc0e581cd08de11b48f683fb11fe0e942734c1f8776120c1a44c178f8e304e24f8b64981b1adc35a95ee89bf137426f837118012ff624f849d172a1f1e1dd92ad06931f1c1a4849d0932303460987c70c4a127424c8bfc98271f1c1dd862504a2127424c834518261f1c1a4849d09323032609cbad07f6244c6004bfd97fa2eb2606c365175930261b2929f0d860f620bec17d00492e1624f8b9894430b8c0ae445f874a12242c083c48693127c24c8b69077618941a482510d5e06f43528499170a0d1451083fb11f2515460083710fb6139c1d583dd1546075423789971712117c9148b372b6a556cae885710f1215bc3ab9258980351541ec83df07560764b0084e6970b127424c8bad077618945fe8b850d861af41ea92ff08412e165c283bb03b244da5c2c62517fa0dc41a083bb04a2126421086bb0c0e11fc1ee83ab11f2139a23fc1d507ae11c21ddc625093e126c24e849907762e145e48ba308fe2ff620f841d03b21b0c1ef4b85893a126c5c28baa97e749ac301950a970b2e1431283bb083a126c496836516e52e16312849f09361ad436184bd039e2e141ee8b96970b18941dd86b5097a073420f83410c16181c1288b84865f49fc1974b85893624b44868b8497df1b9424684b487770e5c31283bb0f7a127c24d8bef06ca2e5a5f7c49f09362fbc0e681cf08461b0c1ef8b9697df12f435a86b7084657b44964beb86ce16741ef492d893e126c5cb43bb8932126c5c1862504a2126424d849f17460eec24e8bc9125a0d14a368beb227a0d541c44bebac022154361860707b22e161d084e696ff0f641ed86c316d707642124a21893a12645bf481387b20f6c35e929a8f4f060c922462584a218943d3881314422bee24c8b749443127c24d84991732244c5da891506ca1fa4a6f83fb28a9204e3d3880d893a12645d647a7893e12743d3880d255a2e52406c7a7072d1fa61ec83dd08260dc40ea87db08e11f9ea6f83d88fb7198c33384e68f4f0d242138435087210dc5bc86ad037a1a9450487a716651f6627d86812b11189624f849d0fb2321c31247d98c4a0e7c24f87c7086a2d923e3c49f09322e62312c349072e1f1c3128439084e1ab424d81bd0d4a2ee45108b490f4f0b24a4c4625893612643e38bd7072e109c1a487a7087a28bc24c849b17aa2d5435681bd0d4a0b2431287652ad11f5e02087b48f8f12641cb843b093610dc5c147c5a4d20d7a3dec49b16e51ecea7f854b0a3e0f7a3d3c49b09322e0a23fc3bb170511f616387ad15f510c600b8023021d0e76009951a870f147430384e686bb0324426434998460d242d484ed093e12641f587b90f7e204c406919e8693308c1ce838709da34243eb8d43093a12641a487950f421f0c1ae8d1b1a3234ec2098397191e120c5d64397893612745d5438784a60e741c3839718462fac3ed8c22870f0e1c61184ed06921e5c3dc83b70f8a126461184ed06921e6c3f4849b08fa1a0461b84ed19be03245fe438798460e7421883b70a5e127c24e8c3b19fe11fc6778c01183e1edc3e18d1b19ee104c643838688ff126c24c835d0f4e1fa43d9847e88630e7461182530f7a13b421887d7072f30ec67983970f5e1ee460f8c008f7b0e7461184ed0f7a33ec6258cdf0192304a3dec3b7073a308c27687d70f7a30ec67f87d90fce2fcc3d9c19919c510c667d8c4b16d634821cec431073a0f041de83b30f66312c69083970f5e1ee460f8c128f8b313c60f8c168f67094461187b31a361f143e387b90f622e1460f839718111ece24e87b3188e310c61f835d0f4a1ec45c247b3893a1ecc1cb8d1d1812307c3db87a12652310c68847b38f661ebc3f487b9183e303460b849b093a126423f8187032a2fbc02095370f6a2e9c21e8bac983f127c24c8c28873b0e7462c84311a86308c24f849d0932307c06483ed0f6e1e843e193291a36346469d8c4386fe53321cec4311a86094424e803f073a1ebc3d187b5183e0dfc9948d188863310c611849f09321ef43ea87d922aa1eec1f6843118b20e761da8d2b073a330a621c3c10766308c24f84990f7a1f543ec91550f760fb45c28397019230225c2cb851885315637384b4985f0c449294c2981920fb25f5c25309da2dac614883117d530a63ca9155170b0e741278c2e96d700d48b583968fb7094c62184ed006a0d3c3cf87472832322a1f9c0330fc50e7624f849b00fa156c1ce43bb893e126c24e849917920d945d1425184a2308c1dd83f30fb62e145b54c058f721eba5c2c5a9093e12641da83eb0f6e1f048aa87472c4e4ddc6454b6b84a2308c1dd8c050776308c21382510fb616a41f9849f093612641a983bf076a2dac5c48b85255212d2602c7db0b5230141ae87a12ae9301624f849b0932304c602837f16d62e249568b848fb7) (q (ReplayFast.packedGroup 6 0x1c441cd809f08a60c3c98a92811a61087e3b082030b72034c39c86eb043e512a5e6d35d19212f2e2529270979349b41414bad8b6e03549044b9595a628e25c2c1d306092b0e36a816908f22b0a5c1c66529f52dae02584ef27612cd63028646863713dc18d4b258f5a113a57dc1ed251909b606e826c93df13c410848018a7e151427346798d760c1233bcc35184d1586a5981de8ab3082c12a4557878e15841e744c1aa9a4c54147432989de566a04bc03304264cb404b431b806619da166cbb3085a28a214ed0b107a642e2135c4db09a6152a120c605057508f613a82b6844349f40d741918886057206dcce119022d0419280db196e4de4127824d19e2341c61c855309ee486c9d98033244a1d14337867f0e22342c5aa809f18ca061c187828b05124e4457d8cd481b732045a08325064e036c1748cc9267e131467a93b300660cf40c88d0b0512319406a8b6a832308dc06d82e9199213140498255190200cc1938325267e33d45a084fb0fc616dc39e87450e861d2438d882b0eee507c63282852742335426e8b3519f2064411086130c323404afd838317fe33b428c92b684434f8c16641919902036c1748cc9098a0c9c192933f19ea00cc3f18b410e7a1d248a985b709f60cf49d9820303221ce410e824083232d04263823b0442012c5ff40db99020c94193826b19924cfc2628cf50066036c14284c118ca1d1438d941e81b70c9c192826b19924cfc67a833d1902131401993b31682080c5f3831b19aa083c39e87450e86454c3888783047a090c12c8257098e15642ab821b053e0a7400780db019a0a0c2e38d0b13de06440e48801065219e418a49ef862e025c189867903e245322abcc81098a00cc5a0820f0e7a1d2495b8bfe84d709ac64093a30983083c640426b99022d0439e8761098209ac66a44c18532130c002826884d71cf42ab84c104d5155e3b09153238e090c0b8800d05162c94137426b8e7a1d848a98b41098e132c2ab85590aaa09bc135800d022e034c06c82a3047a319412b828b1a16341c1298c390e7e452c3a1878319022f9c5a08325063608cc16f82e11a022ffc29a8b8306260c5458889ef032219e4a484b838dbe20040e481ed28792df68a9873d24352dae6538bfe96ab00c40c9809e96a713dc9ba921a966b0a249d08d0b0b62319a592c5b91a152bee14c8cc895ef07b40f88952959f081403986ea950f18d4ac24a2f81920d5a4f4d299106124b627d93df2b11203606a85b707f1121e278937724ce4ffa23fd3e504250fee0bc81f9090e06ca128c603083906f6128847f037a127c24e83fb1019244e05783ce901b06f460947e98a3e0dd21fdc4351729094623f825107f61fa424186ad8f7a142425b84b503961b9c9a186ac8fd306f449647e78b8a46fa1fdc1bd093e126c5cb81bd04a2127c1fd850107222d921fdc1bd093e12741fd8b9504a217042e285c308fe10840e9848308d90fee23f83fb0f7b1b9424284b487f7094423f85ef0dce0fea356c46d0d6612d2354c4850945125e24492ae82fb06040be447f893206f45c243ab987e1a121cbc3ab08fd06f60de84970d5230341cb8afa8d530e5c40641bd872e06f424b86b70d66127424c839f07b211fc2098bac88fb14242f74397a55a06f624b847d0dca06f416087bd0c260e5c35a8251093617bc35687e90fce10d435447e998b2110c61446ad84a21404284849708fa06f43de839709361ab41c88c288d5b0b0435a87e7181a1aa65678a0c8d4b1eb4aa6916288fb126424d84970f7a06f45c1849b093212745e482c10d6e1ad41b2929f09be28bcaa6847c837b1ef424b82510baa1ab424d81bd0d4a127424c86a917922e0c60684270c4220ec3c8833316a91aa624d849d13d22df43de849d092e126c4f48bcb16a6244c3728613072e09442ea87e9084e1aa42f782870a0a33723f4c2510fd21424280839093d31ef412885d50d5a126c35289e9084e10d4310883b0f222cd40de86a5066527a624b849b181a2dca489c2510baa1ab40de86a50b52308a3f4c4970dca1ef430983970bde09423f3c439024e07eca5e815a8f7b125c3de849b093a12645e486e717991ef63de84970d6e094424d849917ae18ccaf88b828f7b125c24d86e70f7a30345c347bd892e1b9c24d8435170d0eee1dd82c9058a27a21ddc3bb13f91aa635a86ad093606f4352849d179e2d4c5e687e726f6127424d8b5305821fa462c43978d521ef41cb47e9858a490457b47e789361274188830d150e44b459247bd892e1aa412885c50d6e1ad426f83650f791aa624b86b30d6e09442e2839f08ff0f6423f83dc89bf2dac1ef449784a2126463a8c87092e171426f8c8b16fd137e63a849b09320e7c5da4497990e31d424c8c930fce125c48984df28aa0e7c3f444df893231d46478c93177a0e7c12885050a1211cc2ea86a9038606f424c848b09120f2453f8bc10126312c1878b1f049a303a24bcc8718ea094424c84970a1214049428b74892f321c64987e718ea125c24c891309bd1f9e1a2834306821f9a26fd45509be30043ed84e707560f740ee8c1f0d95324e63a961e991f31d424d8499176a321c63a8499073e204c645c36516e9321e63a880c99074c1c01b80d3236931d663a8c87086a320a643c4bd039a073c90e8c8389364ab45b94c75893612749568baa98b3) (ReplayFast.packedGroup 6 0x834463828d0212225a48dc20d04120b6c67f49158f624d8a448c89111da07bc444490f8be61ff2483c5bf22a24a0244bc8b50622225a480c20d0412082c18183010d76530a47bc57111cf024c12a48d1824e50b245dc2f305420a8c8a648b1914e0c2c46b48ab90d621a41858862865b55948d6832c914307c4ab4488f891e44c2354d1d90d51223624183ae91030c34ae8468788f21a1a43ac20d041633e22acc58d015e1562184c18306112106106820b0c59200e2fa81130e461db441a814b2982188407992e28fe313f45f047938826205a3bfc42b1a4d1dd631586330d951d7e28a84f10a6d03de01c80f7069d1cc66e68dd70b7e389a327c1e903ce07944c64309841a082c33583088683079c0f2886a867f07b48c9945885bb111416e406b91ee0d0419f806b0a920e2a326c6e32ac117663ba873e89c71b9c22094ec868b0c740b48b088687181415e43358da612b2035c06b197908fe01791a080d724cc03541c78c9e193439d406b997a24840de85d9114223dc1a28343038e23443d3890f02d211e4328806b0d9e220419a888f1982078c271890111620c8c11f44e383c633041a0834307b622c405883230fe1135e35d869a838f135c2ec81c689af135c0e3c1c71141135e48a875f19861cc40358d0b121e11d426b84e28ebf11cc03587311a16135c48a84e39176239c18682c50f25135e1a08345259e138c26b893b0bde347c2268cee8e6324ec49045d9867e0d0c48341c79276071c490433588862caa0e3c18706860d140e3847319c211e448792b3063f11a410fc1cb0d6612ea0e3c1c703ce239a0e3c925038e2234480888100d61b3c458830f0ca6059c18f833f0686166440288030e62206c0d088ab1999071e4928881061e01ac367865302ce0c7c19a88b110ea246c0f280b30b261fc40e3880510821cc43af877f0bb2068468d91af04c64bbc0398031019e08ec10f9300924b220403586cf0ca6059c18f81e3198222c424f89010fe202cc43a47f19a160d041a183450fe224549568b7f07b224942c7914c893f127c11f46ef8dde019a4a0c1ed2ad124ee4998cbc910301ac1a08345110124ce19f8343091a3392485c6c3084922062f985f5121501ae035893b12820fa444048ab8ae2024c1e4406b9a5e22ac2418933091a25143288473067e0d0c44081e500d60f242b88c2f11cd01ae69788ab090624cc0b4848d128a3474239809300d6239a697c33f06860f1412983c69a571b64a2b4d27822a5162690c2730519347e16f951c9a3b1b443678940924b127424d89249a370c3c8fd423f8b3208fa68cc0af036d344e37384b895870c445614cfb8b7e33ea688c1d302b534361728a589a17109c6774d0983f63422455c48f1155342637284bc9a0f4d64ae8440d863a10343c792349a07079c0b4819e8d0f194436a86869a0301d42ad82428efb1df49774cff8c0a0ae23b1c29904da1d8c8a1805099f70374174826f228246ea67cc177060133de100803300ea45b267ac20109ee154c9c44cf3805a33c627b93d8970b09cc15c82b70d762e12677cb2b11ed33b611682348a331aec359864280a314640284ce78d761a62672c58d0789241e24780af078d240e225940d084922361a083450932127424f8907111a240c21c8cde99c71b5c9664ce1914211ec48a4cdf824e107a66ec273051d335e0fd95d699ab11045f74ccd861e4c22664c1fb0975330e0bc92b299830d041a28113022a242a65ec875122a0fa448d490b91764b3c485417382e604140d94bcf8c661ba2233c6cb08ce2f3a65cc3b707b932de2f58644995f15742af86ca965b01fca724b0f8b1616142734a9195022d345de94c91789295e5878a9114ae0c445964a9186162a42651c1ad28c9327e24484a299371b9caa2412b825631d264bc5c5080d324e36186b70c8d0eb605e83ac9923563cac88fa509d63e8a647cfbf0c323f0a645d11d2235321e01a929899030df426d83ae98eb180c2104c6d83f612f2633d4530519319601c834e98b30d041b5812b08420ffc2734c4b89de14543e44c499f0e185c7c54c3f81460e7261cc18b01a203f24fac2e913ea090a1d6c3ad07b930d60938603087e1082614d21301f1308e30794d4983f50c4a394c13848e19a41844c11828e4e5a600c04b26ad2ffe295822f0f5a08b25f3c30526f12f3e2e484068f8b50fc9cb43f5809a102c3e283f4979b0b541464a59888e057252ac1fb024a0b640af4a4f8c0a57ca521c113275a53023f1c30b23a11d462be87512375130e2618ccd268234c43f18d3f19ce290c6368289192235143ec84fb26ca20ba521cc91098633349a08d310fc634fc673819701aa00dc9a247e3979a036c1df8c4919220ef41d88d410636347a261cc91179e130c5e680db077a0efc12a44c3898634fc0e886b90972339c5e78cbd05d209945a0832503ae0c9c6368293051a06cc0cb85d50582293c5218a55054607d437082e106664c8c52c44c3898600b460844c39a7e07446738bcf197a0ba45a081db03ba075c2618cd7051635142dc87e309f61a046574bcf979e00cc1268c48979f0c949bc8d1f049e35042a98bce97af01d4a1a4bcf99ce13dc9df82131a7e1d143a0871122fa2f3c8d28d44979f13dc5e680db077e312403a8b55179e31b25becb7d265d2f3e03a85532436489439e874522aa))))) (q (q (q (ReplayFast.packedGroup 6 0x18b446b8167115e163412a809310f602cc176878f2ba20cac36d82c119fe24e2176c16b115e0c8c10682090e5e07240d0811105d902e6106820b02d618b405c816306122264431816f07ca2294914889c8613058c106820b02d618b40b3816910d223541f29229119906ee4648167113502e64578309016621ac45783090166218c457816d061246dc3c7872f04ae02dc05c80b3037608247a2820d1fa605ac33781ff0416163412a8fed0126155427b819b10ae15f4069803722fa1bca184c16b0b1a246c24c820d0412308c0b588af0646082c12a8093061211cc93c869f057e0ae43e585d502220b0444886f90f1220cc8db88e9289a23c2184c49f061212641068209184622bc19181e903421be439681110f160adc8db82d911d20454444449f8e561e24a2791b711350bb615f847324f105b6176816d11da229c457887b126e46bc8c587e282db0bb40b6834190d60fa4477416d82da0c2643183e9115105b60b588af041a0824105830b02ce3f3c80291b70f121d5c3bd82f90d4e196432b865504c202cc05c80b710ae21e40b6900705321634244886724f20ae2176c20d041605ac31688d7055b21a41f488d884e30a348fb810e82db082c7ac820d200a08247e781ff046640646db851509e200b439a873b001e450c13392b682d7083410582ed058208cc0b588f31286220c36f81f1066606f41f383e911fa242449e95eb02da237418183011202192c0b188ad118d05b60b582ed0466250c44188f3115e164c36f81f107ce24241f4893d11fa57ac49592ad126a06f4059832302de196495582ad05b2231a0b5c2ed061205ac0f881ed05be21820b5c20d041605ac32586510ca60c0c46a88d910d20f9c1f488cd255a235a0b5c2ed05be0c2436a82ed05820ccc3c48233115e05ac0b682710682164c156c8af01660b04199878f06460ab40de83e705b6072444288b71172044408a885511790d0616988c2855b22bc05987890f1e0c8c1068209037a0f9c1f487fd039217c408882bf118a22dc45c88c10be657ac45e4271915e0834104887d10ce164c6118901123621dc434950910fd05b618486d505da0b04199816b0f1a1e3c11988af02da09c44308113195621bc170887f100621b4216842f10ee57ac43d427186661e244578323037a0a9c3fe41c3837a07220b6c8af06461abc2c9887d112602cc08981c882d71e343b6830905da0b04457820d041606fc0b1830103861aac2c988d910ba0c340b5816d05a6230c15682591eb224846db41c3841a082c0b18301038607043c4875706121b541768233115e0c8c13182610ffa145c1a0849f0bfa17cc2fb887504e21d2c1788dc7256e4fb442f474b9166246c46d4271841a365c7b492b70e9609c243ac30d05a622ca138c2f101b209c242fc02d041d127e3c48757038222bc130820d0416058c180887711a6127c49443418f121d5c0e088af04c201e4131820d0416058c180834110ae21a4186816b05e23da44908dc6868308341048c230f121d5c0e088af04c60c8c36a81c30ffa145c105816306020d0446188d90bea0a8c1868f691b8e4104342c02d23ad0d063c48757038222bc130820d0416058c18083e707d20d0424f88cb2bd6233224fc30d05e2371c82080c90b5239e41299042868308341048c230416058c18088f9120a235c4608365061a0bc42fa903b1ed2371c243904086130834105886b11de0c240b183011192059c0b7889b11d602bc94388f686130bb41a088ef0da222bc2c9886b01660c24191820d0412127c45a8c2312360b6447488f1111212742f981152299127e176834111de1b44457859310d602cc184823306460b7c170888911e2044c2fa9491093e126424e88e311da23a4af588de868321ac0f582df11110c2632586510ca6526a176c8af06460834011820b002e0a3414782ed0d0a23cc43588ef119202cc2c986d106120c0c180890110ea23ac98a864b02c622d444d849b06824aac474810f186a1362342c2ed041a0a3c457868510be233c2c986df041a082ca3a830102c60c0c325828f051a0c2498a8901115e0c8c0118017021e136444b8c35112a228c0f38311110624ac05992aa914722bc1918863114602cc0f892aa919f22a41888942915b1e2445783230b261b7c3fe82a70bfa21da153c7890eae1e3c19180b303e220fc15381c8912b127424d892290bf082443a84d9046a1524465468585da1a1443a88ce8d0b0bb4106828f0baa247c342878b1036227c34388cf06122432342c6d52ba248d443142ed841a0a34079828f115e0824105868511e6250c44185930dbe07c417695d10f1e1cbc42f88ad02ce066c04982550ae2556c297823490bf22bc3428883128623cc36f820d051a0a3c17695d10f121d5c8d782390b2602cc131878d0e4607c442f80f30412042444a84d919fe231c08982c320663de40a4826712410bb647981f1115e02cc1738323041a0824a3a8109112a136467f88c702260b0c95d956905d20bb43c78cc7039123de1f488ec908f07e424789248d0b2394106828f0baa0a3407986d5061a23dc34288470f225744198886303da04244304685841a0a34079828f0baa23dc18686d50ca6082c342857104aa02bc44f49258dce12ea47bc30d0daa194c10581e7246a059c3c7878b0e5e206c0cd88f70d0924860168ca6912f) (ReplayFast.packedGroup 6 0x217e36186b70b3a166c3ea864290bb54d452e4837906e26fc18689c08fab17ac2f28498886727542178ab486c7102c0a080d508661f543d087c306c5216e09f8bac90b303541fb4857981e0a0a41cc6030c8520ce1cf83ca902b1b9c1ee83d9039e12f4220843706f5200624683ca8fe7034c29c454380b2517229ec5430a7a12620c1c1830cd6540a3edc1830cd64bd420283048f7b07dc8f381ae8e9702fc012473b85aa4a2239ac6ef048e4fe424c40fb8152028c24f40018002002c07d472d80ba009229dc6c30d6e190229cc201168912fe29d84bf0a7115de01585768e2b148caf0406b80d62c3a377c06b2a5d1bae03588008d5f01ac60b46ab80d657da354c06b0fb50e1e035838682fb01ac0be422180d60882344c06b24f91a1e03595f88cb701ac923465980d655ea32bc06b12b51956035915c8c4301ac71545ff80d62d822fcc06b2a5917de03595128ab301aca2a451b80d6518228bc06b25bd0406035810089cf01ac32d44a580d644ea251c06b2271127e035913c804b01ac012449980d6139a22bc1fb2bb1099e13386ea875b083410482d523ed0d262368556843b07a410e434183e20cca194c6d511010c26188868685eb016c5ff42f3894a0d22178c5010a350bb621d95f0837713940dd416b89ca05aa15fc44314a90ab632f94e0854f13f419442a589e2510a11ec1f515ed04a6094823c84ff10dc5f942718b360eb212dc4fb27f908ee1878688843b1b4c3f9421b88f253720ddc6092a4905b619092b882d7182413f41198a4a4842065c0bf2a8502e62ff94f881430b0ca4740618db6028200bc0170ab205aa011c2e1051d005e44f8871115e032c05c81e5016605ac030820d041618b41918209002e308c0b6802311b224a40b3849d02321be43c481ba823308341048c23023224a2011c20d0412308c45781e5016605ac105862d0646139401185930dbe473c3c481bd0eae46bc41f821b0df2058c0b386a911a9086e4578593041a082461182970646044415b82bf0be21ff410d820d05e63da411990411b8e50049f6937684370834105816b0c5a23544698485022a221c8f488ca82db08341048017184622bc06580b903ca02cc0b580610dca082c3168323093605a40b685930dbe473c3c787890392044415f85f10ffa19644698115110e465c465416d915e02cc106820902da06eeae8832b0db60b0467f893e82db08341048c231252126c45783230f1e072408cc111022a0adc16c8892802f22bc06580b903ca02cc030820d041605ac31683230412046400b849b02d205b446c88c3127e196436d82c50bea57443c786230392044c150821c82db05a424d8453115e0794059820d041605ac316832309ca008c2c986df239e1e3c3c481c90eae20fc0b681bb11660a9c15087fd207e115c203903c837722bc2c991cf0f121d5c41f91af0ef61b7c24d80b302d61b941918659211a1ff445d88c50be622f425a8435116d05b6246816a802f046406580b900c205ac0b681bd091a22bc0f280b9239e1e2436f859302d601843728323002e24c445f85f50ffa192c974401783ca02e48e7878d0dbe05ac03086e509ca083401180170f7a12ec21381cb03f6128ca9b91d9051a10d416088b711f6200c445416d82d61b94461893f125e1b6c16285f50cbe1214ae8869b0f1a175441a8621084e1ef208cc21b00c205ac08c848d0d3d04662f4816a822f1b9493040cb8172079445780b302d60184372820d041618b40dd88ef0196024c129848d0d3e1a7493c85d50c96197c475849b022e22d408c85e911e10466475849b115e164c19184e500461b5c2fa94912556453444488e9022210e4a564117841a082461182ed12360ae43e588e9107223c41608889085a338a065c16b04160c2205cc0b90616239205cc20d041605ac31680230412005c05c88b305a609c205cc20d041605ac31688c900c202e444381130586236445781e501660834105816b0c5a0c8cab48789037a0f9c37c88cd02d24ab446a40b982d64bc4030c061019623b2030c0cb11de0184106820b02d618b405c40cb80c20834105816b0c5a22c406580b91151032e106820b02d618b4030830b1162236405cc3e91155018605c80cb00c2230c1f4886680c3032c030820d041605ac31682ac80c3032c08c849902da22bc191820d041201847e982f1022e164c12d88ef236e1e3c0e48113053608767ec82df1125045e106820900c23f4c0b682f305e222bc11d80cb02321264191821d04c6045c3ae875b03920a94358421d82d6163410488af02da02ec7a2816b0cde082c12a8fed09ee15f4408881922aa1d1c9b1867b1fca0ed47f0421b8b1a05aa0ffd1b72316098a030c16d115e08ec0658119093205ac3378323041a07fc12c8257043a127c7b483410dc246dc3c4806102ce0bd42c688590ffa410c2fc84f7102901868db878f115e086c08c849902d60c8c0e481130b1a08347b4904309ee371c03083e919e5127e457825704b2126419182f1022e22ea08cc1f503d2226a08bc6e10dba23ba065c0b9118205b4457820d041605ac31688d70472229c24f816710b622bc19181ff11da21ec32789370fc602cc3c781bd0e5e1c540e4819b0196044c08c811700561bba24fc16b0416024c184c58d04a902e605c88ed114e08341048c23124e12740f3820b02d6)) (q (ReplayFast.packedGroup 6 0xc0a8aed40f24ee46128a8c10302b5450e13c8300a2832f0458f830d169544fea9480192a410a061238281060944f6270856b0c221b2a89dd37917063ba22e4c5c9121144e624f8420962f0c2c58b51338116092a896c30b1a9144a65238311158d44760ed842497972f2c365421d861e0872078c5c501e1432e2e28292a17f1af434e50b9820a043401250b19b2e420e9ae8dec9a371aec68d50698216040c01250439bfe09b46e45041a67a084a44ecb41113940fe02095dc99eb0cec67a503d89da24fa81dcded20c604fc78a48f982fa11aa376c1d711f1119678d90c5217e3a6437690b882ff13740bf8465004a05ec8d8503383a60244252500584da3ada7f2c6890ac10bfe17f80eb050519de28285ee830319dc0b8417f830205fc3364fe381764cd27e9c47b14d53f3e350810e9deb09ccadc4ed98db655b2760c8b32c02126273cc0391c7538ae305852c9c4f1264661c60b1985373624a85569b8f134426e85ee88c70ebc23183ce811b02340be83ae90b700ac42d4dbda3e609b26adcfdf2106422c6abc55b00fa0f4c9e4942e9aa701740be4d4d8f3e0d42602c04d00963f8a1f7c3d3280a30141f746118a3a18426a4c837139d2b8e02e868893cb2b8c50989e5058a27e26a2c8ad114a0a4a6a1c5cf051d3506301813295c74ef416182c915c534fe50a89f913862b0c5064d3b8286051c6bd4d378c120aea698c60924811c9e089872725b102864c3899b014225c2697c0412bb5349e1e784830ad93166a378c5926152f6e27c84fd2ae63f32585c169161503fe09f80fe95132f6c23d84751511190e36186b70c85347e30785f89a3b199433486ea9a3715bc1c34cff8d7633fa5c0c6c503b62e042614d0ba40e1904302822c99ff15bc3044cef8c0208b231dc0190c7533961d183dc8c333af430c8ec0880352fc2004ce38c0a0b5c3264ce19312253c1618972999b157c332849897972f2c305849896632cc45b14cc792be26244d394c91359330e1b5852c965726244d582c512e52b465688b2b16b533065638b3b25ae27e265ec9a508ea26b20f7c1ef129532be33484989957267c1f189a6965b2cb46c581431c59322e96a8c8a994f1aa4a8840e981d24762617ce890c2e3a32614c4b103f9308e5a68a2505862bc260bc9ab085e269a304c60d0c1212625ffc6a902fa11ba2b4c5690d952eb636b86d9171118ee00f81328c5f18bc31d86ca96570b1c4ff4b0f9656051c5874a97975a2a5c869861b218d2a5e30c861d2195277654b82c313b92fce30c90aa854b0a948374bc98d0e19025d6d07120da185c8344b95954a1aec3264b6186720cec8564b458c0a1902598cad5058e281249cc9391d392cb60a3813f1e6d2cae6bf81431be12c3e09f8f1a96133764ab1906895ef36f409f8ef495a708645a088a5056622dc24c42a5854a4342567c2191682077c25288aa954b17a43718698953707540e781b294ab1aec3598640937f3e444a293d285030a0424c495b84f60a3a4a2cf9107a63e3a3e4c4ef0f91250e1ee930c927f012c28a9380927b543428d493b9d2e0f4c74a49398c323a8249bca9b13a60b245524935914a1262499c89d045924c60718024925f24bc73184eb1cc124be27884f71d8d24ae35488e2925325c44cd82c5130d249e24f8424924705f4236491f81220092486c2470add24263548468920f00c438d8711290124169a9820e92032b4ca658b9491fb2d0c1618aea91f70d0c15e851d0a9523e6360846e91ef13dc27d8f4091e7127c20f48f18066503a477c6c50d72190a476c60329e523ae2a98b5291d32cc41f38b388e134e2c567870891cb0bec12a48e38ad20eba46fc6830af51d462aa875091bb1aa423747178aa60cec27985b7231a4612376c0d5032a00c4376871701f90e9e0be83a70121236e0bf88d982f6009246bd14b097d235625b84b5039a4c12469c1cf2495233e0fd9132919b303caa645639dd2158c1e4479386fe1e4a465c05700a6077a42cc5b710b121e60178878854b3c846fb90b727261bc439f82a51f352326018819522cd231e276913e918b52a420248c38c0610fc32148c198ee0b6c3d648bf8116077a2fcc2d30bf122f645e88bf028e050476948bf9b2a050c6bc48bd9db2367a45dd5c70bdd150e27b8210894312842a1471589421c523bac4a10ee922e62508b2c916f128465744678942119a2b0c4a10ac115fe250857e916b12845e448b3894257fa458c4a12bbd01fe250807e8b9312842e448ad89425552455c4a1225122a62509608914f1284a3548a5894249b2451c4a1259103a625080e8913f1284937489d8942478244dc4a122bd1a8625086a08d97128436541df8942077a197c1e706160cbc8fe48998942150c1bc4189801a001404d40d181a2062407e4399898e0e6244bd42f07a648b43d240638192018a44ac73f22964f522dfc5bf04dd224e2a0849891231524225488b8b6e4dc2444c5492abd221e06494a0910b00b49d348838cfe2142376d1550f861bb2440c76104d921fe28f837c90fb0ba4483487b807230a238cc0390e3203f2205c40b101121e606489e890ef08443a18741105645f443ac5e10996469242ec85d14e521c60ca886f94fe2a041f4895e90db0f9459f486b8cfa2f02434c03723ad219e1f38b9890c714bcaad48618e0a15da1b1c04d06c5) (q (ReplayFast.packedGroup 6 0xf9c5b75457981e294c858944f286a13b494f8f8d1ca63d640398878a53f4d74767929ea8ab2f145cf83e71359513e7ce944da6ba42aaa25c36507154cee064933aa5131af494444b986060c0435981cb0971511e5ea944396f629ac23c8b72a87f03247295435a14e4d747cc47d18fa2104258bcb17167950c623a8b72a85b049c21093ab8d6a39e29a5cb4b14fe0c445e050a5a2c6557a799cebb284a3ccc0c98a6097ab42947cb4ba3981e553418183010b9a52ba4d8c9b117460f9c5ea4fb782f211aa767c0c91d2539e635d86c3179504060da8175020133ee2c2836b132222940354ccd9f6e3d7c7d78cfb1edd1d369a58a828e3354346a2434b9f224d8c7ac40518e9a0142006ce7906961e7c38e800d1c76396c9d58e5e801b0d2c3cf8713199a064c38c800d16a93336767947b1db529de7528e671d46355c73a417f802e0c0c180817f1999258e4b1896107ce29daa10d1bf281f1aec36186c5179550365bb899507d22dd2466c8cd267d4ff67cb8ed5032a394a9f8c36b002e161403589911a89432eaa690cb080d4fb61398ef50d760c0a9c0c6a908e14686017804b23414dee025851527014d1630d861d1d912efe5a58aef058a2efa809c5550aa6404a44fc89f26f64d128efd1df0f7919ae99f866b2a994f960fd95cca7c7139c34c53df8942077c0438024a7b3128c02e51df8212477a9e9c60924714e9e9d38c1c8f7b04243de53c980360dea8efc0a90146128c8ef48bf810e22fa9a2c89f268946662bd91990a854ef605580a509454eee30194a6a76729845a4847916a14eb64af89a508f226b29d3ccf117ed2bce57982c3169d426e1b383710895425e1ee92e3017e0dea84ad09721361a0484a43ab8daa0eaa9d1c12f27450cd60f983349a87350c9ba4cf18aaa33c29d1c0bf2a8d354e0e981d51aa526f64de8a4513820b1c53353a196f228241648b32a14b4d74852503383b240ca9cfc6bb0a594e4e017803b1b293d0e7be8f571e86355c7bf5301884e4c029c8d5a7060609e4183802503a64e260ea805ca703475429a5067a00e419c7ec8d5720c94dee1238498a6eb0a3c9cf8294a65f02cc0b647e9ab7a1fa2396c0910cae1cb26a4d06326ba3de2597c4f510f11a8606086a093ef2a3c41b842f162120de41b8d49140a0c2c4fb4b11965e2c422ecc01b265d0b4616885d904254d2e2168a7a9d83580c9a547e7824e2f2c76086c30fce2c1a9b9c50926854dae1b6805ca6cb3e1c9ae9078a6b33e0c9ae9076897f16a425f5357914e12629a9c60905794d2ea54837528c6149c15e5345a4c61262471c08511c54cf63eb83c8a66b1084aaf532f803206144654c1b8022306a996c60905714c8e2b3856b11354c16462933ea6030e44a3b52ffa2d60a0a97ac0412bc930be6178e90a5c715641ec52df9d56429493f81951d254a9673181931dbd2f7e72581931d992d8e53f8b4b06162c7a5acd56906662d645ef4b11a54a2c441878b62a5b34b645ba47258eb61c92964c66f244d294e9648a5327e22d4296cd42516654b5e5998b7b062229aa693cd2707914b3686485a9218d4b269a58a52a57313c428a9372a5672a3c52b83e912b121b64c4886d16950f8e8a083e30e1d4abe5a38b4f085a27ea955c43b2bd14aa627d9122a3e31e849b0509fa3e24d7484e909f1fc2355c808529fa6ba4a7a8f8cf8f1eb23d146ab8f90a1cb3bc47728f171aae3c6251fc5930b2228fa823c5a91f450f8e1f191f0a037411c87290e119f6406a81cd03904da428294fd01126763a4a755d29f1d56065c72052a5965e299a94fc19903263c9a94dc367074212628dac1d323694a66354846c8c7f1b1435c863e99ff1b0c67f528d8b52237a90ac039242945ae073916aa513330c27352859dd20f1259ac6e71669190636286b90c8149fe76a935d1e2915a6a8688ac8acb15942b4527da88e2822643cc8728f149de0838b72a4e30f6c1ec81cf03b21b1a8ffc3270c0a22da760d1ff1d812f262c48bc8923f1a2448f526f84e6561a936cebb03263cca17dc2fb24d34eec14152678c0a145a2b1c4db09a613842b14e79a6ba00d473c526182ee44ca923d24726f1466e33f919aa4b31b0c35e85d30ab1492e0c98906a48f311c2b65245a6f20f22446c88d079d48b627894a08ff71fec536420b86222c12077c20b01de4cfc122802494a7294c542830d14c148963879213243b0fa44335213931250944d3521183a206ba876d0ed26ba3ef258cc3e907ce2c6253cd46f23da01aa4b1ca7912c60f9454652098ab20f7a8fdc06b23d31aec35e852ca3c3120c25791b11139471e304865aa36f034c24d51b5839a06ba544c4a9151145c60e79170868b079c1a24221802e0882068c03101a1457e27b8cfc90af171c42b46218c1e1882429c66522bd07a60f4885285ff173c17f51ad89aa101a8cfc0170049227610c889c9a0f12749554cf783ca341a206c479081927a601789e889370cec67b434589360d12521c3211485464e102961492570c84a4f4517aa02145a1a4c3b712560d22434c51510d1463613b828ca3030094140c17b0501223644683c89a6f4cfc12394ee88c7118c1e440f18b8e03c2252c2bb2a021292568cd3704120ada32dd5010cb527ae4f58ad0a2ef0b0c577516d95be283c1618b368503005c1408306a2d703ac0ef515f84f6) (ReplayFast.packedGroup 6 0x5c24c83b3021e54dc06f80e11c9a11acaaf866d098608cc38a838e8b930a14374800d0766093c12980170a0e214c2e482df0dd2005c160810f2a6e037c726955f15aa39646f88e992676405272cce5914ae2a3c1f48cbca8af54dc08780df1cf1511e0a984dd143e44c41ed859e9167503c4598499045e14b2459d30b021e44d445981d703a206d2a18c1750121172626e86ed0b9150861de800c94df0f741ed859d06f5264e548830f08f251524b3c74b0b3315641ee432d92ce264c4cc89870b320cb2534c95d14de0f9c53449b187b20f6c029952092c726c44b1541f85a60a4c9c88282a82707ec22181589557100c0bc8aaa997b32f44d353f581ca23ca9f8d1e909311b1e36383e0854f51741538fa709da3e8a9efcc95032a317a046c1d507be023273cc6e9089a39e421253d98e960f7a0bec17d2701287e35e86c3050a287a9d9c39d2a6e44e2672c0250e9633929a3c08b27bd4b7e0fc81aea5b34d1c108529f8bce1bba944c1cf097949de1ea83c6a4e3034c4904d538906354c236524b807a0b7c08751ed80d258741f64aa9839e12ea1c3c387155146065298bd4874f47b4a63862703b204bc1d35173a26244d402e5133a6f249c280dc0550181169600b85410706406c2d250e7802e4de404791808d171a2c34788b0a1bf4f640124b1ba56a32e468c43e587d20f9458d5045832a066478f501b8dde17142e0958c9fcb04347f240a1814225327f9c1f9091e4a42666c1f9091e33326bcc1f9199b06d48e59132967b123c68c4ad5999a3e52562c02f007235e210ec21d167929365628ad5061629327ead43116f53f4610c8b4109ba52e44594fb99a02306a7a6c2df28253c8e05180a90049397e345868f0bce397a5c8c0e106012c5e40b916318ed087659b821d14b92aae8ee840309ba237237ec6fd280121760ea81cf035d0c3e5cb89a507ce2eda105c85d162e082c173830f10b928fe59c8b91062229ba2c8c5910b26297c51f831115553bce7cc8f950c2e3e724d8c47b08f226c276dd5b514ae4accaa04e5994ae2a3c1f4942512f92f461e3801710a6303c99c929b0aad2a261f48a888dbb2d7436986dd17c51d2e05e874a96d7014c1ef4a7b8d6e14b226bc6b509ad0036170800d049e094c5b5858d0b0a1414119828b26860a1c53d8615002e2f441db8ea51cb231b425e8a37039a3932752d5ab199a4d7480d4a7b8dd2570c30a822f14f53966ad6942128ed2dae5b5800d049e1634119828b04a6396411782df08a248cc53d4e7583263b7272cc6e9095e2f4611781b714f52dae006824f0a0a16342f791bd04660a2c129822f05be2f4472c844d24662dac2f791bd14a539661c5825300864fc41b681d1044239625e8c6e9095e06dc5298b6a960317d49fb4af995f22c042fe8bd09c570dc47154e5f913a1bba726d40f0841039e07384249a0306a40d281de92ff01cc490400d849e094c006858d12fe08cc117940d2b8629ee96b8b6a92ff003430a44b99ca64d74749417f9312257c185897e801b00342b882c1084e05fc2c682e105be1144257923308e629ac59992d916f64b5c0f3848324ed05fe0068473058205fc247823305c20b7c53d417f801a093c12982c10b1a162c2c283b7045e08cc17082df07163b6c241817f224e2dac52982e71c9a4d74a2e82130e7a1d148a984b924963a948dd8e7489733c8c7208d011de505fe142945718362dac52982e702fe393401384b896d742c494f943f1e8a3e645b58f8c9cb30c945298e5e9c9b3c9c6ce8d910eaa0f9c5a68bc506222a026c8ce4d019236426cecd9d01923962793c989135a0c444af4edb884e54c423992249cbf036c9ae8c7e94f729ec1c5421d843a2c126e6c091093d28f65018a3d062227323b8c6172ab912e6107945d26ba1cf425c91530ee246ec6dc8e75198703245f04771a08a4a0486f469b81922fc225ccfd51fc23fccace8fd0801b003411984b907225194a0644b985a60034127869b09722334a0684b7096a072c35986e508da1dc225cc24f04a6503425c84b50dca294c858946113291a6e006861584660e422d2c0170b12139c34d400d84a600340db8153226244d4117801705c204342d28451089e07e494381b502ea1a2402e83730aad1696006824f04a606dc142810d020a0b840a99135046608bc00b82c1198616940fc9287036a05d434480cb0aad169667c9131002e1134374838b06da0dac1b284170d1200940da809103c207448b986cb0c9606f496d83e3136a21b4387832b286a513c367831d0b4a1e2430a87fc9987094c00681b7050a0b840a98233045e124422695330b12005c944869b0d6a1adc2e98cc30ddd2dbe5e189ab07ce2e72548ca8112be0f9c53a4a7b884e11341b29224801b16345b7800d0ee34b5ca23400d96de163416f82e1084e08cc117824f04a60b046e682932a9a0e2c54884350ee24ecc9d6800d28c242c2006ca7b25be4d740064a7b95062a1453d868123111dc63b88bd49523109c2268cc715220d9490e4771a24e1dc476d8f4d1b42397c7b08fa11f720354a0f804b066e4fd23b8d35d28ba3c9c755877121cd37361278253050a0e741c58dcd043e294c5ea90b1275a518694f943e843f0c0c10f83009b9b11341b28dcca8bb0a9c27d84f121f5515ea99840296df093c2c6823304a6515a4cec99d1722)))) (q (q (ReplayFast.packedGroup 6 0x557a1ddc5cf26b102d62c680b4869302bca7b423b92d6164205ac3490ae2005c2c2858b0142094c1278295051e0994071823b016a2fccaca83c7004e0e4c67c86230a5e150403585b110a6155c2e4894912020eec1f392ad103d17265298d48877726f44a489010776079436b85c90b5e164c411c9d1153917264de8823104a1e1c3c8922b16620b248e7912d13c1155e58890b1289e35244a4931b287d02d60798435084e005c0fc9233111e4a1c948810d226a2e440da86cd0d6a1adc32a801902c60da42ab837f00ba086405a896b0b92253c4b9c9730e4e07b44c445c992d617241f38a1712f307ac3938ae48b9325e450081f10b9125e60f5872715e125ae4a4890107ce207e50b85fd85922b2205ac591016a26e44d0896b135e25e459385fd1fc502d60de80b5103e0f9c5a18aeb174207c40b6481f96be28e418e81f1292e4a8a2c8c94912020f9c47e8a1a8477093c1a480a1051e099414a80f30ae2005c23983b7091e0ef467c86230a5e15041c1823100d6427c42988371622295caa986d7047616bc2c783d90b2108ee36b881f104a1db43c894c12a562934522823b157d27764ee8a9e86d30da49ec4cf98cda09dc0354cc78c4615040358853106e4fac5884cbd889a13042124bf386aa56523d3c1d303b237321a4c253069114c65868199032e38f21a4c7a7089a14c421380170b1a16142c580a1052a093c3748621051e56541ce88cd1266503c1aa84250c460f1c0e98541069201ac1cf827b0b9e39646a447a7889a14c41db80170b1a16142c580a1052a093c37484950c420a3c466940f12661e9ca6f80e3084a076c45a4a8999ca0df2482c0331209173e4f5894907d22402298c017014216142c5844d0c4202bc2c6828f0dd2173ca079135126614c4212493386fe0e0c54445cf97e6122c26083b7051e16142c5844d0c4216343748cbd0b0a162c226858d0dd2503c11a8541070601ac2128b7f0b9e076c0978932997b0ef41188a8897e702bc0db942105292e4634481b4961b3c0483581951d052c1e06f842495c71eb42264ad5891e06da110c1f904412aae056804295130034311838b064e33ec3d64a7997e6429a528d131226a2b8c0da4a2d846252ea50fd0330ca927ce35a940e93db182424c85590a82089c1b3852c93b707cca71499384620e424c8c0c912b12616092897d8c12195249ed0b1127750fc9ae8ece926b08c4a544933926608d42a0893d12690af611382bc8cdb150411382348c470e2c2e9cc77046914c612788cc81cf264420e40a1802e003412980e7014207e41d983bd111e570c68c9135036a0104aee868906fe08bc02e432d8882326a050c2e105be0b4c4ed822f0ba600342838253049e0ecc1de857101ce16344c9844f12fa12a416089850c46303c5d48a691aba4ff4459832d014226642988be08c470a4c46682650f6a004400b866d09ba24241bc8a6921ca188c1f181951275261614988cd04ca1634254801707a24ab45bf837100d6214c311d1270c464ff410787450f7e0fb4459d4431165188e5288a71148e29744ae8a730ca60ca42fa862292fb163496b495992fa25644c2830b12c9264e25b84b5039607340e786b50d661adc183846f0f6a004400a83dd045e432c21083771325276e00683bd0766174c129903e9303032437d49639476272c1888a0090e30c444c345d381ce00342c6887106fe0e14221835505a6039c00683b3077a255412780170a0e174c11789631302264e529899307c5260642991fb2721258e6a991e9121125561ec83db0d6e2aa2438c00d0b1a0ecc073824f04a615c41de84b5096e1acc35b81e10396073c183846f07ba294c438899311673a6c0648df290e326b44c493ad020e494c32989808cdb005402094b08ba754dc46682928ba344e458684208b931724518816f13e5172651689ed13b64cbc4aa44a79e3a43047cb8df31fd20cf406a892081cf00342838253049e039c1de858d0f6a010468c82e105820b7c7a69477094e3b6c60785c9197a2a249a545c99e664d2a253c4a72189039e17080e6894f3c6c4388e9887c742cc85d90171aae3fa21d3c3670b3a0f62073c3e3001a0d542c2858d0dd20ecc1278507074e0dfc1c282df0526005c226940f045e129c35e85c905a6507c46680e68b9313742e88b7f0b3d129ea078e271a8a174488e43a787c6094ca10800d0b0a16341d9824f0a0e0e9c11982df052606dc00b82c1071e2c1c29188530ba224244c8955f1cb237c474c80c9198d0e9e1f18253284200342c2858d049e0b7c14981b706aa1ba41d980170a0e0b04119838f074e557c2538853181e09e44b392db244a32f45448962874f503c1b583a729de35140ed8e4c894f1014aaf84c31a8a126438a836f11f246c21d3c49906d60e9a1f1c00d06aa1614a10858d0dd20ecc12980170a0e0f8c90c815306fe113425386bd0d92511ca2b9135245e478c73c44a7802e22ca1f1c285001a0d542c294210b1a0ecc1278253002e141c1f186c30d7a08cc2538105226a44c4a18838f14f22c1c55585d2894f1ba435e828506060b7c50f866c87c70a140068355284216341d9824f04a6005c28385c92b9e041489a913119f20f74a1889b514f2129c5558fb707c637c48628e99019232f22e4c285001a0d542c294210b1a1ba412785c905be043c5c8866d8a0e) (ReplayFast.packedGroup 6 0xd5417082df0516371c2f793430b8246f4484821b0ba206dc17984b5096e1adc0e783dd14a61194957810107762a440ca830f158651521ddce9b15d6129a080c1011e3d0bce0db955f1cb2119210dc01706fe23f40db844d12aa294c87283e3152206547328e951d2e355c73941019daa3bc46bf8e3f09e228ba05ac7a7083d0246129824f002e040405a85070b1a16141de83b306aa182417980910baa371c2f79453268624248de828d06aa005c2ab838104620eec10d91712372040c396421b81e6086c7a1810f019a294c6ec8b611fb2401c4bf8e82877744d4898805d0971086e4a489010b9e0f9cae184b5096e25542fe8a19143a26f436681e1106e086a048c0b506aa0ecc00b85850a0e093c1298609077a04044b5829522e246e408186570aae024430a802485e715242ab40e78e0a002c03340b58202094c12780b5077616342c280e70a0a005c2f794532686371c2e091bd05e6223c3e393591a921a84529488fa63a115c37483c7071255fc45646a1a26a570c99a42f393264cb2073c017016a14142c683bb28a616140808993265a0edc12793431d4a0a342f791bd0b82371c12986a10f8e352452995c30dd2557c07382f28d431634129824f2372042c3de86a08f8f25242e7893d2b86294a29bc4f1274a14da1ddc54902020e4205ac10104a6093c00b85a5016a057498e85850b1646e42c683bb046a0a3ca8e810b0a82223ca7783890d42581c1e386e92afe2292350c3b70cae4e0490284948b4b152432243bb93260406129824f002e109c1dd85d50a0a04041bf8385046a08645a087c7076616141aa860913621694a2985ef051a15a407986cd0dd2110c21a823b16de1a843dbca17144a0f9c4a746a192e607ac4bc939d07ce2eba347c3e71749169611a89b108821c3a2c1c39d0d42043a25cc1b72262041448f434b94ae25641f48a8e8203005c1a583bb0b060404129824f0b4a08d42a0929f0a0a514c2f785c1237a0ae425c45a5802e0d2c1dd858302021414129824f04621f1c1c5862328a64d0c2f78dc700b60bd41be82970d462f4422683d10952294ca1a90b112760fb43db87b90ec21e5ca3990388b0714141298549087618cc4d082350716188c51681db23fe27b493b88ac82030eec129834b036e44c489a8505002e268408085ef2b9e04342e094e9189e188c118838300ba160c65e410184a606dc282913513420a2489881008b0707e45c841018b0612443478ad10c4608c41c185a500ba07dc08049a18a9210ec31582350716188c51683670576171c03543bb84a60eec22389a117e6287a593c2950082565250fc253077615243118017143d26861a582530776152429d8441226226841bf83df0e1d2bae03980752049268612983bb069610ec2a48253036e043489a8017134129de8ee828c8697005c1a5843b14ee0ef42c283b70a921f541d3934894ef0d2c2a48017077a188c50fccf9051d24ce202828e8d27160c3498bc88697094c12780170776175434a85052732514c6e383b7268617042e191bd051a0ef4499834b0216110c920814f092a188c50f847086970a340798427069608c41c1909f12b220dc52b8b1103d60f9c36b8a4b15d64d749c7820f14ee1cf4064876120850d2e1468c1b073a08d41c5862305ea05ac2269203004e12a41e88a53216224ec1f687b70f8245543a3820f06952bae6ce8d910eaa0ba472780c91b2524ce129824f0212123c086844d0dd224cc47ec7a7084917f62fe88fc908319fc42047c78412397a17dc0e10f8d022e04582fa95cb0b5c9334ad3817e4a2a567c0a525892b262ce8e2a8dbb12a436e4abf8dce4eea498c20d1261200e1638802949b27946604a4589aa316251cc6c31a35286e2b3913c90ef0824567484189e621da39ac8410e6927861908d06881b079c20646ab802e1aaa4e8c2c119150f5612983bb87aa0ecc1aa8017016a093c32b838506fe141c22180a1046a1c3ca3683bb13610f5605a843d0886005c2c685850b16093c00686e913c227441e383d50462223c9e988530973294c6a490b10972032459543d58c4608d41c58d310cda28b41ea8ad293c302d4221800d049e162c2c2858d002e0edc4f08495181e286c0a7828f12fa4dd408588cd0c4613749c08a1f82fa0e0c11893889437003414a49e1816a274600689af802e477a4d0c24f0b16188c11a83bb258a28b22c8d2e307b609f43a543bb8b0a4d4c0dd822700d502d62c880b512d60eea387c70f243a32aa4b5c3b306aa0f0428380170b0a093c30480a117e60a548989135020a50c401285570c2b0e04118805c8aaf08d463b838e877702d42c886150b1a16142c58253049e0eec25a95c3096e1ad435995950396073432a8307004e4dd42d88a530b92155cad5861b289d0eee2c585850b1a0a5414780e30b2202d400b86e90776076c89a8c1b071233e467d81328777005c4be83bb119a3934aaf488f89fe224a412c36919c9207e03a89048c13182450f459187860ef405a80170b1a093c05085912b860e442a0806b10a62094529881e904b0a3c67c858d077a4d6466395aa8b2302841478295049e02d42c880a1051e16341e183bd016a005c1c88cf90a820eec035885313ee207ea2784b92162352406491568b230284127848b021a55341e183bd076e005c1c88cf90a8201ac2e583bb0ba2)) (q (ReplayFast.packedGroup 6 0x524a653cca71e253b869bb8e498e7e452c5a94ca7845e329c77049e9a76200244f44b5389e216a48a28b52994f3bb40258ca7204a3922653ceed0a2a329c7a0919522f1329e92683c11e593296064903c8733181c653437b8a0a016c295837b082e32941048633116e12642e388c086c345543d0804d07a60e641b0500f893e285a6adcd5b201d04b609682b6a12b13d411f4c378d7230da477c1ad09751bb69ae80da8c832f9435c81d10c820efc25d46418c821bb44778153002e2d0410c81db03ba1b1401e8451089a0dfc02e842501ca4254a9b48ef8c820b7c0e886b9097a23bc26186ed03b61b1401e80172abe10849d9842301ca0db484ac0a3004923be35c81d1097a130c37686c103ae1b1401e87b528ee56b426a83b5077e534a376c2e10c831bb484a88ef2432190284acb41043208d40ed86b903a21b1490c84c3097a057c97a91252abd41c69e38d508ddb1bb453d8be48ddb2d0410c86b903a22f941df83b509761bb498a828b20e208d40ed86c50a922ca499a84c2a0e32d0410c932697cb036c0498be4a0d74254838906b0cfa41ba84fd3870495418611393d28d1714143454659802e19620fbc1f7002e042483088a3277a4b2a830c109256929e653c9062a0bf16a47304bdf97be3d1282cc033271541562d48f86a0a318ec45f504d8dbe0c7416285f5261e2282820ce79172940e63758a548737486c3a287110e7a4554019855300ea0e6c913809f08a645d281bd3ab0839056e0e781d902b5401e28494389faf0bd440b4f778a024ee2767c15d13893a6e0cb80f89d0313ec8d44dd79eee3a6c7eb8ecf20be375c02590071d02409606494fca00f3ddc767905f1d363f5c28a8dd704a64ddc8308fe38e7e452c8bc4fb7809613c49ca851526ee50f4342873d0e7e05043a4914b256e14d4a6085f50b5a51fa767cecf1f6e41423f8c0c90fe13b3e74d8fd71bae012c7bb802d1fc6413476780650dfe1bc43d0873f285e41541d983b520c2486c7404ecf9d9e3f8c826921920b2375c7bb802d1d363f5c0648e81046640dc60086ff0f4250bc1da90549fc74d747bb4fb79eee3edc9ae904c9f6f3b3c28183810fad3cce0648eff91e21c443a293069d9f3ddc77f80371d363f5c11990371bae04fc37ac6f5110911fe004847e912b13c444a93769d4b13c48d94e9b845e0a3a120c2d704813a5e064893e97fb13ac29a924f230528d628086351cb22ff24ffc24d0add1a9621386a52abd27662c680af1a0e5844057849305124afc1e5937904a9254e4a989ff13b24aec51a4e9584660a525c0cb812c2139e600b86e30a7e15149f14b81892602bc2c680171702150428085e704aa3ba424c8249046206dc8989135020a0434012805d07020f32739c025044a0a0a732c98f16be0fa45ad4e5f96960fa44c4423d847a0cca5c0cb810dc6163428080170a7e139c249869c970314040578b81036e163408682890f6a095495f937907992e06280854b0a3e549c13580170922396472f81092b3e2e02673c6b519cd397e0eb92109cb31a4434688ad26ad393636d861e8c9351dc3244e2b89ee4102713c5e9089d294600b8a509c4700cc9aa91868383070406281a09893312430e861b1f95303608680428af316a42bc488b867a222a4b7c96f181923a647489869a8322a46a04ded846e086412e4dd183da10b42f982c927ed303621a8365181a4a241ef496f86ca1adc361843512dd0c3e18783909b9b217c1ef4d9d8aaa090a3bec77d2469364627d92d89abb13ec27e907c924f180c49348bb8a0222ea6a9c6b7217d351698f897e9a3700b497d48c5918a2332683c493036d2dae63b8b6b045933ee1b8842299f30c8418e8ac699db2ddc663cb6507ce265220ccb1908324d1a660cdd12502388a65ec06523a64ffa656c9c3062227e2655ccab25a249b2655cf1b1d3206548624c8b87820efc34f4c679f1a3f845f08dec86fb19f45bd437986f210d41be4c599b46050476e45238a4655fa627ca7116762e1c5618b92927f16a449f4c1382823b7a47ec44d2a661142074c41501d10ff61fe91b08d331a6447e4bf38492095234cc6b70d7a1a62090c12122a12f6e0ea953b2c152f467df85a91f812f2633086e50d312e9638a837a8d271a543494ba189a21f5a5b7c55513412d8602d838304692cc653d828e82c32f6c0b04b29870a579a58cc20900b60092575d4f5291a156253dc5090fad287e2d490a8943b08645a095cd23ce22aa50cd4a9149e112250bc9f3084925ae8a4896a93db1ae494949a189e615f48bf83508def13e437b499383263cba4c6c4dd09aa152c676497f902e08d24bcc9751f9213cc7e5497589e213b42758fcc92e700a4656487d8aaa21f24b5c8530931251e10995772551077e0ef916b011519c600b830518264fc22d0c5a10ce124f63e79423082107be11e81ee923f08f448f81eb131924ee2fa8974923f08f40f789fe91fb1a649cf93e291b303248f6488f85c211323e3c1ed03e2253a396c8030f1907be0f981ee8d43004400d83688caf251c4e04615913a08b2304c37f07b517f600f82810495174658c8b2889731ad453d422b8456145a253cdc726864e02232d33f044e53ba1ddc30126722362187c87f07110bce633829484370d9c904409184a6093c00b8091058208bc119800d0142141c2c683bd0766) (q (ReplayFast.packedGroup 6 0x3249f44889920e065460a8d3310b6353a376c17125ea018a362c6c50a6a018c19281d103ae309c64e869b18fe16344ac83bd03691b1629a80630a0605c45a082030d92077435c81d10d8a12f490c87b50dda317c8938c2717e200441ee8c89276a012c267886507a63212432c33b00ea4b4a362c1dd0d921b141ee86ed864a4de429a80630a0605c45a081d103ae1f5c613869b17e231e462f91270762012c9da81b127be219438446c582e24c3229ac0630a0650e40b8c88b0466018c0b885351932239c64e83b50ea514d60e880630a6a05c432081db070a056426186c50702108c37688888a6b239c0b8864116824f0c107873f2296260428a84f10a6a27b42d48c1c93db239c5a089810a2a05c432093c3041e1cfc8a584f10a6a1d143828063009636342d48d1718e60dfc2bb84c29303239c0b88981064a33a40578a529303018c1df89ec91cf05c41e0806282e3024447381711682315c4c08c530a2a45e4407874726ee309a4c0c8e702e2018c5a08385098608cc6198147184e24a627b943c91cf05c45a0804b0052024444582330192019438386f1101e1cfc4738d5124363262473cb4100961454a7e91791939222e376806303b61b149ee8381070a152421184c3263a557a0b8c06316820c940b88381183214540488c1d09d616a429a8bfd10162fdc8be93792812301a0b8cbe9064a05c49bc824f1682300c6038897183905c66018bf700c62d046ab8c0702e20e1460c888b27a23072445c3b300c505c60ed86c50986108c1c786ed046615240b8955e8ddb024403186b903a212ec1df86b900c6074425e838506fe0c9412a93790dda220c3a98d1518a6276c69248839682012c62b898119391d4e5a0851509d645e4407880b0e8e45f4108940919111bb65f88c19183a300ca3e8be88caf145444544c583c6554c32b4171a62e018a06dc4ef252d018e06d806302e21314006825318fa336c619803b042a1d143ce8180898b0b0403193dc830313bca3c417180c605c42628c1901b62d040c087f1193113160318b41043208d406d81710302024c192825526f20a2c277832728e64d743cf8c7f18be3224389807516a90c9e5f88bfb17da301c0c98e22830343940c04171864e018c26280db16821d4c0b8939b0c82314c6188c5718b6095428a85b9046e33d49eb432780c6036c19288e726f20c9c6a88c9d249a3072193c0db006a1bb46448c7f1942154c441406380c62d045f28bf1009608cc63e912d01b60c9c34d95231252024464e406380c615245f28bf1046631f463f80db225a00d489c83250c6a17a4261814713e227e41868a14a273184c65093a909f216c4907406396822f945f8804b046644b406d8135263a18d465084f900c544b63a98be597ca44b40c084c504660a3a896c0db09fa19ec3a2879d28f2036a892c0d301e944762e29320a1cb19040b850cd8d1a1a4444e50cb914e191a812c74b07b53cee8128f211c8e066479d50c5809615dc30b91d3118d43069058feca17f0c842fa9484826f04f409b914ca16710a4ad750b180721bda3cdc34f0f2e452c3cd882b0bbe13248e450a7a1520efc86750979be60ec46f750938b5203248ae50418192257281ec2e900fa3672812d025032e064c76250259d3e065486745d1a19a448433f911e87cb0f942e84fe583ce4fca43ac67f09e621d27e8c34d1343132c4d04f4181a6485237bc6f728e132f60268cbc980313b46004eed89de16e4600c68118010d3627985e1241a0d3267dc67f09e6155467e881113eb454c3b089f48ea30ba43a849f58b7227d2600c5e1241a51ca586c59304c50b5e16b8342948b0b8432249db809a3bb245bc49909ce22dc34e487d89ee21f2002c0050425039e01b87ef264a039c3a2498589c229124a5c5e91619246e48d894a89cb159ca5a43ad805e30021b4c3ad1309007600e8368873313941cc491f8c1633ea0f7c17b228503ae48f84a903dd022e075808a83eb07d44ed4e8b82123f92677c01727212eb62ac909696b3424c5ac4b918cde4aca2c8c20d0b2110c621893b2913f005c44f4a4589ca29121b4c01106d11c9e00b8b90858f0b1c3934b8b98ee3f421ccc4dd07311fa628f87e896e3005c9f14b39891a4782028c05126c12cde728935d1d092c361709040929718142fc493b8dce191c59a8cee91270b4c69047d3a816187a370c54711251b6636b86d11725078e0f181e503ce252a2cfc93b27ed14c62988b0d1d16064c786455d8aba167a32accb70f6916761e0800c8a4f16a4679423d941e25341f48a1081633d04170859d07ba073c0ec8159074e0f641b88b71016208f41adcbad17161b8459d423d8b3a0f740e781d902b23d0416083a707b20d6c1b88a3716e202c436c852709b6134456f823d0f1a1f3c32a87d295bf2cdc1f48b388fa7490c81e83e915bd1b66160899b129a265c20886d90fa61e4411e8986816316741ee81cf01620e9c25e86e5204940f65088411171d409695695c31412045461d4f418b3a0f6428f852b046930ee5b98b7b16660d1453548dd82f20e7c1e288dd079630ec4094f3fa386324c2b74f2d88724c32625c04b005e13d4a3985150f2a312c9d8823f183e1d242d381eb14965002789c4ef13d13636016821317c21cf41f391f0994f0a541198d8d1e7e329c16082949ddb01d401480c906c2) (ReplayFast.packedGroup 6 0x164c5cb878d0f1225bc3b68757175646bc2f9823726262c7477a8aed058a047415586f904ca543a04ac0d7232e1b340b4809515662d34059831119ee0d1407981112825035e18e8323153902561f3865103ca465c35a86cd2b6206f404a8ab5154e2a744b78311246a041c55687890b46243a04ac65102d207940598593012a294c1888ef5167e2b2c4b789e1168d0256059816903ca035c5ce891d169e25bc8e88ac3020e33dc1a28bb10f1e0254067811b0f0e219422e40d78b2602cc328816903ca110c0fd813501ae1cac3c4819f246a03cc59f896f0e762d1c4f08aca81af164c05986510eae1f7437c87fd235e20fc22e845b0be617d49b1804f01ae1ec408f41d1ab624bc4ae98b7b154229ac5bc88f516ee02cc2c981e50d9e331c1f392ad28862dcc0b48b3318764b5c8e88ac3020e33dc3c78789012a033c3c3875708ba20fc027886483674bc44cf89ad255a269432881b3134625bc4ca41b3935225a42c9832325e226b4ad889ab0d9e574c4af81bd0be61ff43c49235131106c6020803d079d05c66248c8f1f05056600b824d015a0eea04cc29900a1018e03193eb13ce0b144fd406395e6289a02fcb410432077411a809900be018c0b88a7b03a2075c0ac8c27036632741de93df03621a6c4ae41b382b2309c031817114f62fc49af81dd193213ac5f88b410d3624fa0acc06302e2401a02fc05f0132018c0b88a7b0a120774192943918324f0c5f484f104261d14388815917ee4de4193415980c605c453d8bed00e62d545fd405f81320a1c031850902e250e402f93770e7e452c3a287050f6a004c5a0804b14f60c940e88159077a06cc2bb84c30c6e095412584e10bde4a0c7a641b3836630920acc0630a1205c4a1c805f26ee1d14388802d14f605646128c6f03b631a45eb8c6283b74ddc39f914b00c60ecc0d9cb5318e50566031850902e250e402f93770e8a1c44278802d064a05646678c31032a4ccc7118cb326f2332a0acd3770e7e452c39e87c3168214540b880630a1250e40ac81b3076645e462b41b380c614240b89439189a1ed400a86c103ae31042378c970b7631120acc0d326ee1d1438d84f100c605c42849439005a2d04025849b02b24cac6914159a6ee1cfc8a5806307662d4c441405f805a2d04031817114f60774101832518e2334462980d3041e1cf43a2871b0e2205646a38195266603d402f8cbf26f234920acc1dd00c60ef41d88d510636349204cc1db013230840ac81b31ab105660ac8063049e0f046628a2f18b506ce0ee8d5526ee1cfc8a59597168102660ed815903ba026460c802d03663544838821302b21d048be87450e220774031857d0cfa351c1df83b118a64d3c69241b383ba018c12783c1036632fc1ab8c528367077403183c10192314a04cc1db013206cc11c8be902e2018c31f95db183918fe01983250ae216a418d93a726f2301a11cc1b30471101e3eb84d526410cf657d94588473076c19e8427005a2d0402581590582084c426955d287a1cf439f874922965004a039427014208e413394c10ede1d6c8d7823704a9099e0798265052508e608981eb02e22d041018325067e052c58288e10e421d5c3b591af28d208e4133433d9682145426186170d0906ce0ed8159067a1ae4360817100c60f041df8697168219040ed8159064a07440eb93770e7e452ca1381b3041616a4675433d8c82018c1e08b4117da30749ad87ee83b7076c0b880630782327465086c10d720efc34b837d1929076e6138ca103ba32645a0809917e20cf464e802903b50cf60b895db00c505660ee84f1195102660318041007e009c0ee8b41040605640508099268218fc19e8c2717e2317c64e8c89194232644bc93b518f60cec03a85530b724a8219ec63f2682018c01f802716820cf436284071842316c6968dd700960cec03a87f28d8b018c01f81dd1682315c6a88c1d19a634a44ba804b236d18fe03186b903a20ec425d44078fde1d048be8743105613ec9a08063007e00540ee8b41080e212431f8c53183233446a3804b01a60ec424d8d24880f4d0426585b10b7215f4203867d0906333a31fc063186e0ec43a9433d80c6010401381dd168231c4639825b8a2a3f8c10a409980c602840208027002607745a08203064a02646388c6b18be329c63988f70a2a085419e85b70e7a1ce49b8854d0496318204cc15900c600fc05081dd0d72074436283b1097a1b2404c8c530ea6315a04cc63f02e20264799825b1a591b26031803f004e07746138bf1193a322464c897921251b1661b81588c7f018c01f802703ba2d0469c8d351816311469e81db8b5232920acc15902e23d320acc063008207740b881db03a2130c0ac863f28ed14d627d80e68133026403141dd8a6a018c36281dd0f661b245f48c1d07620c6c60340998132302a364c8890a6a1bb461286c50d9213dc5a0804b272a08cc61948898d8a1b2427b8cc316811b263d985350d92315a3d9c1dd077a018a364c6c503ba1bb403180c9077a0ec46398eff1a51077629a81d10dda1ae425d86c5224e005c031850302e20c9436481dd261a08cc1ef83dd0f660e8428f93790766184c3ea820f05221d143a093410e361c14388917d119213dc4458be917da22245fc488b9116469c8af8c4d0cfa316a464cd391a96315c4648c7291172d046168c61196a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1092128c75304a24eda3cdc4eb228d157e2af8528880f0dfc20344f989f21e6a41cc4370dce20e2455c6532aa12296048824704a91a4e8689483205d135e34985e909ae193244dc057044a077a444cddb11074d746ca46a180ea0d82347c01705be477a0d7c24d24c206ba2d0c233071d14f67198fc71d4a442224ecffb00cd0cae084951481af0cac55082c10b42275406b8a9d05862a5430284e30d1d0cae54e8aa10d1e25a42d089d503d614f4195878f0f0e035c22086a11482127462a827f09060fc466a8aaf247a2ada24ec68f12d216844ea81eb0a7a0cac3c7872f0f120c7424e46a1908e035a24ec5a113aa2ab408a849d01ae11044b481eb19363154520847303821be40b48483155d1a3e4b48ab107d22aca29ecaa10d422ac404880d708821a3c37388af193612f452081cb06222e0c9478ab70a7a17a467394508d43229455945d38dd6470a2d0caa101ae152406b8191888e343417285a5071e174c144920081af035c4b48ab307d22ac40fc8aa1012222bc91980af091e0f9c35b83cf154e1a841aa872681af2acc4b48883148222240c880d7156e2acc54e896911421e3444d852f15422ad410d8bef086a24f455640d795662a744b488a10f1207c406b8ab50dae2a841f483111562226c1f38aa712de4ab45568aaf093a17cc6e884790b42041a44dcab3153a25a4450878d106a2ad436b8aa107ce57d4553896f155906464ea8ab311122a8455a86d705be2a744b488a10f1e1cbc520889b11562adc1f483111562064422b848301e611cc6818aae915702444528ab1088606445e491b90512476a452c3e912d1226e54e8a41153225a41f48ab10322115c0798473065d22265508a9d15662ad44b482c9058a275454a82bf11070fa455848018d464fb439a8ef48fe71284267468f953a2a64ad4830d09222ada2cfc56b0d7114b61618ad886b345dc511422ba8060134a67421b845608cc10d422b8dca1234445821b110629ec3f9801704562fbc31a93e5089e1eb4a54860f0b8e14843ee422b97de1b94246888b0436220c53d92eb06b2005417886970519086e2c6848d0dca1a7493c80171116179c3f987dd022e255c2f485d50922086c400803f2872029c25a8cc9086a0dfc1d384272b9214b4117850d0456018c262858d0b3e2be45e193f71699167e262866f0d1e222444d8537114e22942cf48a7967e0f9c4c4468fab6e2d2434788a5a7ee46242fa83e715cd226e6f39099211200b49b748019002086e24686e50b1a49e400b888b0bce1fcc3ee8117076a12d466484bb04aa073c2b6821b11fe389a400c58d1001226627b9223042514b693c852d0fb9222e24695ba842b08544a348899efe3e0422a8f8491070e1425a487395524822432c01114dd21269bb8f568fe7161c24685090d3d1f9e7308e751f31017e02f90ca8fbb017c45b47b380be4bfa3d5c05f1f9d1e0602f90508d17017c345477580be22fa3b7c05f1cb11dae02f8a348ea7017c81b474f80be2e9220cc05f083103a602f80e883bf017c0ef458380be160a39dc05f1d151cae02f8fb88e33017c38c471580be3402384c05f28591bb602f87e68bb3017c2ec46cf80be4c8a2b2c05f0ac915a602f85688d97017c50d46c980be2f2a317c05f0c5d1b1e02f88ca8d8b017c44c44a180be1282360c05f0e291ae602f87748d37017c45c446780be119a2b0c05f0ac115fe02f857e8d2f017c45a464180be22c203fc05f00fd18fe02f88ac8c6f017c45545bb80be229a2ccc05f114914a602f889a89eb017c36541a780be068c85c81a70941130e1c794388937343c96e94331775116e87b935d1f890d5e026823e845714a411543279f364d74854432584ca5302155c5e70bda1262121c1fb0e9d08e6449953f20d1077617080ce83b74de436341d1a536166207ac0d3032603d20d9c67f1fa1047e17484f70d06155418b87810f06454c3a182430006084a080c1b31e3e08c408f8f1503a20ed408041d79b1a33ca080cee503663c7c08f8f151afe3b5401681011e4213dc78c81d707023c5c3d5942e83af06cc78f811f1e2a579c0e8ce3f1afe3b540808f2124361d1438881011e423b548c8800909ee0d720d9ced51afe4ddc0808f211afe3b547708e3f03a23c742d484f7023e3c543a0873f22fa452c9e79179284e3c5c2638ee50aea06cc33e837f200e329a0e8c1011e4216a476a811f1e2a040479083b1077e3c644758e3e8393005c24c824b0cca17f20d9cf1b02023c841178f010b52584a0cfc4f5271a19ea080c19f049e094c080419fa4fe35fc1188ee500960f0471f8ed5005a032403287030e1a41641278ef0823f4d7476a411b802e1b8c6718e7923fe1baa067c0170c0a2e1466e925b044e17ac2f28cae81770b24111409596ca0f9c5bb404fa5e2574c04a895f135a26a443989690366164c1e880bb198e115c4c48f2708e6120c91a89a50f1e1e241a28ac30e5e1d5c681826104c600c4067804f0e110256ad892f12ba606f40e8845708e6120c04a8a83150229845208a8514fa164c328904d057e292204ac0d7232e1ad436695b1037a079404a8b51178a2adc5e38bbb07ce046c8e8833314a60b1477a8af482372e7c4b78bb302d202cc0f2878f0392047415f8af4812b079406b91970d661ad436695b1037a02545db8b49155e2ee41f392350166) (ReplayFast.packedGroup 6 0xeee00b83ba81d30734074486190c2350c2bf42b784e60ada56cc6b90bdd2b1682a8f8890030f7435e922e8c1b18344004735aa7a547cad2860d0e692b060a080f08f5701043d54ab7a102185c8424ab58a920fe46f68234956707e424791ca956309541fc95fa955f0cc48e789ec955b16344a54aa9960a27c41618ac0954f1b9c5a24aa1aa7a1bba54ecdc726e92a6612383029247519c60d8922952b005c812499f933e4e3c6cc80291ca9242e1e383c90b1a1252200c5c5080109feaa6827e87c336949ae8e06804b127c012874b06e6242c1f04a8587b24094071925894fb073cb024a63aa9a0a3249cc3a125c50b463ba8254855f3a742768e830baa24e4729828f04ca359c0a38e81005a1a1497e943d0e8a1d0c39f82d10a2201243828777229601a4167961303e20abc98891ce875b0eb4ad94a498c3a52da521c14101cd29060c38e22946b18d41c28f770a3e14746e3821b2b090eb63cf870707591bf637e9472945f43346e342618e661d6c1304881839a076489a87aa90773e647ac8f8f1f2224546cb47f198ee0e2a3ddd2c3171d1e96228947703ad19960fa864f14c50e561ca87a483af075c6f1432fab624c320ebc665065e423c0eb95e726b1075e9ac87bb21221994126900b0aaa0cbc8478f8309ee0e04118907f03ae3f723ddc2530ccb1eec197908f1f063a241188fdd0cca1fc41d990768f773e0c7448009212119967448f830192012c3dd9086865f19948488f83005a3b849bb8e890e8a1d043ce917d2356502419790768ccb463c064824f1f0655ac805461f805213ac74b43978a2a45e49279408865f0ed4843427184e23dec7c08f671b7a0d3a138c21326ba1cf481a888120e907fe1cf8c0880c32f0c5a682c1293a0b2451289ab00c22ef415f95fb0a9608c48fb8273164209943e5868f15021df41384061a93a2f0c5a682c9144a049416089a903e21b6c0308baf29ae183ca548b2101ae086405981fe84e34fe45e24061a93a2f0c5a682c9144a049416089a903e21b6c06b80b300c23bd491c8b21043207feaa58a810616059cae881ff0f121a9c45b406196ee1ad45e1842908122d341648a25293a1a8c09282c1002e1b84aa58a8100c21b0c35d84a904e61014590830b23d611dc3878397176d01865a68bc305922894160828d0a8e005c03082bf1a6204b483482710e1d01865a6854917861b6c4d4852f15e25274197842700c220ec3c88340865f15245e18af10bea52740798b4d0db615042a389a903e214bc8dc866516420424540830b065e54e4239878d249220d45de861f08f617545178bc48ccb005c51a83050cca19a43704a358a92005c071810b170609cc47886e10ace1b2c32e8017104a1c3a517c09116e1289e01d8ac4806f00e401b916e943746c42dd49ed8db61b545f149e7806e4f14033431f863e11aa406c01701f501de03b90d48a73362c0cb8e3080ef433c4068100808f011c03b853893c300dc9df49dd9c92486a251cfef1bf23e747db90d280bb128c00b95e7070a0e0401f80af014e0b7c118829502060172478cb8324c61b82251c3bf2bce23c41c2803f094608ccaca44a3a8ca1c3a02ec025021e128c8b8805c93ab33fc15c48f18a06579c1c08233007e0a3c1da8590901b3e6c40690c290f3140c8e292310a95218668e857e8aeb1d243b08c8d256d13f627b8e2287eb4c943a2800b10c103c62ba8e3d09fa3c0c07883b51e0d03c627e8f0310f2140c2ba8e3d007e0e4c4788f0d07822ca4a1c8f111afa0574785838109563c141e980f10a922e645f78b9f0cfa329ca2993431df23c2406e845507e903c6569946d07b225541ed8017004a15640ea81d9261603c4321955e91e313f47818575077e38f243cc5751c7a13f478183c11da63c3c78885a90aea38f46be824d005a33c477745759afa15d478880091da515d627e8f030aea3c3c0648ed304623b8c1d9804b1e0e1eeeb068d8711e115d676984f10aea3c44517824f1ddd15d67708ed289fb4d74769407380e613f443c43958aa61eec3d8917d07d60e5423a85749357005c26884db20c124565fa83d3122a1e922adc55b0a4d268e3148565115d267e01a802f0076357a4c0c3831eed002606484f7230e21343a28009279525d6ae1955e92df1a3434884f4825b089409648239046277219ec11303260cf240acd1d238502fe1ee80bf102920be0e58d10904f1b9492443f981220952073c4ed01cd001627d85b70fb21154413882f0f861d1c00283f88c5f22a431789698c2a08d24abd27d21d9251e1ef81d9084524fe0a08c82927b00b4abc492d8152010a495cac1211a2b72406c037101924762278cc9089120363f787450e361cf43e1892d101a11e48b3490f8d121a6a44dc053113523de01e822502621eb403f893091eb00f405795668ed718841b4844e85e318d4178826b27de1daa475c427214906f60de90be826f06f409b47d3837a1f4a473c1bd229923860de92a2919706f452148c9837a24aa45fc1bd262522e60de9336916f06f494e47ff837a1ffa38fc1bd0e3d1cce0de87328df306f437c4729837a1ca2358c1bd0d6120160de88048ffb06f43fe48b58bce17b42ac44a592621292248c49108a122c65ba8fd316f522be280863f093122b61bf92548a37005c28d455f8a361404afd855f0931119e301863308ce)) (q (ReplayFast.packedGroup 6 0x57a0e3c14d1fca2a020e0c44b03ad033e2a480ce829b098c5e28b4d029a2ef43878b770d1e28940f481c7175e0adca1284730381071e0a68bbd16ee1c3c5a68263178a045421581c703d21dfc079942508e611d454d82ed176d07a65a6813513520b24611811b1785071e4d487210e461f343fa81e916822eda0a6c263178a1a3c5128b77065a2f0c14d8baf169a0b2436a89a903e2245c48c83410f1a1e4439187cf106a1f440a6804d038d0a6e21a95c284c72ddc24980af01224b020e0c47505aa2eda0adcbc50da626a4188815b0f1e57420adc47b0fee47e45bb84a90e1e005c0ad82632631056e23d87f723f2109c4d48b7709521c3c00b834505c62ebc42f81c1003a2edc14d80bd817a41a40ad41c186221fdc39791f9038210321a2c12710a90cd63fb878723f242cc2138baf06ca302466f839307e211620ffc1ff0e1d0c965de80170e1e2ddc0488325176e0e7c56983a7078a0f2c01f835317fd0c9669591e5150107ce254870e83d31fd44d481f3073e035c19180b30e3e058c9148bc503d20cd4540847310020b54409840f175d0bb61cf880085ab0d941cf881283ff07fc5bb42b7895204d4a4a931916ee005c38782638a922bac17641f7969a035c19189a903e202cc15b8a25155a2f0c16493f30f1e2764540826303ee070a15bc2d9169a0b5433780170c1a2a84590894b00c2477c540830b20de46647bc426382c6059ca628b2083ef2f0c16481ed038a06fc08a8baf2952535c307821901ae2c8418595390f121d5c45b86a704c5079e59f89a883071e343b6878f062226a40f8831d01f6060c5788b3f038604545d794d70c1e104459041838f1207c418e8113167e1be207dc16702d22c845db8183188e0c9457840cf9352005c30981f7169a2f140f880cf01f61b545908333061a1e248368f7913de13c439f914b0a66144428788be81f7033c00b81f7178a184c07d8a810622079a07dc1dd15e2033c4d481f1002e07dc5e286d506661e243ab878d0eda035c0598b7709da2e6c07d8baf26fa4b9207dc365255603ec55a41e7a0da3de44f788d70e7d033e4d480d7016607c400b82c1019e018454081f7178a0c440f3923518461e2430281dd1642194c0b388b683ef135c5ca41e79352035c05982c100c207dc57881e7164208d491a87890eae035c578821918ee09744688237175e303c08e8345176d07de4d48a4f19c6167406b4061819e2a041608bc300c2527416486db144a04944d480d70a262f142ce91f7056e09940fb459d978a48d43c4875701660b6410c822504ba08dc5e286a3002e4fb4590877d04ca2f3403590690b2b029c12a451381661a8c16c81f1002e18343778b210616059cae8878f0f121cbc3ab82350432097413182370d4e095445b809324f211cc92f44eda6fa33620fbc77d1641046e0fb8b3f023507de16081252a9607dc540411b8582308c51282c91786181406781dd15022c840b3830b08222f142f4953d023510460f88653065222dc3c4429ba26e2d4a0f3d2350f12079c18e877d02ce0a6c37c41f783ba18145279201164208c4132877d0c9a2f12067cb4d019e1a3c61140cf9352035c05980cf1642005c16091df144a27641648bc517860ca4302878928b61d5c5a28ab516ed033e0fb82c11846289406782c91785071e36a831d2bea10446e885f309da4f5428985d7100e452c3d08739038e1fe42ca8804820f165c91e8455020d02861e08507077a2dc2006c09105be028400683bd14f60f0428280170b3a1634a4483b305c206dc9a194771b8e32ac484849b1f7a3aec40f910c86eb104c1ba48b38c2e231a2cec0a1012216740068a7b077a06dc4594b7393f21df44f848b381421414048859d001a16341de83b3050e093c10f82e126860c7c10588b31329036e28a80da96e31f5c0db4b658a060e04ae24b558bd258425a9d5b10e1d22be07982948c4b22bc3188624969f024405383ca8f771eec4cd40f98e3a03e22afc0910b1a005c2af853f1b8d157eafd85e50abd1f16084815c88171f1420543f589ee05041fa9576968f0ed41ec48e1822623825a2c0a901462b925a0c47506691f460f687d127e52cfe05980d696572cac5df804f00c52cae59583e929392c3e24991e485a301fc1684b0996760c44538466793de19ec9838f288ba7198c33385d2930b13dcac94935961e2c22487c355130a555a1bbd55f03ad0dd61ba837709ba32c2461c51f2bf51f7e28e95fa830b06142504717887a10120e8c1d124111b8e11989348bf71b8c2f488c28b2f48d43ef922a87ef0f9c2db84f30e2e46142cb88110ffa1f0c2fd83f691b7005c487467984e6224ca9f812d007a236c33c8516963b185c6c84b05820a04241a44afb803e4fd257cd3b705252bd619c84ed286d14f629e912095e7005c9ec930c95db0e8c1e449d1a5aa27440eb42af9d420abc74c490d85ca1692306c60d1de919a6334890c95cf04246864a9989ee460a4f6c12f26d5055e091815680bf180402f49858c0e26124d5c6691531260636f89ec927b147c4c0403b807624f2074c1d901d1007600d801c873313541cc42d985b226aa46ec56909311a6600b86988b07306c2c145798916237226cc4ef0af108361068e728833350427a420984121062253c4d9094d1dbe280876e95bb00bc41641c183ca07024b5c01712d5) (q (ReplayFast.packedGroup 6 0x2640a790690462032a04cc14901e6140400b893d020e045c09485e728da0f442a080e9146a157c31a852f02b6026406a8d4902be009c01e9165166e12a406483ed0f821c1c38993ae82bf179c2e385c309c2005c21385d5201e06ecaa78281106e2c4452b84c50dae088c8ad8a4b1599056ea3690b9021a007408986b7246502660a480f30a02005c49e8107022e04a42e085c70b860f442a080e9146a157c31a8c1b02b608dc899824d1706496c1e78163045a11cc04c84c5129226f448088230192067499891ae82b724f408381170a02005c094814928da18d41fc803d03762caa0a4c1070a0218d449e8117002e0524094409982b64d746c78d9b0132364a0adcdab1bf602646e441498bce0bca094c9390dc1045e083811708861c3a08bc233020e15042af80170c6a109c28085d50a5e045c05d82f309ce497205dc0bb1369045e1188233022e041c2a0855f002e18d42808255015e02b41a48583025207f42598435096215a430887dd0bdd046e50b844c817721b407580bb22d1045e08b86350a02046c2f78569095e1ba208dc117020e15040748a35002e140434888dd049a158a08bc10701d228d42af850102360f142e39246820f18d445d82330abe052431a8117002e0bc47bb852104d624f4280810682933ddc28e80e9127a2a1a074c55f002e18d428085c52686052490c91e301d2117c08b839f0dc24c320a4c5010c6a4d0c2af801702920e14594823304360bc453183cb029b0e7c98641498a0218d49a1855f002e03a40a49279079e029c05685f9049a2334a8c41498a0217142af801705e20ee42a080ed9dd20952074c5010c6a4d0c5c085c501d224f42af801725c60f241e282f109121234ae4843d192e07f400d80ed0d3500de01b8ed6823715049424113a68611349db900e820f49cc37284bb123a073450b9305262a0a3206ac0d5111229ec07880c31bca041c1da8d65032a044c0eb815d0956046ca3b95c314d5041e061888901aa041c31a8b291eee371c34583ca820f222406a80c31bbe379453d850103ae0574255814916ca152c6ee80b107a62db45b48a07020e10b45b3414981aa075c0618de50956046e62a8b74818722241df80c28227140431a9255146a00549a18c9713b2086c1cf87fa81ab03541c0888881ab02444418ddb070a044c6f28de91b2a13dc08d83b501aa377a08dcde91b2a13dc6f28dd90d06075c2558d650332461c3a287eb0901044e4418ddb1bba02446f483b1077e377c6b28897046236a2083cc5516ca235206ac24d1bb236d44f086830ea203c4067c2891b89030e6b283bd076237a46ef831b1b2902f60678b55019e02f458f80611696269c0f880171782450432980c302de2ed4057848b05c203542ea83ab0ae2041a06ac9b701aa494443340d58cc640e2061c0cf015e02f458f8bc122822d2c4d383290f121dec976826502261e3439180cf00c2046c07980d5144644d4120835901860b8474140d5963e194c19487890ef60be411b878b10361b7c23980d52611046e5a589a706521e243bd92ed04ca1e2c40d865300c206dc23992e12381044e0678ae716e9041e419921c819f2d2c03080bd163e269c53f87e30f121dec3c7872f02ce2d8c0f88017019e2f049778265020e0f9c56181a103362e645da847301e60e7c14985eb0bca15649538813281a0d9c354410794fe02f458f8b4b00c2269c3f187890ef6033c5e092ef04ca194c5b181f1020e0eac2ea8022820f024c53f80bd163e2d2c03087e30f121dec0678bc124ae08dc06ac57104a9030e09a81f1063a2bbc1ac81130df2030c0a440cf9696018405e8b1f14fe1f8c3c4877b0f1e1cbc5b185e902ce1634add8aa508e6192c8fe826705ed02f65ba80bd019e2f0433080911549033e4d38b4b00c229fc91a878b10361e243ab878f0f0e1cbc188866f05ce1b7c0f8831d1222033c6078bb5093612542cb923d020e0c2432890171a0603541fb8754817b02f45ba89a716960184048811b0f121d5c067811d815e095208dc135128207741ac40cf846e46bc06b40bd96ea005c5118b53088e0b8c42f801d019e02f41ee40cf874641a46864095888e2432030cb4d019e025403089a90236308a067c095019e018207dc545196d02564d48095175e03ec0ad8bc3038e1e3c3fb814d167e04720a6c9a9029a2a040f28bbd085242cc2398324823b056c5e181c70f1a1db43c78095175e03ec18e89a9029a2a040f28b77057e2bc408e92b1038609940b381691642311c5db415b81f6033e5bb82e5019d03ee07d8bc305c203ec5e180cf16ed03ee512831d029a2a040e3878d0f1e1db407d81e703062f1204ac31d029a2a040af8a25012a2f0c0e3878d0f1e1db40ad80fb0305056e04a8bc3038e1e343b6878f02be289418e8bc503ce03ee4d4814d1502079407d82d302b5079e51289a9029a2a040f280fb03ee056e578811303ce070a04ac095155a2f1204ac6030cde056c5de809505c2138a04ac2e1135219bc0ad8bbd086e1b9c0a68a81107a1e2c40d8603002e20e455f80b90baa1bac1848bb70ba613d42cd809482bf057c0f4815b2b622ef20adc14d02b62a020f4c2e50bf5057e5e181c70f1e057c0fd81e882bf2f0c0e3878f02be2f0c0f4cbbd03d207fc5db41e99352053454081e508ee05a40f9833516ed057e21c812705be) (ReplayFast.packedGroup 6 0x75c4f280ad238d020605f8b6500ca018c04c8bef0abe005c01080510a5e020404283550106557c93c8626810b0204032806301322fbc2af8021017e0144119826b2bce51dc53d83cb1a0e075c65583af137a49bc93a4081817e0194031809917de157c010823100a208cc5c0808104d6579ca3b8a7b24ea075c6558b851379020605f8b6500c6005c28085e702510196031809917de005c28080bf00a214bc34684890d2219040328b6507620d540408083116a0f62040c0bf16ca1404031868d0d221904010805104660264040955f09c223cc8f18a628107175405d406580c602fc04c8bef00a2175429780650106557c05d80630a02026405f80170d1a1a4432085bb0abe2fbc2f382ab0712124c244929b0ab227fc4854065817e005c02882330132075caaf80650e1d020e00b80bf0462014411994a900ca08ea040c0bf00a2026428086e10b8a1d4caaf4065817e02642808065071209aca7f89f3128d019628f83650a95018e0408065002e008405f80510466026428088bb28a617bc9db82f30462170c996824d07120c0c0d380630b9102060328017017e0144119850128a609341da83c10462275403180bf0a0201940578dc704660934a29896b04620f041da8b6501aa356c7a18a5320264da427b8fd91b1a4192032c0bf0a02514c00b8021017e08cc04c85011176371c9a185ef276e157c14685c100ca0e241e7808106da541c85c888d08c6058a040c0bf00ca1404119801704624edc99680bf165602fc02882330132075c59b80d52abe352406495c31e4d019628080bf0bde170c11988bb0abe4edc6e3802100a20d5412a92750bfa521caa74021817e0204028850104660084041945304624edc996806528da08ea041c55f010a020c0538b4f011e0952042c0650132020c1c4946d004214041de83bf0d1a1a442dd825504922372041c0bf0abe1404a7f826b0042004caf288bb0ede0f1404283ce81030264040823300a2007c00980bf0a02570c5f794532a9d020611980510132075c05f80b52abe0214040808300a20194010801f017e026428080cb28ee0e241e08a39055a325c20e40b5813208cc0eb80650042007c00980bf00a21404aaf80cb01d2325c3a983a9049202d2074c65f092d019605f80650abe2d9404dc0a715d9019605f801910fe1b8c118855f16ca014411980990baa14bc11d81d701aa01944da916910da03ac21780e90bea2bf457483e712ed0196091806d0256267c59b80c901361c2c378806500963f6c5978fde8257007c65194f6817f14fc00b87d502920a2436791490c6218a42b2823304620ae42f285e90a9229ec2af80510132140409580bf1936306c10584cf20ce0684570412b802e4c3499e83c5175a562c09583488293060c29f855f00a208cc04c88bd02922cb427b80170faa08443678741033645f40f381c71531079e31886290a7e005c3ea85650bca08c42a482330132140437188fb175a0734935930c838f18c4314853f002e1f542b28549046602640d0916d07d233820d0c0bf198d066e69d8af6829308cc04c81488307060c254854900a208f205fc017017d060e0c180170a7e1524314863100a208cc04c819b142102fe42f80be833749ac0e7894d07ce281c3ea885f0aca0f720c1c0510a92283a0afc59b07b9052606a8ac103ad048e0eb80f102821eda028c2330132057402881230c62005c11980990a7e05240af85291346174c98a8c352b7d057e0a48051024614fc11980992372057c36281fb2619057e00b82330132217a0a4c12300a208cc04c801722e256c46e6930c82470144280801704660264135854b27de53fc45d851f22e21dbc413801724124c32028c017046602642808149021215240918381008246e48b8828902be09342af8541046247dc0d0927b030617bc0818b8321be023c1e59381092a12a40cd8051038e36cc6c78dad063635820e3c135038e00b410787450e0a019c24e80091cd1071e7a289911c95014609a823300a2071c0e881e70052394472d87631c9d079e025806708161bfc72d86a11f59074601686f4838f012c09a81c712521bec0648eb2838f395c4c88f8e80a308cc06a81c700a2384c6cd8e0b063635aa028c2990ec601441e98e14838f364c6ea8d630636372a0cdc13503ae066c0e381d11d7e24a472e41d1826a032446c89590539071e6e78e210ec638320cdcfe71b5e264473541838a02139c0cd8182834302641199171002e14041c38afb0492437a0c1d27b193e060a0cdcbe707b5060e272856d07961a44365876e82bf048c1c081490466026411891710082005c0af80a70206437a0afc55f04a9048e09185e7013208cc8b88501020e3424387415b8ac60952091c2330a0205242a480992372042409184730bde4d0c2e1846d08ae126a091c1490a92056c118855f026a057c1198099029215248dc85410212005c280810302164edc9a1870902c6481409191970d6e2a241c441638a024d0c2f780170dd2125431f9381073e0ee427283f882bf37cc7f490cf12523e5a0adc233013246e408485010206042c2f78b8314ae25640ad86b707d2465c547415ba76e026400b850126861c242f782330c7e1ba49028123104a0c3a0a4c233022f02640ae4107802e0742074ce4d0eca4fca065d34304a102661198017127a041c08b946d0292)))) (q (q (ReplayFast.packedGroup 6 0x175433e869f1359020e0058f9509560e041da8945010603de0108f9c81070ed423985d50cfa322c5e08955173d002e6cb800b1ca60f041df83b51f363e5c07b837f070a020c03440f78016394c1df8f97200e3e741e08f9b19160df2041c5a909d63e447c78945072a2fd2005c00b00fb09fc7cd400b8016365c049943f00fa3e3c1bf808280fb024c00580691b2e16a4275943f00f9020e03485a91331002e90c80931b2e020c1de800a810702647ce92190126365c7cd8083076250fc7cb81b727fa1a7c33e8964810702647ce8f9b09e648640808503070a365c01480931f22020c19d80750aa63e4c07b854b03362d942868f452b32080c6c440f781323e74309863d10b63de2041cf9b1f22154c72980f7280a0f4404189be81ef03e47298f9100ea03cc01487af0f621e8c07b80d31ed2101420484131f1e4ca403480991d2903e6025804d1e8a1e4c7c740f79f220cec3798203040e3d147b48793080a3e3c2049329046201a2005d3fd036e04040068f79027e09fc7c68ecf02023de409f800b013203e47ce400b9ef204fc03484ef001603da03ec029291501a603490d104fe50d2034cdf5047e50d41da8f9909ee01a46fa802d04261d048be90bd230a1cf48aa8feb17c20f9c9b1824d203101a66fa823f049a3e6427b8df5005a084c3a0917d0e8a1c1439e823f286a40648aa8df5045e41b41da90bd00fa4d8c8c2836107ce0bc485a806906fe051c863423f9f32002474e400b801608fa178c3d107a6580c85a426188a6583a11cc14126f507b6416816f898e1f22096c32304c1048e14485ed02450316595816f05820314139812d04710316062816f16560b040f6899507d201820f6c6a305b2005c1ad899716262e24551859303da1e243ab883f04321f2c11a85f10d6a1aec361826b0c4a22fc3558b8c83db265c3f1832914da2c3c5c6416f818a05bc16487ba82df08f4062c31d05e2013c06282c90db628544a6816f13e2194c194878913a61d5c59582c1016628442c98b0d0ffa08642f994a9141505be02780c50592284402782c116560bc406282c9129a535c49b8a0b0be6285436d831d07ce164c50392ad141a19443fe8789246a3fcc4e140c593360bc45c980c502732c24186848f03f24a4458a40c5809e284c1788b930daa07b459582c106621e245d492ad170e194406292330d7e1ad4a828b1502de22dc0598936818b2e1c5c986d503da0cc43c4831d14e2313c0b48479018a33dc09c86f885ef089411cc01704710bc64ca82f1002e2cac246821b2506073417b85810b0e25f217bc01716560f141d0897d0bda1a7a178cba925e20b2450883e7140d07960f281f114b90bb633d820f13de00cc75642b783de0ff2155cb2b05590a468f980dc84ff16340c1c0910766005c283800d1a5e060c13f930d0b0a0a542e386af0ab24b8c0588371056e426a13fc091077a141c3da8015002234bc0c182ed07820ecc00b800d0b0a0bc417b945305221f54343827f0dce12ec0e681cf14de0aac5348531198e2b8217bc0911a5e003414a42f1801a057422282f285db024405042e385ea480a16dc44d06ed0b566978182857f003411a4291863e1ab49a184372781060e006828c83030a3c53d828c806300c47b98021006b003414740318b1a003414782bf05223db403a8031077a3dac277803503021e543cf91550e2602449a68c87030e093c7aa8f6926c60f9c51f4031852200c4768809303060f1a148c3b3076e3dac7b8803503021e7c389824f1eaa51ec7b440319b2600c40068f67019204fc03487030e0e1c343cf94731ed60ecc148934d1ed90afe1298e4e85230f041de8e4f032a3dc204ac2e5052215241488447012a48042ab4291812a0afc0088041052248040ae88d305aa10fc1978d4507bd0b5635e86b712d10a4615f804102ba025404c8290857f579404a92010f6a4954268853b065e2dac11a409585aa0afc144809485ab0afc02082e301c6005c3eb92f5196e539c21f832f12fe4f6215fca21088e0ae466b940c857b13ec4c242b985ca0af42a482b8857b0ae4223864519260af414483b1071e45c41ee82351182480a15eca5905730ae415e864514f6057215ec2b90a061f5c0ae42b9887e0ae490c88d32bca00441d88a6f065d0ae621f832f0572234c15e83b1056d0af629d92550762219215cc7d714f613441d8853b2b950ade1ee95cb1742234a156d5ad0892075a155c2db05790a762c4956e81f303e46a6429b8a7e191214ccb17083a458c20f860b03a618da133ca090a5a2cca131cb350c0a008497942239a1608d20ffc14f02a21dd444d85f683ef0dfc0879537160e11320f9c4eb228a38aa0f4cc35110231d206ec0dd0b7d079e66e8b10838f0a5c63b41a180b60e3a0cdc5030a42152a0c1c09114f5058e2aa89f482930504892412ba4ca13d2094d1b115b1048e15d8ad1048249e49db40e985fa0a3a065c61b028e0b3a05fcdc7045902ee25a8a7d096d02d68d687b4810b094c7428f7b049e402405a87450e22021205ac3f3283241f40109078810b41640648dda81070dfc1ba408189e21a1426485de80cb49ec499406396e62852010c0650abe02041e28021074202640318bef0e1d0086010854100c6014600b82aa804301942af8081079e018c04c8bef002e008428080bf04620144119826b28ee) (ReplayFast.packedGroup 6 0x126c0e0835910a646020e0c58d029a126c24a821d2b5a43b2039c58d030602440068235102e16340a6807306c60bfc1e389af077a112c0e084fb192603121e3c203092a082c5ea43bd8122041457942ff801a08d4127885300d6149411482fe86c7080c086810b092a112c4ab42ff849e07bc04882fe80e7024400682350b161614129824f0b1a0bcc02182950bca0d84292822900e607bc17fc3fd261901ce12980910b1616340a68129144201cc58d930c85ab3e8487a94b721b10ab60558c0c843b0f54224411b8c9e046a0fac3e5130505360fa800d049e094c04885850b16303c10e8235029a0ab40e9840f05aa11a4232840100690b5617f82d5078d0ab6237846b0b9a119453b421d8b0a162c10e809103ea008429f803529de05341b1421d8b1a02442c5858504a607d400684492b5a0ab417987d721da2cac4589135081d07d60fa83b7188507d61db8489001a0ef404885850b160da425381f501ee179440b8387261907d60068489076e0ef4048858b0b0a0da4253848b08e600d46a19375080a11c48dc84270a66152c10e811b83ea046c332454b94ae2a348f58a648a67193c030821d89ba15c49868edb2b96163ca7a88630439129ea6d82f3094e01946a18470877b122c1e183bd091201ce1278091089649f4299820b202a3e5474c8073214514ce0488533089649f46f8453381223b6a296c22700d514a600689e503ad148624d91808a270f7c986440d873e1032288cc2f268a18621c4d477071256b2287c9b5059245a21d4c3a90929141e030857101d6556c27dcadf130d13ce0058f8c89db0d5455544e797064a3c19444e5864602cc39444e3982e253a26bc95f135a26242cb89a4899f25649d68bd4861f24bc8938e631d663b1c6ba8c3d061d046e0f8896080770cc41948d530add00de513803b006d005e00b811a85e3005c17844c9802e4a620ffc01703fd044e00b81128977005c48744b3802e218224fc01721bd127600b86788933005c4914497802e2a12012c0170049124e00b893888f3005c5754477802e205223ac01711e111b600b8f2284a3005c1284463802e21ca22fc0171169116600b90b8834f005c0d34453802e1b8221ec0170fb910be00b900e885b005c834442b802e285a214c0170ea5107e00b8926883b005c3d3441b802e347a208c0171049103e00b897c881b005c47c408d802e0232205c01727b10ff600b8ce487ef005c4b3417d802e05f21f8c0170e950fbe00b873a8767005c4f943af802e4a6a1d4c01727010e5600b8bac8713005c3764387802e4b8a1bec01724110dde00b86c886eb005c67f4371802e40ca1b1c01712110d8600b87d486b7005c42f406b802e01aa1acc0170dd50d1600b8688866b005c2fc4331802e139a196c017093d0ca600b8498864b21340ca43219976457a18fd18b24690c7603485a92ae106760b4922b247e067218dc03d2b29070693e81c0861f5294109430da406580c1b58378859b0b345e340f981f220e208dc50926864edc08d430992e20f9c56b42f195d64f620cacd9721060c3418480211bf20c3c6b384f700660bc408087ef0e8a176c0ca909685e30c2417882331bb10c3e18480211bf2175402e430980d20c24841827f1bee09344ee8d668613420c184830d84fe37da184c0691b6e15542d4936885f300b438041959ace065448342f19b2e48646f882f11be612ac020857105824bd417c80212b2a37e434f845710d50be697a8381243237c46f984ab0a0615c400b9465021227645e0870f017a19f42bc955f1bf24c5412842f1877e0ec46b3831b1bdd0ae630e93fe847f02bc0da4239878a238c1e7420789e213ac7cd41e583d6079434789f884073f545ba40f980422afa07bc0210469039619088e081bb0e74125406380c6270a041c0dd0e6e1d9c3a182131eb615547d2407d8a120bca015d3672349002e03e80f7004201a407c8f97010603dc010806909d629ec08080e51f26002c7ca8d970b5212ac1b18f8f162e365c015806900163e5411c8f4481ef020c0058f951b2e080c0348503040e0efc3eb80f7287e04045b28141047d081e04182068407020c10380f98b520394041800b1b2e0efc1d88e53287e3e4430f83ef1e8a2c5c7c740e58106002c6cb820301f2040402087d701ca29ecaf284d523b23bcc20d820728be10c415c83bf287e266a103cf9d0ae20bc207cc083040e3e742b880f905e30be47cb40f980163e540418203040e365c0a080f301f2282415c8b64840f002c7ca8d9702821424a1c9255002a325c1038f97091250fc9a1823f85722532103c5092872394c0798473047d080e041830902020bc401f92551f1e081c034800b1f2a365c18481010282080c7cb80830ae23e74779869f0cfa2e4c5108a1486133e3c103806904063e5c041857114f63e7417cc69f06f90bc67298f8f040e01a41018f97010603cc11fc195036e29aa103c08300163e546cb850300421f5c7ce81010282081c729823f01ee3e5a11fc57108e619f40ca869f036e29ca103c08300423e740058f95077e322c7cb84ab0cfa2e34b038a148407365c1d88f91077e394ca1f85a907dd020e0418069033716a403040f99f3a01a40058f951b2e040414a90c5045e3d12041c38101063e5c1df80f79b2e394c1d88f8f13b63e42041cd97010650fc07b84730ae2)) (q (ReplayFast.packedGroup 6 0xc2444a87a907ce52aa15dc3b5077e0f041a383a082d70d4c1bf816b0436110c22082ba8743002c0ca8069202e42ec2ad90a6857702bc01f82f3021e559caca80df183617bc6e385c105760e1e11680f682d70efc1e0816b1aa62d1c387416b8e1e0d4c05780a7049a0ed41df803f168e0e9c4098a95070e2b4c35e849b050205ac116839786960f8a1cac101027e06521c4c4792b4500a6014804b23aa22ca186c50f10d90b1e23b95a682df004400c8658824f56c406240ed85a652a2058ca3b17c60b1c5814075805e05bc56e4007813217a4003944b091a1132003c48d0bd2001c224845f01da0f6420b896e800f001c03a85e928ee56b4093891f01da1a3434a824d061a0142003c075077e17a4348868d016203b434a866f02be0e24a1d910f000e446a1c4d0e1000e43c20afcbd100c102c62808640800f0f4427b9159102220648aa8747000e084a03ac0ed0d1a1a4434a85e909120f242848a7b0f6a005464b807528ee0e2491d815e80eb0f2428487b5002a0f2453d80b1224e17a443c85090cde179c22f8051070e0e542a68669162e458c34b83971d7e444482b8e2d1e6e3f047fe833b00ea49c21cbc8991e963efc1bbc3971f5d03b634686910d2a17a424683b1077217b401080ed08ca0e8422f805106ee1b0422495ad00c22f449ae8ea921ae43bca3e90f088cb1a541dc84890ada0952076c6950d221a341dc80210bce17b41d8838b0d8203b2211c9dd1c0910867d2904b250243aa20fcda30b52369220ecc9100062b1459b80c91b051056025857688032a5405083a702990fce18b82e7267d0f5633f8068878f02cc0f588ca830b06148cf4331866215bc194436d86ca0db446d43bd912a50548a78e18876713cc7d3867f1f490ea60b38b0a873f13cc7c9919d02010dee1dc83a886c73ea47b089151f610d6e31f847c8613441c87f855b204109869ea8807101e1e843a393291012084c6c7411b8512090457140d5a61a158c1fc40cf80c223a416183088187046c3e280ea8113022480d400589d64f6a001c0cf1bd6220c6ed827f1bd20d6c6ef8553018637940ca86831b2a27848d280f1000a4dbc4088de10006455413084c0819f220c6ed827f1bd20d6c6ef80c31bca065406780f113c23652067c8831bb609fc061835b079637a406a8de709d6377c6f281950d0609346da8751019d0d6e0ca80c31bca220c6ed827f1bd20d6c07883b51aca0d8c6f384eb0b52237c40c8747230e36521b1c0c31bca35940cc88831bb609fc6f48683243203540eb8deb095612043f6874707e636521adc35b1bce0354457435b832a030c6f288831bb609fc6f485a9076a359446f88190e8e50646ca430d8b3615ba091c1230d3d0bfe9478360857f14fc3008646856f004400c8c1b03f6196210ec013003e104492a415582aa30a2101c00d04a907c6169849c83cb2c1492541d383e207920e4c05b0619035611980d48143134c050403180623dd20e0c42712e9060e2bf862e808f00b40234175849a35e20a6c01f039104be0c38a52825323dca5440a189c2124a039c3bf200e1a7a01ac59f06c100962c68129049e02840488585006a230c1ac885300e6003411894a9004212cc2c7843f0a5e009476d8506806b0244050812909fe00342c68021052a1f5c0398585076608c4a54824f004a4c349d1946d085a00d448184df16fe074c35e839f060e0f1a094c0910b1a060c09482530b161614039800d0c422cac0428b3726ca22240648f1282530afc98680730b1616143108c7701420ecc127858d08f20f6426f8b6b073e2e8c01a84dd02510286012858d00e6003405081d3039a076409381310122093c2c2858b025e0084593803508521fcc461851f06b632e491b84e70a4104be0488073014204c409781d9057e08b429585250a250286048807301425804211860700d50286050814d0a56016c006806b29d226320a6c0a111860afa050c073001a31d4050864509fe08c447d824f006b233401a40a18042179415f805b0a5614b4116402580e6003412782530122161405082ad029a009415f81e902ea1914af4852b06c105d6039824f04a6024405082ad03d2009415f814d001a1ef40ba81c106f6240a0f4c41d076e44d20e0c09104a6009415f8585029a05d41b085250c6622741bd85e501420ab4127858d00e6105415b945f08ce57720bac025057e05342c58585049e003401a8a55258e1194127809104a602841568025057e003414a81050382053452a92c70f7a01cc20f92cf120605d49ba81cd09ba18da0e0cb19159e580a012c14d04a6024405082ad001a1ef403985850b160ecc127802104620a5401a94a9118a070401283b7226a240c29184b2804b01cc12782530b0a162c1d9809101420ab40a6800d00420a5401a8231118a070408294a90f7a1074481851f096615745678024838307a421083b708390536129800d01221ef422894770b16161403986210a5101ce2c6814d001a02442c2858b00e6008411882950fae070415689af089649f4101806b06b214743748529143654fc32d4203812200340e089af24fa112c2c5807300420a543eb814d0b1a087410190ec843b01cc0108091001a07044d7844b27de190c26e858b052a1f5c1568035076e56fc2c8930c8383162c006807300420a5404887d7029a16342c2824f092a) (q (ReplayFast.packedGroup 6 0x5a4096418582a6026c5418597178d054e5338a9f16be2d5c4c7812782d202cc2c9812c81372f745ec8a8b06220c72044c48f009e022411a800707f206940d486c708b209240438775024e091408489d90136568c22686e902622e2c54e822c824f06940d486c708760fbc33682b106c20a3a04dc1a9000e02241fc81a5009e08d43638459010e023c04886090135022602782350112123c9864089834a06a43638459021a0414003922107e2023c54a820914dd013e044804f091e3d32044c04f091e0222055cb5d13021b745ad4089845e0b840a98055889a02ac387404f85c20a2c0a9800d009e086c6738f4d00aa01040fb4055800e054c027821b1e9a08bc170844d001a02ac1e484890ada080a027c04f07620154006806125ae0c7202ac28b001a013c1d8850b000e267c6488153183605541ce822f05c20b4c142842701e60e2c02a84a9090610d40448403190209542b0810707a22f6c2d882e7069a049c0c28479076506169ae834f08e21e5c3dc83ed287e032433f8e62824f0184093935d0dee11c2093c479042d0156226849506d60e641d28328809f054c003800d07920104a9b82fb02aa13141ce8285051611cc240933d00c22dec2699275060a192c59992d700d216a4929400780e600f41e181ad000e054c14281550466306c0ac8583009e086c246404f846608bc2428f4c800f029c01e800700420a3c498824d0462231407181ad2b2a0ee41e1809308e6109c027849f152a075402a84750886111c2a3854128920dec43689b51db2339c0fa83e528b65094162896c80ab00f454a930d04362dec4748a69024e0c44833404f814e00f40038021051e24c40d6959507720e0c02a804f07ba3cb43f4404f800e0e0c0d6803d004256540a880a7051e038c1269517030a303c0278494830b0614241940c800f06b41e1824d007a01cc11a832f29ee559c18d81ef09160e2c1718007091b0184529831c891706b4a7b80df183600f4ab3958b07723f5c48184b11672160c2348b7f089d0cbe11a80a7077206b41e1803d00e6040c58c838b152a0184474832f018a4c34534912b0622086c5bd44858156223a095d529025512061e4804106fe0d4c24b858288fb19fc18a447984261d143df83ed019239ec9408ea6869b267c0b081950e620d346cc8dc9250237fa1a6d35d1b4e357c6d2867f06990e867d283a11f9111c67a98fa71f96312c7e6446f857a52821d3d01f26ba3d921b1cc9100060d8c1d3883120f10d8e1b1800288d72cac0014437888a10dc22088170dce0b8423780f708d511be60d805900aa07e4395892488d74c7c52a874e88d30e7401e8ae504591156119845488cf07fc12a43ff87fe0a52232c5a912c5117e2b683ca8867032420f43798882086c6e384352782572400d92ad06f10ffeae0828c86db525457f92bb08650cb61ae8eae81570d94a3680a127462b241c5835306aa0ca421783ff233d029605580a5065a0db222ac0210529112e10d8dc6887b1dcc3bc87610f3a1efc1a783ed0192410a20dc21b2b3d105ead88b2a87af014c116408987ae0222209c3e914010f9e122919e87c7470c010851887a73f049ae90f0878313943f243bd82de10b21d3c363069e3dec752907287431bf47a843638f3e1e643a3917d06c633f484c93771f110d8e424900c8473262c4a882c91365086e2c68aad2506073c5f7848d04360d8c372888b0bce17b434e9279087a08e45f588ff12390d8e372848506c50e5e453806086c7197c974430b9cca263c5af83e7255a2d0a0bdc2c113ca0c2c31189e51fe64bac1608353164e371c0bd430b93ca151c2a0817b89ce27940bb81d503960b040bd86230f564bac179417b812205dc0bd82c100420a5414794f711c90c26027870e8503287c0344217a08e3e92102c76b165505ae8cd8216816b2c3441f94ea80e700fc0b595e500e60c24057824d255a08141df816b043602d4142821f050102d61e083bf007e05ac03983b5061202bc12695d5255a255492a80b506c60c2a1b9c6830d0238e215dc2bb0ba10d8e10d92d68617002c0ca806900ee404c29340b588264f2405a430982d633b215dc0690d021a0c89142818416510c15d4205877e05ac01f925500e6086c1e08205133a41ac14a818101c6049e4748127018a211ca7b4205877e0ed40b5803f00e62554053823500b614ac116841b102d01ce01f816b24aa01cc90c8e9480e705ac1da930d015e0f0403988b1014e093401f82bb041607bc429919f152a0fc41fb837307ba112ca73844882d70f0401f83bf076a09341a980af02d608141bf870f168e0e9c4098a950d7a354c117849b05020e5a102c37f070a086c4aa8443086a0c24102830b001601a4016937709e21cf43a287410e7e1e84382917d22964dfc85b940921590c2ea2a83630d06442c88a902f07a629d4185875486c70e841b183bd1f6a24547d543bd805a4ddc278873d0e8a1cfc8a987a122aa1c148a5937f2202505c9a8904f08aa101488143639eca40a4a229022840b06541de83a106c608146e043bd9b7e386c7088d57045e36c21b1c3a11c3a0d8c70943a18d0651521b1c3d314ea065c18587551af63704a9b828505161a0c2a9873115ea370a185c2e70616297a184c3a1061238c47078da10b520ef2184c30906c50e868829113205a355c1178ffe8613) (ReplayFast.packedGroup 6 0xc74048820b032a56ac03181471a910c76467831c81970bec0108cdd04620a5c012816104221d0c3bb832f0f96339c1a580ca865f0bec01086e3063600940b082110e8245f466e831f069619bc556955f073a49d42a6857d07a50c7e0b082110e861ddc14b80cb832a4d746a495ab019642aa17dc02119ba08c417d821b063e04d4092844311f6082c9ae84e9032a50f47f0431f8042337418f809109fe01ac2c2853f0ed50c7e010831d86360b9217dc02119ba1b8c118802502c20bec09a87cb149e339c224834b070606546028d1a85f71b8c157c8910899092e07f8289049603fc17d88cf046a0ac447a8cdd0436191418e80910416065454b82af0192266a18ec50b04aa158c20742fb8496009417d850b046a0ac4112840f02320c26124859485f707f4012850b046a0ac411280ff081e06e4498803d02b50a7658b8ec109821184914424b81fe09dc11a82b1044a092c216815100fe1dd4296825483e70a9c10887450f3a0654034947300d207cc0ca424b846a33741ce831b04ee14b412a856324e907ce53c8487213906e603f8bf281ff0a5401082fb01ee31dc07f838d0372086c0f98dc7165608b400180f126ba011410489e683e70a542e3893b0022006400d8169041906e60ae823d26ba050a07fc29501ee06e407f821b03f611146e38a1c81ff0a5401082fb01ee31dc0dc91e7026a009407f866f03e64d7414a80f7155a0a741528a2f09b619bc33387430f06092c17391cd062e0934755424b852a03dc63b866f004a00dc1ff801f04962cac1b142a5845a139c00d83fe83e7199c39f914b006e01a40f982a481ff0a54010802519220bec07b8c77037204d407f8dc7045a0b5602281d99a3611aa07fc29523ce184c22385eb087e101407f834b09ce14340ec41b9852a008417d80f718ee171c0dc821b05aa371c33b822d008a0c1410d862325ad0c16333819502020a944f3938520750b5610d82950042184c22080f9080a4b5c07fc195020201a4243909d20ca03fc85741b9852a008417d81b90c46567a0dcc29500420bec07b8c770372188c22841b9852a2f3c07b80370c2618ac182834b0372125424d935d05a906e613c8857071206e2182c0250cce1cfc8a58069097e0a9217dc29501ee171c113827300d62aac17d827083e716a40f942fb814e0b96922825485bb07f403f42c580c2294c9ae8280856b029c13841438412000c70081431b0109c6159833484bf16a470242399ad2108c7034209a34655f20fbcf2b21f221a47fb41f5a1e2187487c4121888a24ea02fc1fb052a1b9c22282dd0bd620bc09083e319260ffc02f889e83b314dc96b8068838b14ec3738aa70d2d07061ba8334837f4edc9a1842a833b0e3caaf83650e1d06161728477237203ec18284e705120a6a0b4c2e10dce0afc07d813389ce072c935413183f2123caf1872682571984ad3829509da0a348f385ed01ee09e427380c18452467a02ec12b0a9208cc09583850122140c1a3805d004208c42a08255052a0a3c02080e3026207540e79171010e0fc4060804509ce49a409994a90cb613cc0ca86b50df6032425e955f1d3104ce14a828f01c6010404892692952196c35a8ce7097a0d2c0e0830d03ad04c60108233051e0a5409583850122017412a85410a060e040988249048a114ca77913306120924214808f052a0a3c071804104ee18ec0878715169d04c60718041233e17fc096c08b09ce49a202ec02100b902ee05d83b107b60f640e793028257008497a8e94824f051c5604119885a057202cc54904621b8c1a180591a8904561f489ac8223306c027823508a204441168a2f164e188a088c04f00a20e7412694d70262046c04d9379164e1ba4244890a8137535c307812a80a31134241824f046e013c03282350112001c21380f300a204d4226821b02220464030809b0592000c562833f00921bec95d80d6813704d4226821b00c2113caa9811501ae2a0c0b4809a822b2f4c5498abd13720454093411980c204b4164811917b904b60018ac5067e012437d811525762ae208cc135059208e455d8a8b063e46ba088c0510112093c11b804f00ca08d40038b4900c204d4226821b16a204d422680d7089e026c0b48a608137194436884af0962086c60d839d043211cc2c988b904be17c43ae878708ba0e4c1e4848100820d6c17d85170231014604d804f00ca08d4044800700a227ec226821b129e08dc10c811113ae272451980b3063e0972028c24f009e08d4044800702a2042c08181ff0eea467c1478225045217644d58051092a110c20b8b31083a0182088c24f046e0864239839d098a113c226821b096212bc088839307921204020835b05f654a4a518118822304440e281bf025a1174514412d8fc21f943ad879104ba55245574111930204440fa89c7137627342f988b9139504464a786a70ca2273c4ef80b30259026e1278237009e019411a82190112001c23980f3022207340ec814f01be015c3d5839d098a113c2268133133e3244254821b052e0ad41588a2d051e0f449db927524b6528c623864b07ba0e4c1388185033a26040fb809b03ea27320fbc1f703ea27120fbc9d7145607dc51841f5929e165c41081690782277a0cec4c51382281416589fd087a06720c2c185059207d20fbc5f3117107d603080d709ae29840938b48825b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4ae18277012e0a2466e80bf016a042408680e3030e009402c80b70dc6557c0578161063e030422983d326ba153401590f2818309ac93a806d120a4d7475440b7821a0a2405b823480b32914321891b00b20d6420580a301a902fe05a80970212043406080bf01d203fc05780b5250e553408c8091049e230c3ef844f03d2109208cc0b503f20954045848f036903fe04b80c1016a02fc074810913b2038c01282af0dd211442a08547023a03be045812d2276139c0438249243e52d434b40e9816a04244ec810d051208d404488f518ee220489880dd03f24a1c8e5872703be55349ba801907f2138426a842f089d037614480e3004a1ba4285825501160334074889d09cd033689f8696817f042408680bf04621b8c22782af070607e406581ad034608fa065c1f9019902fe0868109051208d404488f5044a1c9c0fc80be818302d404b80cb046218e4060843703f223bc0fc810d019b123c52840c1816a032c2a480970182042415780cd049a30fc40688cd034e240a066c0250a8a14fc12a808b22760f22065c0b5012e030408681090512038c11a808911ea220406592bd0389032e012850b04aa032c00c82290259032e63b80ef01b9030608682771236181405180c1046218e41ac82d70aca09241b840c1821a0a2411a8aa7017f009405bc50b0155025e14a80210cce1d1438280f7016a24b404b80b7018209d411280bf08da088401240c1806e31dc595800326ba08249cb9072817f02d44d7892d052a03dc0c38275044a09c4236822100da4c0464886670e8a1e744828e4318ca3aa205bc097052a008405a80b71936009205bc0b5052a03dc49680bf01f626bc4ec8187192202ac63b838d07fe02dc00d893a817f09e40bb82c701820bfa05bc295267e0ffc128935d019a49f40a191611e4902ae15980ca812f0a542e380b513b203fc33b80ff016a24b414a80f713b2046404b80a3015607e405b827902ee1b1c8cf40b783f20a542e383ff0f6605cc51783d6815702d44ec80ff052a008408c8097014626bc49680f70b8e173c055820d233e05dc94782290652188c32440ab803602fa04bc29501ee31dc0108c91084e02d44d786670e861e0c39e87a10432061c06b8255036e21748da82370116077c2398a2f276e4b7c0f0822d089a02ac022801908120c1493a82e7062605a412e8e29016602dc1af8097109a35aa0b4c75d0eae1fdc3c484ad13d62d6208cc0b5052a03dc13a8273044a11b417240ff816a03fc012825315a903fe14a80b5135e03dc01080af125a18ac2f580cb18ee09548da808b07124b7c35c866b01bb1fc448140cb85620cd420780a317e502d60bd80b501fe032c06e8169023207ec15b83bd014e07ec1de810b0512060c8978c6c8307350c9ba84dd09aa4fbc55890e701220f2208cc0ff019602d40bd80dd03060a24012816102d204d405382d50231060e01280ff019602d40bd80dd02d20a248dc823101c609540c1827b251e09142298119261a4e8c1554183a71e00940b082110e8a1c1409a9375267e49a42e591bf00324d74576887f08d64e5ca1e8ff082d3042c14491b901c603ec556853f0c86061434b9375267e1b9c270816906f613242904169804a49d412a8019011e05f424a83cc81bb03fc144831b02d202d407f80cb0512037413d81d9049e091c22989e5030507669c7820f0e8a1c441fc89e50006357417c8b3681bb0a249ba84dd09c2037455841b18b9e1e920c1c16104221d048be874310564d7483d906310ea41f20b4c17b01fe032c14480e30c86060c37381690d2d060e07f8289063603fc0658289004a05841088743105602d429f8aad02f603ec30982550116139c9ba834b0b62177ca26417b819605ec0c181f30049060e07f817b029e042c065828902a204d405a823101c6058410887450e0a060c126800700fe10b402281b108d600b403341b189661af40d88cef093e4dd41f8950c8307053c085815101c609543ba81df24d20fc413d824708a62234986417b816a03fc065828903060a9c012809127de4dd40bd81d8854f03fc144831b016a032c12a808b054e15042a384e705c90a9e05a80cb0306131429780d713ca000c0308593166656840048b36837b06f44bd4183816a08c407f80cb0512152455684b303060094129851b086e4e3c4ad820f04161d140ca8705180a4d7462e8e92830703fc144831b030506c629183c4830702d42a2853f01fe032c07182550116139c18e40b5846a03fc0658289054e08443a2870518ee086406b81830c8a0e340308b2b0b26000c0eb802d016a1d643ab876d0f1206c409a8d83272e228455b8b3a83632cac26295691499060e06580ff051206c4012818303e711140f94183804a060c0f9cb2b03b34d7404241b1819608d463b80ff05120a9c0f981b1049a001c18d813502a2053c03f842d008a08a417d844503b10bee34f850b054e0d2c4298c0f0652126c2a6853d0056116a0d8c23501fe09540d8810b03fd06c60658255011603fc14482350a160bec19784e701d20914114889d126212bc0d8432f81c60c761ce92688307295429d86e71836060a17dc0cb04aa022c07f8289046a07f431b84dd0a1a4dd4074889d05f6044434f86e885f7184c9c7935d23ae381487c824b80123ab2065c24b01fe099413b82fb00423374065821b119e) (ReplayFast.packedGroup 6 0x2540eb812702ba017411a8219019a31dc05a84c304f20b1c12a812d046e08a415f893b0d9a030c05840cd8056017404a91c319260a54284801b0006075c093815d046a086415882631152103c06186cd016208dc12a83b51e7d02c606b894f016609744a987570f120ccc20940958056006c001802d041e1d0c3c1805d046a0864213807304aa039c079804101c60a240ff8b27030e27640449131226a41ac074809503be07840fc80b10dd203341738317225503a6015805d051208d402081ff164e022403991352262038c1c48a5501d231dc0ef81f9017e10ec178806501d7126422f40e9851200ac02e8a550c2641ac0c382bd0082000c016820f0e8620ac11a8273044a0acc252937900da48bc26089051d22177474340e7805601cc12a801b000600b4107873f22961d0c3c187450e0a1cf43d0805d046a0a54284802705e619bc01a8c7701160a9426d8a2f0a620344173831700d2419406ac4f126fd034659183fe806b19bc01582950a12000c016820f0e8a1c4402e823504e60acc158840f26f215342b3896f0a622264747934d2115009e12a83890069006e0138b2b00560174013801b01a20a240718041046a09cc11282b30562129406a88cf0692037646782550eea07e459340d58082017411a8225094a029c020805d046a0894252825526f2021c1248775081e035438a8353207d0356020805d046a0894252825526f201b414b82bd04221d0c3bb87450e2207f409a82cf152e2744288834b0d3e0e6c8c889dd1c350346015805d046a0a540ae850901a231dc06a84c300560a54284805d046a2394152844b0b9d035601582950a1202d2068c02b052a1424068821b05e50346015805d046a0ac414a8509081e0acc112827304ea0574068803f08da0b7413840d1852a09549bc85670ad613d437480c192de0f2a00dc0270056017411a807304aa006c020828903fe56540449131226a0254480894903be0fa40fc89ea812b00ac02e8073051208d412a804103fe5654044822501561c9c0fc835308a1006e013801b11262caa00dc02b00e6095402e8235012a0ffc00f801b213d0256015807304aa0a54284802705e6086c02e8235052e089415982b1081e092428b835500e6449c10787430eee114409a80c50595009e015805d046a025432291c3196e0a24013889304f2569c63b84c304aa04b4114893b00ba155ca0640278056017404a8645051232dc6498235016a09d41128263004e11b442e80ab04aa4de41aa8942816b01741ff8c77003e006c261909f04a9009e04a802b00ba1914144815d196e2ab43098235052e089415982b104c6103c0fe81b90a2e009c10787430eee0b3c1a58934812b00ac02e823500e609541c480350082038c14480952b2a02248989135016a337412288e5114631dc22c81f90452139c1a980bf80822bca05ac02b00e609549bc80b4816f4dd493484dd185502d6015805d00e60a2404a80412b2a02241e5403584aa0a5435c803505fa15ac1139275003e0ffa03cc1c50dce006c68540438836082a015c02b008600341428233050e0b4c11782df0582035c1328187006e08543a1882b0e8a1c6c39e874902c24d7403c80b5167a03aa03cc037032a04040348c671fc242ac29a80fd010202cc0f588c92801010e015800d050a08cc14382d3045e0b7c16080d704ca13140218079016b00dc10a87430f0620ac3a2871b0e7a1d240b0832300c203042c980d50cfe21142f185b50b661b5c402879106660c5418c8989159627ec0b383c680f34d7401b81950202428c1fa8326808700ac006828504660a1c11782c101ae099403c821b016e08dc1268043017e0b9c01b82150e861e0c3a2871b0e7a1d240b080611e4e030495d847d01a9010e01582850086003401b8287042a1d0c41587450e361cf43a4816101ae09940688279048a467c02280b481a3086c015800d058902de015800d050a00dc14382150e8a1e7439e82d301ae099446680b7006e08543a0917d0e8620ac3a2871b0e7a1d240b080dc817f086c52940b782c2065441880be80f300ac16f84c5001a0a14119828705a608bc06b8265016e093406882e7006e08543a0917d0e8620ac3a2871b0e7a1d240b0807901bb030443a80d5a6ba00dc79590f903ee0f847fb8c3901ce50041e38be080f34d7401b82150e8620ac39e874922a605840ca810100d20c9c855901118ce3f8404085351b3a02cca008079119503469ae802b001a0a1401b8287042a1d048be874310561cf40b080d704ca4cfc05f80c101a216dc43a90ea81a32e442f040c1a6ba00dc10a87450e361cf43a48ca721f643f47048ff918725574a0081d1078e560a05fc069064e42ac8088fe10cae428205bc02b05be07f411982d30406022c7a680bf048a02da05fc02b0406003492240b780560a140218279233e12841c540b5a6ba065408080691d26319c8558fe10102346c06883c72801025e4cd894f0e5a25c2015c0b5017e570c015405983f20a2407180fb0536190c68986e7034a139c34b402b816a02bc04b80bf0056016401280b5021227640718255016e1ba406081b10a82151c07740c18b9e0b6a05bc02504aa022c14480b501c603ec14d86430b4a04b469b913b010e02dc1ee88ec816f009408487810352244a02cc0b50212276414482350c8a23d406e402b817e)) (q (ReplayFast.packedGroup 6 0xcc27b819505c2007a002c00d003608bc02e801313de1d143a187110f060014a528db31aea3754036828b1c7201c402787711c5901c60ca8e3103322f5c1b98e1d062e0b9c17493791b8101b6009801b001a00146ea8d7509e206546c580d3283900164ee80050036065411780131ade35846b1806d0516021c6bb406da24e096a002c9dd0009011e0b588df1c65007e00f82e700660b84006809f00da49d42a692c9276d007e00983170cde1a0c9b98cc0800b006c02e801f009e449c00283b11ad9007e00d89ef0e8245f40ca928d1ae1006e117805d001a004c016801f00d2083c3a2871b0e22006c82e8ec72006012c023911b01023cf414582bd06b9011e006805d1d8e01a4023804f1e7a01be0c99410808f003402e8ec700d2447c0cc9410803708bc00f805d00d2006c004802d041e1d048be874310561d14382805d1d7a39bc02585771c8a0a2c43a8ec88037017400f8069045e006c02784f7005a083c02387450e2201742ed94110762264a023c4f7005a083c3a0917d0e8a1c6c39e805d05be004c73e8e6f18a23914069857507620a8c1508eb5067646148ac804712421b442d1867500f604dc47381e32249006e213805d003e08bc045801b0516003434f802d041e1d048be82d305c20b0415d857b244e153c2a880c90b5606f44dc401b80ba007c117808b084e0b7c0db84c5005a083c3a287110e7a01a416080c900364644a088189129e01c403790451cda064c0728574811713dc016820f0e8245f43a1878300ba01a40098ec31cfa39bc46f868322b2457c75a8e7726f20b9c18b92811b1a065c75b8eb1080e3912043c67f0b722c72040c14101e9007e9bb873f22961d14388822f001a01dc00f80810516021c0454081803e01dc9bb87450e0a08bc006808126ee1d14388808789e20be2040cebf1ce21054723401f803e01dc117805d001a013c04080871dd60324860922c810f01dc02e801f009e02049bb87450e0a021a040c0130526175421393770e7e452c39e8749045e017400682c11cfe39c4723830f28021d7c0e8837f054604f49fb8b32803f01dc117801f010102567f690d511664322040d3770e7e452c3a2871109e20034040828b05f2022e75f8ecb116639c2040d3770e8a1c6c278802d00263cec4438ebf1cfe0524723401f80ee4ddc39f914b0e8620ac3a287050e7a1e84117800d003e0a2c040808b010e4002045c00d045e4ddc3a2870501160a2c02e8199019211ba045cfed010f012c62e408189e200b474f8ecb1d8a4dfc3ec8eb3080e3ae200fc4f1045e003479d82030796035c9bc823705ce221c9bb873f22961d0c3c184f1001a0b0474f8e710626007ca134077a6ee015e39f914b005500d600982f91cf900ae2d49179098e4da200dc0131dc2032477d884b20b500568dd9114800300040334013802602bc009824d00360b4c466802b00e600fc1438285001a01740538c8b077e018400a8a531e4e4b5c13c83530b42467c1b784e7039612dc1f4934a802b01a42d480768027004c00d82d30406022c11b802b00ba0b7c17082850582035c02b8015036e4b7c01a40158056006c101801305c20b7c02b8237050e003416080d700ba005410d869f006b11cc0ce806124264aec72f40158056006c16982030026015c1a98355011608bc1438285001a168400a802b00ba09940308a53032a01a408080352599015e11b82c101ae01560308b3325762652024c617010100d652184a2802b00541b784e6803f4aec5f0401584f20f9a009c01b05a6080c045802b05be0b841178285002609e4122801510ba4b7c7a6844d13da13b48cf40158036080c015800d00260b4c16f82e1045e00541e5800d050e1a7c122827904f60a14015805d003e0dfc1a9812d0972015421a84630fb615b200fc02b046e003416080d700ba01845bd82bb16664aec2d48f3b12b9005600d8203005600341438013048a09e416982df05c208bc1608015005608dc02e80d7003e0dfc1aa8353233e2a54096804509721a6415e806128aa2a441cb831125760c9200fc4c5084e08dc06b84510436018436c8b3306664aec04b4015876200aa009c2d30406022c16f82e1050a4de4009885d25be3d34226921f0e1d004e101937905a60a1400680150026007c043828309aa1ed41e586090e3212bc387401584064de4169800d24d249d400a827d09a61ed41bf83cb22660554a6c87b2803700ac13f802b00ba08d400d8003012a00d414482bd009231dc02b88f5098604d426894411a35015e015805d046a012404a803505120af407180410036000c12a808b016e0914947919f008a015c09a8d1a80af017411a805700a629140eb8b270e5605d40ce81b080930254015805d006a0a24020801b046a089415982b1094a029c036805d148a0af4001802d041e1d1438282350432035c191825501ba08dc12480c3081e02c409a87c51b06019c059804904ba1d743ab81c30f122d6405a8a970a22063448240b58616054a058c1d700ba06743244035803602540eb802b0006017411a829502ba049c28480b1006a31dc05a84c304a902d606b894f0166086413282370116097415287590eae136c114876d0f12034417e86150d9a0d0450182a913c500d6015805d046a00d401f82b4806b00ac14a850904aa00d417940b180560a54284801b0006) (q (ReplayFast.packedGroup 6 0x4c019401d803a01249c782ed0e8a1e743b4804d800a00240018e011bf629247024049803e007400280090082000c1c78655018a23a405d84fa803b0074016c00926ba08e200ec01b003e29ec0208509000a004c1fc801d04362e9c22093b71b8e33340a6954e803b006c00f8a7b07f20104284800500261c3c050946d2266100462383b1003a00b424d87bd020a0bc4089402d801200b200ecd5323b60074046404788c6331a016ce2f1ae227747184009800a004c004802d0abe0a3a016c00904a6001411a8009002602447eb800904fe00b4107873f22961d1438887050e7a1e849ae802d279a3ab406a8ea2801300140098009001f00841474009801e00ac004801f005a001411a8c9104261d0c3bb8049009a4d741e9907b03ea051c023404d800a3244009828f2ae24474126935d074e412c1748420809300b4007802b1922084c39f914b0e8a1c1439e87a100124d7487c937f21b900ae00f803d000a017411a802b00b614ac00d8509076a093401ac22d014e0702015c07300ba4db400d400f801200b400280130056012401a82310042058410987450e861e743bb876920f6412c7fb90f1001e43f2024c02b0012012404c823102c24d747fb804b065901260158035801200b4648821326ba1d1475787050e224f32015c01f003629ec015802d000a017411a820f0e8a1c44382873d0ec20024009838f05ea31dc0328297279a39fc1368eb8805700b402e820f0e7e452c3a287110e0a1cf43d0801f0082002400d88ad279a3b1c759892f26fd006e0098005051d0026004801b000a004c14780f704620e44002935d00260a3c07b802d2aee1d143828fd7033641e48778c1121b5006e0028013051e007c015824d000e0264004802d00c24d7427b819b0502407400d90f48057004c002828f0132002401695770e7e452c9ae802b0495003e30d8147031d002600f8013000a003c03b828f0a12060402e823500820e3c0d0855705ea0a5c0328009076a093405383750949002601695770e8a1c4439e876109ee00248028034808f071c167400f8026001403b818106fe0174034807304aa08dc06b8323000a08d410c802d2aee1d0c3c187450e0a1cf43b08013040200240238e7d1d620ce402693972b02051409d80c704ba1d740e180d905d6003c134816505860c4a023c02d041e1cfc8a58005001200ac746403386fe3f5a00fc00500260a3200ac233009d00169ae800d000a0054703822f1fee08cc0168c9104261cf4009904b05be007c1269571203e0ba42108033007a2c14a9b4033801a004c82595711c0e43e43a4940704ae0964174940105420a8c3b0804b005a3cac069826f099613342de919321f2381c0168d05015e131447385ad2571007e002800d002a381c119802d1922084c3a28705045e3fdc0258c5d1d5d005600a88290a85005600a801f032a150c39e828b000a004c6e48e0902c636e412680050066007e0cf8233002a0a2c002802d2aee1cfc8a5802b00d2210487d4015800a00dcabb87450f3a1da400f8015000a00dcabb874122fa08cc70285a9281237f40ca83b911be380a00fc0470466012400284f700ae050400f943d045e3fd202bc005003e43bc0028015006e55dc39e915305be0b841268013209201a480e941710fa438c87488fd1746086c09783b9023e43d2024c00504663ca401b95770e7e452c11795971dcd005600a8005006e4e0cabb4047800a00dcabb87450f3a13dc4184015802a0014019c2331c0a27746b440158066001401b95770e8a1e7411980150e223b8403780688067001401b9577046608bc39f914b1d5a565c7334015802a3ca200fc005006e015cabb4015806e46ac7708e40800b01740068005077e00540ca801f0516093415e83b504221cf43a0915322fa011c0198048808f004c6ea8e1d282e3702019c3b5032a50240098e1f1b96058c6dd401f832a01741da80331c6a38bc27b801e8067004c27880331baa14e497c8d8a806713c42a1874122fa007ca048e18803f150c3a0917d00261a0c8ac8d85008e372a00ac013000a0efc02e800d005a007c03480330516093415e8215076a1cf43a0915322fa0124817869300290126009804920b644840b1902c80931a0c8af9159204d00ce02e8013000a0efc00f806900e608bc00683b50066417488d893f1e7900ce016805d2aee1d143a0870522fa00cc0248fff082a3ce2024c4f700261a0c8ac8f2f20a6011e0cb92f8806701cc02e8f35223227841da910e803f01dc9bb873f22961d0c415873d22a60014039822f001a004c00f828b049a02541da80330092375c8189417222d00ce0199056803f0034117800500e64ddc3a2870500ee007c009871b0e7a454c0238071076a01b2038c1411d362214800406d9dfa3cc4a0b824d1ded011e006822f000a01cc9bb87450e0a01dc00f80130e7a454c82b824d076a00ce81594172221007e0808fed082a432200dc68306410016117805d05be0034160801b032a00146d88e351ae613dc2a187431056007c14580411c6e19fc01995891c4a0ec4a9b8a411c3500ce71b867f0a861d048be87430f061d14388803309ee004c6e98b7d1c5e06644218047013a027c18c84c7257611fa00fc01b00ba00140068e351ae647d427e8e1b076201740068e3523ea35cc00982930a861d0c3c187450e22) (ReplayFast.packedGroup 6 0x24a44800b04364b5a033c005045e25e403380708057018401585a900d9019e002801d05be0b4c00484270582002c0338fc91cc636940648061129e25744c389710b5a0cf2033c01d00123d3410d804f80c22dec2d48032803b0b7c004801d009e01ccaac870e80b73f247cd8da51f9a016c017c0051ea2012c0178fcd1f3632441498edf04ca0d443cf83a1276213e438e8707018e30e4465806680eb16a403a407b800a3b747e58033134242c203bc00519223e947a38fa30766145410b9179101609348be93e11eb5016e142801500b600c2027c22f009e3244038c99f005a01be015804d00db00147308da328363d3a016c0050059015e4cf8057009a00aa02dceed1f89015e0028e611dba3f2c03481b31f45013e002801d05be08bc004837f009e0a2c893844d0812015c7e48e631b4a3eac06494d080af449c1bf801b09d60152027c00500120dfc005801d05be08bc0278285224e015c7e48e631b4a4a947d580c928920f441154057800a449c4bc837f00360156002837f0b52113420482611b363d2430f8e5680370014730801b1b45013e00482df003a07f41178293002a1eac0ea802980520952026c5a903d9007616f822f0012086c00e824d00e601340f281ef091901360028073192200dc026828707160de402780551f363d940188fbb05d20a441a74055800a00dc8d5879522a601541dc8f5d09b23d8c0348f73207a3eca02ac21b043e1232027c00519223d1c7b58f5b1f1a3e8c7cf851505d2020a026c00500e600dc64880d705a61314160829304ca2334030841f042e0d3c3ca879f0f861c740248f9b1dbe3d447b28fcd1f760e8461c825702da2162024c0050b523b747b18fcb00662dba00ec00905be08bc00e8285002a0f3c12a8041021e0384014c37f06a60f2c9bc8b830ce10076002800904aa12a411791270052324469383d1003a00b67318da51ea2506c7d2401d800a3244015834f0f2e1ee41f683eb003a417a015c0051b323d1c7d1861f1ca900a6002837f001600a47318da5254a45ea014c00500c216a420f8e6100371f9cacc93fa802700140348207073d0026002800905160a140098fc11ede3e547e1801b049a33ec7af401b800a3f046cf8fbf1cba08bc30f8f4a8027002414580130052006c1708135051600ac582803d005a27dc67384312abd00b6582828518360562015c0d705c204d41608255046e525457f92bb09c5006e004828b0052004c09a82c10436006c015824d160a082c0f783488057035c12a823700a9006e10d800900260b84117828b050a006c1268b0500520e441df821f14a500a6002806909e606547798f9d005e13e200dc01b2b86086c09a83910082043c1ce8a5301be26ac25d82cd255e0c443a6401b800a002c03484f31e8a3bcc4cf80da8027004c00d82df0479006e009828b043600ac1268b0505c20b7c00d80288057086c009828b0582095411b80d705c20b7c01580292b8632b2014c0051de6284a009c02900262c1401e82df0059004e01482c104aa08dc17082df0026253a014c005050a086c014824d160a01241c883bf0016087c41b404988ae0efc1c8402984360a2c1608255046e08bc06b82df005600140148da5032a19fc6d34029800a00cc0248e631ea200a47e64049800a00cc10d83912b8611940054033800a3f241ea8fca8057253c51d92bb14090076002843280130024002815e80130074004400f8436003a004c00905c20b04057832b129e09540db823708e62b544a9836d284a104a009c36d12a5003e8da885d03f206bc0ef8af88013001416f822f05c20024009824d001e00740af400f800a003c7ca80330035003e007801b043651da00dc0930416303c69f400f800a003c7a2401380120b7c1178013003a001400d4013800a095411b80d705a60b84160801317be003c0158033843608f200ec00518b201842d48c13083d002600282df05c208bc004824d003a0e441da819d1e963efc1bb8fc0805b001412685a10722002c1a983b5077e00b434f8d530bce0cc41b39168805b20dc0f7885307ee1c3a00ec00504360e4400583bf096e12d40e586b3060e294a004c2df01ae0b4c170822f05820fe411b8009000a0072007c00509e64bdc0ca4009800a086c1c8800b0056006c0028009000a003c0a08e3a80570014191894f002628f44b187e7254a169c2c992bb235e28144f1875b0cea17d4358401d833a006e7a58fbf1f82367c30f8e5c8027253c4e092bb1395003e0028c5902823b7c30f8ecc8013107c0304005800a094c00e4005800a0024009802b005a4d74703801b001e0e4200dc4f726ba002400d821101321cfc702914b0b5245149b4402d80560014009802d009208d47eb803280930014009800e806700140048003192208449ae873f1c0a38046fd914b057100b600d802b013200249ae806104be381a015c02b003b004c002800f0039007e085810307e2127a00ec01d0122001411a80131fae001400e827f05da1d143ce938f0012000c2c2858b0ed237ec702804d296e184c102401d805a007c020801d0066001411a852b00b6004c1168fd705ea0b8c1a9804907960a3c032817d009e01b402b821b2b8617bc1ce81ba80af0014352805680db324c10e8ae480af00247168d6f0736385a027d1710d46041a024c3af074606ea019c005046a)))) (q (q (ReplayFast.packedGroup 6 0xb4010809100ba0a3c03a827702b6114a03bc34b006501d6020802d0a920084048805d00e32cac0288065a726019201ac02d0042010414a401f805a010403a8071012200842a08547046200d41c18151029e110c03b83690372007c3874077805a15245954035808201c44d7802d0a9202448dc84e716561f2c6738a53032a00d40178033075a00ea03ac117052901c6016804100ba0244028939300420196025803f006e19fc42884cb0ded0106119802d80ea0244004823500e200b40208077015e022412a8389079e0224898810d087601941bf83df01d629541449247079501de0168077008301d4048802d0082043408280090c8a0a24649823508220b8c1c7404180ea00b4048800900e20e441ce80411236155a03ac09100120a541468235005a17ac03a802700e601ec05480ab0c45004e009804a80f701d401680778882109c55680298052018405e83e91e4d01d6016809100120a542f5828d046a01d403b838d125a02ac63b407780ea0244004802d052a17ac146823500ee0d540554077812200242ab407587220244004802d00ae2ab4038800b106e07742ab4071832200b6048802c800b001410b406f800a107a036c0050765002e002800a80cf001441d405b800a05c202bc005117901560028f7c80a300147bd404f800a3e1a026c0051f09012e0028f78809300147c0403f800a3e2201dc0051e8900de0028f8a806b00147ce4033800a3e52017c00509e500b60178009005a00cc01b803b0112244c01b8235007602bc1fc8089226a44c4086837f007e089422c8727048a07e401a403f8b9e07e411d929103b500ee11a828d007601cc05480a304e2188a01dc9d9006230341c58b61044255641864037806e00ec126803f0c460f3c1ce811100a212bc04d403f8076093401b86231a42491201dc03701ae0fe401d803d0c4600fc10d81fd2ab2160a01fc00503e20e2c5b08235002a20dc5888a5705921b5c20f813b069607c452b8593007a54dc00384c504320c8c0e48c3f081a0cd426785f101662c343ad87330d620ea417788ab14b500ee1fc828d046a00dc1c5862304ea029c0568b1880270654080813f002500de03983f9164e142401d8041021e037c01b821b0236173a01bcdc7006d00ee593850900e60fe41bf82f30436173c6908035a2660c32019c009005e00cc01a8391000a2764126823500620434082838f1632023cae1819d1f7e3f046cf8faf2856397201ac009006600bc1c88005049a08d41c785570a5600ec02080350cde086c39a81fd2a6e4de42c188eb07a23efc7e08faf0f36397201ac0050082002c5298035114a54fc28481bb065100ee11a838f0a56155c1268295051a34848c680310a120acc9bc83290ace030201bd3b7029900d6002817103cd00ce1c883f9015e0fe401f8009046a00bc1da838f0aae068429580330636142401a4033800a07c41da800b117a0a548c68837077e142401d403180fa0a52017c009005e08d40168031029e054408581030066012403f80368093040c0858151029e08d41fc8775006f2c641c5403382a2053c03983f90eea10b41128b2a806300240178235135e110c09a828d0e2e004c0188623112601840bf83e916c500c614682950b8e479c469807306fe14241fc837d05e6568c018889305664de4060403185e60a9426d812b01a100be1c8800902ba040c0178041046a0e3c0538b18805f00241fc815d0206010411a838f0aae2c64124835306d100b60048005158a0182015c00500063e1c0eb8e511f1625cc7be4029817a21bc0308e5f23d611ec08a401d800a357c7308e6300ea395200dc00500063df41ab8f7a803300140308b2b15890056002806100da3e6a007c00509e63e6c84a819480130024170801d001e0b7c00a848f08a100560148005001e0b8400e822f00120b7c2488019002a006c5bd83b30056013c12681d30092253c6d2813d1dbd00ae002897900ae00b200dc01500e62b547a64019800a0b8400e82df001e0024248806116f600cc2d48066802f134c0988ab3003249d2007c00505c200740c3822f0012006c143828b0056003c64882df002e3b7c0188f411f49005e01b838b002e06ac24780a50899005e648806e801f0b841bf828b05be0b4c03991b504aa276400780168057006c014c2e1003a0a2c68c401b800a0b8400e8187045e00244bc82df05a600a400a801b1f9236947a88edf00563e94017813d10f500ae002804b00b5006e00d8037009a015a00dc00512f201cc1bf912700360154007825480530014170801d05a6061c117800900523f246d28f511f9a3e6c7e2804b00563e9402dc07327f6398a014c2e1003a08bc014805b160a0f3a02dc037036e013603b804d00f500a6170801d045e0024039837f036e45cc142810d068a00a2015c00518021a04a3985b90b6e1e7c0188fbb0f0a0fca00ec005045e002416082df098a0b4c00e802b19f20934027828700b63e6c021862d25ad016e00285d500e6018406b8593049a3244049806d008618b4607830316f61b64627864b0ae6085c2d48159066e3d3c7b987d3008a213a027c005001201cc126822f00ee016c024c061009e1a7c00a804880db16a403440679f9a3e6c3408fc48057001400e8067051600ac7318da51f364a94820402b845e01b4648802a80db0014033801d05be) (ReplayFast.packedGroup 5 0x2aa42ae877b117e00ec956829f1255003e007812c800b00d4009843701e6002407c8613084e035c00f80610b26086c5bd800d046a0864012801d098a00140018051009e012c02a939309de010c6568cbd03ba2b6c0a58725107d00760fc8089124900160098009001a00d40128289046a184c10d801f183600141268469007a14341dd820b032a00bc60f8068800b0074009800d006a306c2628009004a0a242f285eb0baa08d421b86e7003e086c5bd8925000a072c0e681cf0ae2093c180824106fa082c30a88e90c960eaa00ec009001a00d400980250bca08d421b801f04362dec0038005049e0edc296801c800b00140304025846a1b9c1478a550446481c03c95a70022014c60d817703f221da009c035001203e4309801f052a008407b88170026000c028804f00aa13bca39929527fd004e01a8b3d004a094c01a800901f2007c14a80f7102e008414684050026086c5bd800d008632b46908279019e2aac1784025806a002407c801f052a03dc40b85e50bd6008414686e704362dec030800d004e093c56a852d003a0edc023401d80ce26c40678cac800b324400e800500de03244f4401980960134341803e802b086c018400f8c0a07741a1945b2a52499420c400d80322ab400681092b62003c2138028801f003400c8015004256c4012801f02122ab42a2853f0216040c09a80090c8646e4273820b261a0ff4022800e802b007c00c8aad16f601840068109001208d401580152b6a0fa4438895c802b009400a402b83f611140b7812080330064118801f004201740068009005600940168ce70f9601c2016c01f0012003400c8021046200ac012805d02122dec0368065165603b45c28a192b5a01da015c26b00ba042409a821b16f6006c59582d9170a0da4afd820b09d201b40ca91a10075006e96b804a803300340858009003e08d401581510032009422480410f5a04a42334019801a00ac0a78151001208d40858135003e10e440b80190d46089429682d108590066004801f1656006402795db010a13bc00d402b801208d40068103003e00ac012802d006601040928225024610b402f956f0612103a02fc0250fae0a749f380be8083009400c4033846a042400f801905ee082a016c069009600cc30e87ba805708d408481350436197446782b7005a205c595898d0cee094c015402d83f604d48dc8235119e18dc5d0802c801b002414a8021001a017ca8a84270bd226bc014400d801a00d600f940c805b324411a8c770035003610d800c80372cac00d400d801207ec0ab8243052a371c1c34009801a08cc004401f806a00b4010801f00820a3c07183490082)) (q (ReplayFast.packedGroup 4 0x185c3e395a0801f012c00f92d680070004002803500121b9c13182bf00064b9c02c81f9034a008c31b80f68007000400280350012000c01080f7056e24ea001c009000a00d413186e7057e03ec05c813326e900060028009052a0084003805101e2013c01c94290f3e1c7438380570002000a003c009000a00d4006801f0026098c133400581ae007c0308593006a086c5bd8323001a002400280070036012c00e844f004a008407b800f011202bc63b8019226a14140df4025809600dc340848f00990076079842700c22dec36884c504162c24656801d2252292c40185f50ce61ffa00ec00f19b9006e002800d0027007c9d0400f85122c92003c005084e00d4004828d08aa0a5413285d5000e0144027804b01e213bc007818707f6553490b8048801f0024078801f006a086c5bd80d7001a13141058b09195a348400783110316261c1e38ac6801f29745808a46800f0024002801f08aa08d41468265006a086c0068b2b1a42001c0fc82ad23de09c2003c20b072a018a002c0350436002400f8013000a14bc29f802104621514003800f0035001e0028231006a004c21b81f9003a001c492401d855a032a007c009051e038c13280350dce007c030821b16f61b4406b8593001a0c6c1ce800f04aa15c403585af04ee16644ad881d0416) (q (ReplayFast.packedGroup 2 0x195400889688007000401a800d0012007c039800314f61f5c6978017164d000e0008009003e0604039805d006a086c14a803101ee09fc013400181ae007c0308593006a086c5bd800d001200140008003000e012c0eb800f03f228dc00980370512371c3d680f70c6e0a640bc93148027018433f8b791666) (ReplayFast.packedGroup 1 0x7c01a821b16f60024000805d00060014005801514f6016c09c8b3a800b0174373826307c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34420 : (runProg 6 (evenMask 217) (s34420,get4 s34420 0) p34420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h42 h68 h84 h86 h88 h90 h94 h102 h104 h106
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,Z7393,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5009 u96 96) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2130 u106 106),(R Z5991 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6843 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4044 u72 72),Z7657,(R u65 Z225 65)⟩,⟨Z1280,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1280,Z1280⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6194 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3196,Z6970,Z3196,Z3196⟩⟩,⟨⟨Z486,(R (R Z4624 u42 42) u106 106),Z7774,Z486⟩,⟨(R Z1494 u94 94),(R Z5650 u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),Z6558,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,(R Z7107 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z659 79),(R Z4844 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1847,(R Z5777 u36 36),Z1847,Z1847⟩,⟨(R u102 Z2787 102),(R Z6738 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3598,(R Z7232 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7457,(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z5037 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2238,(R Z6026 u68 68),Z2238,Z2238⟩,⟨Z3094,(R Z6869 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4164 u42 42) u106 106),(R Z7691 u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨Z1355,(R (R (R (R Z5466 u36 36) u42 42) u87 87) u106 106),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6230 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u94 94),(R Z6991 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4672 u42 42) u106 106),Z7850,(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6611,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,(R Z7126 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z695,(R Z4881 u72 72),Z695,Z695⟩,⟨(R u102 Z1900 102),Z5826,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2860,(R (R Z6760 u68 68) u82 82),Z2860,Z2860⟩,⟨Z3642,(R Z7253 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7585 u94 94),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5095 u42 42) u87 87) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2285,Z6070,Z2285,Z2285⟩,⟨Z3119,Z6891,Z3119,Z3119⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4454,(R Z7719 u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨Z1394,(R Z5588 u36 36),Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z6339,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),Z7030,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z580,(R Z4724 u120 120),Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5729 u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2683 84),Z6682,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3491,Z7172,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),(R Z4910 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1969 102),(R (R Z5849 u42 42) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2940 113),(R Z6791 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3696,(R Z7285 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3974 u72 72),Z7632,(R Z162 u20 20)⟩,⟨(R Z1153 u24 24),(R (R (R Z5141 u42 42) u96 96) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2328,Z6110,Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R Z6914 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4515 u36 36) u96 96),Z7743,(R u65 Z437 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5614 u36 36) u120 120),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2534 113),(R Z6494 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z7052 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z617 u68 68),(R Z4764 u72 72),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1788 u36 36),(R (R Z5751 u96 96) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6715 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z7198 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z758,Z4979,Z758,Z758⟩,⟨Z2029,(R Z5870 u120 120),Z2029,Z2029⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6823 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3738,(R Z7343 u94 94),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,Z7424,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5014 u36 36) u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,(R Z5999 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6847 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4078 u96 96),Z7664,(R u65 Z233 65)⟩,⟨(R u90 Z1324 90),(R Z5184 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2382 102),(R Z6202 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,Z6977,Z3201,Z3201⟩⟩,⟨⟨(R u90 Z497 90),Z4646,Z7793,(R u90 Z497 90)⟩,⟨Z1499,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2575 113),Z6563,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,Z7112,Z3372,Z3372⟩⟩,⟨⟨Z676,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z676,Z676⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5783 u36 36) u120 120),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u86 Z2797 86),(R Z6745 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3614,(R Z7236 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,Z7466,(R u1 Z36 1)⟩,⟨(R u84 Z953 84),(R (R Z5041 u42 42) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2248,(R Z6035 u82 82),Z2248,Z2248⟩,⟨Z3099,(R Z6874 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u86 Z290 86),(R Z4178 u120 120),(R Z7695 u94 94),(R u86 Z290 86)⟩,⟨Z1363,(R Z5486 u87 87),Z1363,Z1363⟩,⟨Z2454,Z6254,Z2454,Z2454⟩,⟨(R u63 Z3239 63),Z6996,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4682 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1619,(R Z5702 u120 120),Z1619,Z1619⟩,⟨(R u113 Z2635 113),Z6622,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3446,Z7134,Z3446,Z3446⟩⟩,⟨⟨Z710,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z710,Z710⟩,⟨(R u102 Z1907 102),(R Z5835 u120 120),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u40 Z2871 40),(R Z6767 u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3649,(R Z7261 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,Z7594,(R u1 Z90 1)⟩,⟨(R u86 Z1059 86),(R (R Z5120 u42 42) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2289 u106 106),Z6082,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3123,Z6900,Z3123,Z3123⟩⟩,⟨⟨(R u40 Z366 40),(R Z4470 u96 96),(R Z7725 u94 94),(R u40 Z366 40)⟩,⟨Z1413,(R Z5600 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z6410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7035,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z586,(R Z4738 u72 72),Z586,Z586⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5733 u42 42) u96 96) u106 106),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2693 84),Z6691,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3498,(R Z7179 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z741 15),Z4916,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5853,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2952 113),(R Z6808 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3703,(R Z7290 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4002 u72 72),(R Z7638 u94 94),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1256 u26 26),(R Z5149 u36 36),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2342,Z6138,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6923,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4530 u96 96),Z7756,(R u65 Z447 65)⟩,⟨Z1452,Z5628,Z1452,Z1452⟩,⟨Z2541,(R Z6522 u94 94),Z2541,Z2541⟩,⟨(R (R Z3316 u96 96) u120 120),Z7064,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1798,(R Z5764 u36 36),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R Z6721 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R (R Z7216 u82 82) u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z762 15),Z4986,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z2050 40),(R Z5954 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u90 Z3004 90),(R Z6827 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3746,(R Z7349 u94 94),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7434 u94 94),(R u65 Z19 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5018 u36 36) u120 120),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2214,(R Z6010 u68 68),Z2214,Z2214⟩,⟨Z3068,(R Z6853 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z244,Z4106,Z7680,Z244⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5191 u120 120),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2390,(R Z6214 u82 82),Z2390,Z2390⟩,⟨Z3215,Z6981,Z3215,Z3215⟩⟩,⟨⟨Z512,(R (R Z4657 u42 42) u106 106),Z7810,Z512⟩,⟨Z1516,(R Z5661 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2596 49),Z6571,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,Z7116,Z3378,Z3378⟩⟩,⟨⟨Z685,(R (R Z4858 u72 72) u96 96),Z685,Z685⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5787 u36 36) u120 120),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6749 u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,(R (R Z7240 u82 82) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,Z7488,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5048 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6050,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3108,(R Z6879 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z300,(R (R (R Z4344 u42 42) u87 87) u106 106),(R Z7700 u94 94),Z300⟩,⟨Z1381,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1381,Z1381⟩,⟨Z2493,Z6291,Z2493,Z2493⟩,⟨(R u63 Z3247 63),Z7006,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4702,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R (R Z5709 u36 36) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,Z6654,Z2658,Z2658⟩,⟨Z3458,Z7150,Z3458,Z3458⟩⟩,⟨⟨Z719,(R Z4894 u72 72),Z719,Z719⟩,⟨(R u102 Z1955 102),(R (R Z5841 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2912,(R Z6776 u68 68),Z2912,Z2912⟩,⟨Z3665,(R Z7268 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,Z7604,(R u1 Z104 1)⟩,⟨(R u86 Z1112 86),(R Z5128 u36 36),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2294 u106 106),Z6089,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3127 63),(R Z6905 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4488 u42 42) u106 106),(R Z7730 u94 94),(R u1 Z411 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5604 u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),Z6438,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7040 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z604,(R Z4746 u72 72),Z604,Z604⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5737 u42 42) u96 96) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2705 49),Z6702,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3517,(R Z7186 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z745 79),(R Z4953 u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R Z5860 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6814 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3722,Z7297,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z7642 u94 94),(R u1 Z199 1)⟩,⟨Z1261,(R Z5155 u36 36),Z1261,Z1261⟩,⟨Z2347,Z6158,Z2347,Z2347⟩,⟨Z3182,Z6930,Z3182,Z3182⟩⟩,⟨⟨Z455,(R Z4546 u96 96),Z7761,Z455⟩,⟨Z1464,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1464,Z1464⟩,⟨(R u49 Z2545 49),Z6538,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R Z7071 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z643,(R (R Z4828 u36 36) u72 72),Z643,Z643⟩,⟨Z1808,(R (R (R Z5768 u36 36) u42 42) u106 106),Z1808,Z1808⟩,⟨Z2753,(R Z6727 u68 68),Z2753,Z2753⟩,⟨Z3578,(R Z7223 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z766 15),(R Z4992 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R (R Z5962 u68 68) u82 82),Z2083,Z2083⟩,⟨Z3018,(R (R Z6834 u68 68) u94 94),Z3018,Z3018⟩,⟨Z3758,Z7353,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R Z7441 u94 94),(R u65 Z24 65)⟩,⟨Z917,Z5031,Z917,Z917⟩,⟨Z2224,(R Z6018 u68 68),Z2224,Z2224⟩,⟨Z3086,(R Z6859 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R Z269 u38 38),Z4142,Z7685,(R Z269 u38 38)⟩,⟨Z1343,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u94 94),(R Z6987 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R Z4663 u42 42) u106 106) u120 120),Z7843,(R u15 Z529 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5683,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),Z6595,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7120 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z691,(R (R (R Z4865 u36 36) u72 72) u120 120),Z691,Z691⟩,⟨(R Z1894 u38 38),(R (R Z5819 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z6754 u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,(R (R Z7245 u82 82) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7578 u94 94),(R u1 Z44 1)⟩,⟨Z1037,(R Z5054 u120 120),Z1037,Z1037⟩,⟨Z2275,Z6062,Z2275,Z2275⟩,⟨Z3114,(R Z6883 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z317 15),Z4438,(R Z7707 u94 94),(R u15 Z317 15)⟩,⟨Z1389,(R Z5494 u87 87),Z1389,Z1389⟩,⟨Z2503,Z6311,Z2503,Z2503⟩,⟨(R u127 Z3252 127),Z7025,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z568,Z4714,Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6666,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3465,Z7167,Z3465,Z3465⟩⟩,⟨⟨(R Z723 u94 94),(R Z4903 u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 Z1959 102),(R (R Z5845 u42 42) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2921 49),(R Z6783 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3690,(R Z7279 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,Z7626,(R u65 Z129 65)⟩,⟨Z1142,Z5136,Z1142,Z1142⟩,⟨Z2317,Z6095,Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R Z6909 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4502 u120 120),Z7737,(R u1 Z423 1)⟩,⟨(R u84 Z1428 84),(R (R (R Z5610 u36 36) u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2529 113),Z6476,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R Z7048 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4756 u72 72),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1762 u106 106),(R (R Z5747 u96 96) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2718 49),Z6710,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3539,(R (R Z7191 u82 82) u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z751 79),(R Z4962 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R Z5866 u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2976,(R (R Z6818 u68 68) u94 94),Z2976,Z2976⟩,⟨Z3727,(R Z7332 u94 94),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4030 u72 72),Z7649,(R u1 Z211 1)⟩,⟨(R u90 Z1267 90),(R Z5169 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,(R Z6174 u82 82),Z2358,Z2358⟩,⟨Z3190,(R Z6960 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4574 u36 36),Z7766,(R (R Z482 u26 26) u42 42)⟩,⟨Z1471,(R Z5640 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z6550,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z7095,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4836 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R (R (R Z5772 u36 36) u42 42) u106 106),Z1814,Z1814⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6731 u68 68) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3586,(R (R Z7227 u82 82) u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5002 u36 36) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2108 u42 42),(R Z5982 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3031 63),(R (R Z6838 u68 68) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3763,Z7361,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7395,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5010 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2131 u106 106),(R Z5994 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6844 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4046 u72 72),Z7658,(R u65 Z226 65)⟩,⟨Z1287,(R (R Z5176 u42 42) u106 106),Z1287,Z1287⟩,⟨(R u102 Z2376 102),(R Z6195 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3197,(R Z6971 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z488 90),Z4628,Z7785,(R u90 Z488 90)⟩,⟨(R Z1495 u94 94),(R Z5651 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2570 113),Z6559,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,Z7108,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z660 79),(R Z4845 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1852,(R Z5779 u36 36),Z1852,Z1852⟩,⟨(R u86 Z2788 86),(R Z6739 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3602,(R Z7233 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,Z7459,(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R (R Z5038 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2240,(R Z6027 u68 68),Z2240,Z2240⟩,⟨Z3095,(R Z6870 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u86 Z281 86),Z4166,(R Z7692 u94 94),(R u86 Z281 86)⟩,⟨Z1356,(R (R Z5469 u36 36) u87 87),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6231 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),Z6992,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4674,Z7852,(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5692 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6614,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z7129,Z3434,Z3434⟩⟩,⟨⟨Z702,(R (R (R Z4883 u42 42) u72 72) u106 106),Z702,Z702⟩,⟨(R u102 Z1901 102),Z5828,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u40 Z2862 40),(R (R Z6761 u68 68) u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3644,(R Z7254 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3874,(R Z7586 u94 94),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1048 u22 22),Z5115,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2286,Z6071,Z2286,Z2286⟩,⟨Z3120,Z6896,Z3120,Z3120⟩⟩,⟨⟨Z354,(R Z4458 u120 120),(R Z7721 u94 94),Z354⟩,⟨Z1400,(R (R Z5591 u42 42) u106 106),Z1400,Z1400⟩,⟨(R u49 Z2511 49),Z6343,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z7031,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z581,(R Z4726 u120 120),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5730 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2687,Z6683,Z2687,Z2687⟩,⟨Z3493,(R Z7176 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z734 15),(R Z4911 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1970 102),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2943 113),(R Z6792 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3697,(R Z7286 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3978 u72 72),(R Z7633 u94 94),(R Z163 u36 36)⟩,⟨(R Z1154 u24 24),(R Z5144 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2330,(R Z6126 u94 94),Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R Z6915 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4522 u96 96),Z7745,(R u65 Z440 65)⟩,⟨(R u90 Z1436 90),(R Z5615 u36 36),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2537 113),(R Z6495 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z7056,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z618,(R (R Z4765 u72 72) u120 120),Z618,Z618⟩,⟨(R Z1789 u36 36),(R Z5752 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6718 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3555,(R Z7199 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z759 15),(R Z4980 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2038 40),(R Z5872 u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6824 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3739,(R Z7344 u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3795,Z7429,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5015 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2191,(R Z6006 u68 68),Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R Z6848 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4082 u36 36),Z7665,(R u65 Z237 65)⟩,⟨(R u90 Z1330 90),Z5185,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u102 Z2383 102),(R Z6203 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,Z6978,Z3208,Z3208⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4652 u42 42) u106 106),Z7794,(R u90 Z499 90)⟩,⟨Z1503,(R Z5658 u96 96),Z1503,Z1503⟩,⟨(R Z2593 u82 82),Z6566,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3373,Z7113,Z3373,Z3373⟩⟩,⟨⟨Z677,(R (R Z4854 u72 72) u96 96),Z677,Z677⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5784 u36 36),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6746 u68 68),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3615,(R Z7237 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,Z7481,(R u1 Z37 1)⟩,⟨Z963,Z5042,Z963,Z963⟩,⟨Z2249,Z6038,Z2249,Z2249⟩,⟨Z3100,(R Z6875 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u102 Z291 102),Z4184,(R Z7696 u94 94),(R u102 Z291 102)⟩,⟨Z1364,(R Z5487 u87 87),Z1364,Z1364⟩,⟨(R u40 Z2465 40),Z6262,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3241 63),Z6997,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4690,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),Z5704,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z6623,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7135,Z3451,Z3451⟩⟩,⟨⟨Z712,(R (R (R Z4887 u42 42) u72 72) u106 106),Z712,Z712⟩,⟨Z1911,(R (R Z5838 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u40 Z2873 40),(R Z6769 u68 68),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3651,(R Z7263 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,Z7595,(R u1 Z91 1)⟩,⟨(R Z1075 u87 87),Z5125,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2290 u106 106),Z6083,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3124,(R Z6901 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),(R Z4474 u36 36),(R Z7726 u94 94),(R Z374 u24 24)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5601 u42 42) u96 96) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),Z6418,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7036,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z588,(R (R Z4740 u72 72) u96 96),Z588,Z588⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5734 u42 42) u96 96) u106 106),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2694 u120 120),Z6694,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3500,(R Z7183 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z742 79),(R Z4918 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5854 u120 120),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2953 113),(R Z6810 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3706,(R Z7291 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4006 u72 72) u96 96),(R Z7639 u94 94),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1257 u26 26),(R (R (R Z5150 u36 36) u42 42) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2343,Z6146,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6927,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4534 u96 96),Z7757,(R u65 Z449 65)⟩,⟨Z1453,Z5630,Z1453,Z1453⟩,⟨(R u49 Z2542 49),(R Z6526 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7066,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4811 u72 72) u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1799,(R (R Z5765 u36 36) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2744 113),(R Z6722 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z7217 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z763 15),Z4987,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5955 u68 68),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u90 Z3006 90),(R Z6828 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3747,(R Z7350 u94 94),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R Z7436 u94 94),(R u65 Z20 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5019 u36 36),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2217,(R Z6011 u68 68),Z2217,Z2217⟩,⟨Z3071,(R Z6854 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z247,(R Z4110 u120 120),Z7681,Z247⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5192,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u102 Z2394 102),(R Z6215 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3217,(R Z6982 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4658 u42 42) u106 106),Z7812,(R u15 Z518 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5668 u36 36),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),Z6587,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z7117,Z3380,Z3380⟩⟩,⟨⟨Z688,(R (R Z4860 u36 36) u72 72),Z688,Z688⟩,⟨Z1871,(R Z5788 u36 36),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R (R Z6751 u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,(R (R Z7242 u82 82) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7567 u94 94),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5050,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6054,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3109,(R Z6880 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z308 15),Z4422,(R Z7701 u94 94),(R u15 Z308 15)⟩,⟨Z1382,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1382,Z1382⟩,⟨Z2499,Z6298,Z2499,Z2499⟩,⟨(R u127 Z3248 127),Z7007,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z562,Z4704,Z562,Z562⟩,⟨(R Z1631 u24 24),(R (R (R (R Z5710 u36 36) u42 42) u96 96) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2669 u20 20),Z6658,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,Z7163,Z3460,Z3460⟩⟩,⟨⟨(R Z720 u94 94),(R Z4896 u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 Z1956 102),(R (R Z5842 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2914 49),(R Z6777 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3666,(R Z7269 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7609,(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5131 u42 42) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4490,(R Z7731 u94 94),(R u1 Z414 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5605 u96 96) u120 120),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2526 113),Z6442,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z7041 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z607,(R Z4747 u72 72),Z607,Z607⟩,⟨(R u102 Z1750 102),(R Z5738 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2706 49),Z6703,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7187 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4956 u36 36) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1978 40),Z5862,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2961,(R Z6815 u68 68),Z2961,Z2961⟩,⟨Z3724,(R Z7321 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4023 u42 42) u72 72) u106 106),Z7643,(R u1 Z200 1)⟩,⟨(R u90 Z1262 90),(R Z5156 u36 36),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2348,Z6162,Z2348,Z2348⟩,⟨Z3184,(R Z6935 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z459,(R Z4550 u96 96),Z7762,Z459⟩,⟨Z1465,(R (R Z5636 u42 42) u106 106),Z1465,Z1465⟩,⟨(R u49 Z2546 49),Z6539,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z7072,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R (R (R Z5769 u36 36) u42 42) u106 106),Z1809,Z1809⟩,⟨Z2755,(R Z6728 u68 68),Z2755,Z2755⟩,⟨Z3581,(R Z7224 u82 82),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z767 15),(R Z4999 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2104 u42 42),(R (R Z5963 u68 68) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6835 u68 68) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3759,Z7356,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7448,(R u65 Z25 65)⟩,⟨Z934,Z5034,Z934,Z934⟩,⟨Z2229,(R Z6019 u68 68),Z2229,Z2229⟩,⟨Z3087,(R Z6860 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4146 u96 96),Z7687,(R (R Z270 u22 22) u38 38)⟩,⟨Z1344,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6223 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u94 94),(R Z6988 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4664 u42 42) u106 106) u120 120),Z7846,(R u15 Z530 15)⟩,⟨Z1553,(R Z5684 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2621 113),Z6599,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R Z7123 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z692,(R (R Z4866 u36 36) u72 72),Z692,Z692⟩,⟨(R Z1896 u38 38),(R (R (R Z5820 u42 42) u106 106) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z6755 u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,(R (R Z7246 u82 82) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7579 u94 94),(R u1 Z45 1)⟩,⟨Z1038,(R Z5055 u120 120),Z1038,Z1038⟩,⟨Z2276,Z6063,Z2276,Z2276⟩,⟨Z3116,(R Z6884 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4444 u42 42) u106 106),(R Z7708 u94 94),(R u15 Z320 15)⟩,⟨Z1390,(R Z5501 u87 87),Z1390,Z1390⟩,⟨(R Z2504 u104 104),Z6314,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),Z7027,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z573,Z4716,Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5715 u36 36) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6667,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3467,Z7168,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),(R Z4906 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1960 102),(R (R Z5846 u42 42) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2927 49),(R Z6785 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3691,(R Z7281 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,Z7627,(R u65 Z130 65)⟩,⟨Z1145,Z5137,Z1145,Z1145⟩,⟨Z2318,Z6098,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6911 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4506,Z7738,(R u1 Z424 1)⟩,⟨(R u84 Z1429 84),(R Z5611 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2530 113),Z6482,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z7049 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z614,(R (R Z4757 u72 72) u96 96),Z614,Z614⟩,⟨Z1765,(R Z5748 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6711,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7192 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4963 u87 87) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2025 u104 104),(R Z5867 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6819 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3732,Z7333,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4034 u72 72),Z7650,(R u1 Z212 1)⟩,⟨(R u90 Z1268 90),(R (R Z5172 u42 42) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,(R Z6182 u82 82),Z2364,Z2364⟩,⟨Z3192,Z6961,Z3192,Z3192⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4582 u36 36),Z7767,(R (R Z483 u26 26) u42 42)⟩,⟨Z1490,Z5643,Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z6551,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,Z7104,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z4837 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,(R (R (R Z5773 u36 36) u42 42) u106 106),Z1815,Z1815⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6733 u68 68),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3589,(R Z7228 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2121,(R (R Z5986 u68 68) u94 94),Z2121,Z2121⟩,⟨(R u63 Z3035 63),(R Z6839 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3765,Z7368,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R Z7412 u94 94),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5011 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u106 106),(R Z5995 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6845 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4070,Z7659,(R u65 Z227 65)⟩,⟨(R u90 Z1317 90),(R (R Z5177 u42 42) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2377,(R Z6198 u82 82),Z2377,Z2377⟩,⟨Z3199,Z6972,Z3199,Z3199⟩⟩,⟨⟨(R u90 Z491 90),Z4634,Z7791,(R u90 Z491 90)⟩,⟨(R Z1496 u94 94),(R (R Z5653 u36 36) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),Z6561,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z7109,Z3357,Z3357⟩⟩,⟨⟨Z669,(R Z4848 u72 72),Z669,Z669⟩,⟨Z1858,(R (R Z5780 u36 36) u120 120),Z1858,Z1858⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6740 u68 68),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3604,(R Z7234 u82 82),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,Z7464,(R u65 Z34 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨Z3096,(R Z6871 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u102 Z282 102),Z4170,(R Z7693 u94 94),(R u102 Z282 102)⟩,⟨Z1357,(R (R Z5471 u36 36) u87 87),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6234,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z6993,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4676,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5693,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6618,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,Z7132,Z3436,Z3436⟩⟩,⟨⟨Z704,(R (R (R Z4884 u42 42) u72 72) u106 106),Z704,Z704⟩,⟨(R u102 Z1905 102),Z5830,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u40 Z2865 40),(R (R Z6762 u68 68) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3645,(R Z7255 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7589,Z88⟩,⟨(R u86 Z1057 86),(R Z5116 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2287,Z6078,Z2287,Z2287⟩,⟨Z3121,Z6898,Z3121,Z3121⟩⟩,⟨⟨(R u40 Z357 40),Z4462,(R Z7723 u94 94),(R u40 Z357 40)⟩,⟨Z1401,Z5597,Z1401,Z1401⟩,⟨(R u49 Z2512 49),Z6346,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3259 127),Z7032,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z582,Z4732,Z582,Z582⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5731 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2688 84),Z6686,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3495,(R (R Z7177 u82 82) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4914 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z5851 u42 42) u106 106) u120 120),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2946 113),(R Z6806 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3699,(R Z7288 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3979 u72 72),(R Z7634 u94 94),(R (R Z164 u20 20) u36 36)⟩,⟨Z1235,(R (R Z5145 u96 96) u120 120),Z1235,Z1235⟩,⟨Z2331,Z6130,Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R Z6921 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4526 u42 42) u96 96) u106 106),Z7754,(R u65 Z441 65)⟩,⟨(R u84 Z1440 84),(R (R Z5625 u42 42) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2538 113),(R Z6499 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),(R Z7057 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4767 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1796,(R (R (R Z5761 u36 36) u42 42) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2738 113),(R Z6719 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,(R Z7200 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z760 15),(R Z4981 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z2039 40),(R Z5887 u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u90 Z2995 90),(R Z6825 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3741,(R Z7345 u94 94),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,Z7431,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5016 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2193,(R Z6007 u68 68),Z2193,Z2193⟩,⟨(R u127 Z3062 127),(R Z6851 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4092,Z7678,(R u65 Z238 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5187 u120 120),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u102 Z2388 102),(R Z6210 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3209,Z6979,Z3209,Z3209⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4654 u42 42) u106 106),Z7808,(R u90 Z502 90)⟩,⟨Z1504,(R Z5659 u96 96),Z1504,Z1504⟩,⟨Z2594,Z6567,Z2594,Z2594⟩,⟨Z3375,Z7114,Z3375,Z3375⟩⟩,⟨⟨Z679,(R (R Z4855 u72 72) u96 96),Z679,Z679⟩,⟨(R Z1868 u68 68),(R Z5785 u36 36),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6747 u68 68),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3616,(R (R Z7238 u82 82) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,Z7483,(R u1 Z38 1)⟩,⟨(R Z969 u87 87),(R Z5044 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2252,Z6042,Z2252,Z2252⟩,⟨Z3105,(R Z6876 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4186,(R Z7697 u94 94),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1366,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1366,Z1366⟩,⟨Z2477,Z6278,Z2477,Z2477⟩,⟨(R u63 Z3242 63),Z6998,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4694,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R Z5706 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z6626,Z2645,Z2645⟩,⟨Z3452,Z7136,Z3452,Z3452⟩⟩,⟨⟨Z715,(R (R (R Z4888 u42 42) u72 72) u106 106),Z715,Z715⟩,⟨Z1913,(R (R Z5839 u42 42) u106 106),Z1913,Z1913⟩,⟨(R u40 Z2876 40),(R Z6771 u68 68),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3661,(R Z7266 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,Z7596,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5126,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2291 u106 106),Z6086,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3125 63),(R Z6902 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,Z4482,(R Z7727 u94 94),Z406⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5602 u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2521 49),Z6430,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3264,(R Z7037 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z590,(R (R Z4741 u36 36) u72 72),Z590,Z590⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,Z6695,Z2700,Z2700⟩,⟨Z3505,(R Z7184 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z743 79),Z4919,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1975 102),Z5855,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2955 113),(R Z6812 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3716,(R Z7292 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4010 u36 36) u72 72),(R Z7640 u94 94),Z194⟩,⟨(R Z1259 u26 26),(R Z5153 u36 36),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2344,Z6150,Z2344,Z2344⟩,⟨Z3175,Z6928,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),(R Z4538 u96 96),Z7759,(R u65 Z450 65)⟩,⟨Z1455,(R (R Z5633 u42 42) u106 106),Z1455,Z1455⟩,⟨(R u49 Z2543 49),Z6534,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z7067,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z632 15),(R Z4826 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1800,(R Z5766 u36 36),Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R Z6723 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z7219 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z764 15),(R Z4988 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5958 u68 68),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u90 Z3009 90),(R (R Z6829 u68 68) u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3749,(R Z7351 u94 94),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7439 u94 94),(R u65 Z21 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5020 u36 36),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2219,(R Z6014 u68 68),Z2219,Z2219⟩,⟨Z3073,(R Z6857 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z258,Z4118,Z7683,Z258⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R (R Z5436 u42 42) u87 87) u106 106),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R Z2397 u106 106),(R Z6218 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3220,(R Z6983 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4660 u42 42) u106 106),Z7815,(R u15 Z519 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5670 u36 36),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),Z6590,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R Z7118 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z689,(R (R (R (R Z4861 u36 36) u42 42) u72 72) u106 106),Z689,Z689⟩,⟨(R Z1892 u38 38),(R (R Z5817 u42 42) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2820 63),(R (R Z6752 u68 68) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3632,(R (R Z7243 u82 82) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z7568,(R u1 Z42 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z5051 u120 120),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2273,(R Z6058 u94 94),Z2273,Z2273⟩,⟨Z3111,(R Z6881 u68 68),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z309 15),(R Z4426 u96 96),(R Z7702 u94 94),(R u15 Z309 15)⟩,⟨Z1387,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1387,Z1387⟩,⟨(R Z2501 u104 104),Z6302,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3249 127),Z7013,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z565,Z4706,Z565,Z565⟩,⟨Z1659,(R (R Z5712 u36 36) u96 96),Z1659,Z1659⟩,⟨(R (R Z2670 u20 20) u36 36),Z6662,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3463,Z7164,Z3463,Z3463⟩⟩,⟨⟨(R Z721 u94 94),(R Z4899 u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 Z1957 102),(R (R Z5843 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2917 49),(R Z6781 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3668,(R Z7270 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7611,(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5134,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2300,Z6091,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z6907 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4494,(R Z7732 u94 94),(R u1 Z415 1)⟩,⟨(R u90 Z1423 90),(R Z5607 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2527 113),Z6454,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z610,(R (R Z4748 u72 72) u120 120),Z610,Z610⟩,⟨(R u102 Z1751 102),(R Z5743 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2707 49),Z6706,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7189 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,(R Z5863 u120 120),Z2015,Z2015⟩,⟨Z2965,(R Z6816 u68 68),Z2965,Z2965⟩,⟨Z3725,Z7322,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4024 u42 42) u72 72) u106 106),Z7646,(R u1 Z201 1)⟩,⟨(R u90 Z1264 90),(R (R Z5165 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2351,Z6167,Z2351,Z2351⟩,⟨Z3186,Z6936,Z3186,Z3186⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4561 u36 36) u42 42) u106 106),Z7763,(R Z480 u26 26)⟩,⟨Z1467,(R (R Z5637 u42 42) u106 106),Z1467,Z1467⟩,⟨(R u49 Z2547 49),Z6546,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,Z7077,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z646 79),(R Z4832 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,(R (R (R Z5770 u36 36) u42 42) u106 106),Z1812,Z1812⟩,⟨(R Z2774 u38 38),(R Z6729 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3582,(R Z7225 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z768 15),Z5000,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2105 u42 42),(R Z5966 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z6836 u68 68) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3760,Z7359,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,Z7450,(R u65 Z26 65)⟩,⟨Z935,Z5035,Z935,Z935⟩,⟨Z2236,(R Z6022 u68 68),Z2236,Z2236⟩,⟨Z3091,(R Z6861 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4158,(R Z7688 u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨Z1349,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6226 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u94 94),(R Z6989 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4665 u42 42) u106 106),Z7848,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5688 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z6607,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R Z7124 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z693,(R (R Z4867 u36 36) u72 72),Z693,Z693⟩,⟨Z1897,(R (R Z5821 u42 42) u106 106),Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R (R Z6756 u68 68) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R (R Z7247 u82 82) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7582 u94 94),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),Z5056,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2277,Z6066,Z2277,Z2277⟩,⟨Z3117,Z6889,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z341 79),Z4446,(R Z7709 u94 94),(R u79 Z341 79)⟩,⟨Z1392,(R Z5508 u87 87),Z1392,Z1392⟩,⟨(R Z2505 u104 104),Z6330,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3254 127),Z7028,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z576,Z4718,Z576,Z576⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5716 u36 36) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z6670,Z2681,Z2681⟩,⟨Z3488,Z7170,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z730 15),Z4908,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1967 102),(R (R (R Z5847 u42 42) u106 106) u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2930 49),(R Z6788 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3692,(R Z7283 u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z3963 u120 120),Z7630,(R Z139 u68 68)⟩,⟨(R Z1150 u24 24),(R (R Z5138 u36 36) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2319,Z6099,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z6912 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4510,Z7739,(R u1 Z426 1)⟩,⟨Z1430,(R Z5612 u36 36),Z1430,Z1430⟩,⟨(R u113 Z2531 113),Z6487,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z7050 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4758 u36 36) u72 72),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R Z1786 u36 36),(R Z5749 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6713 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z7194 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z754 79),(R Z4964 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),Z5868,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2987 u26 26),(R Z6820 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3733,Z7338,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4038 u72 72) u120 120),Z7651,(R u1 Z213 1)⟩,⟨(R u90 Z1271 90),(R (R Z5173 u42 42) u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6186 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3194,Z6968,Z3194,Z3194⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4586 u36 36),Z7768,(R (R Z484 u26 26) u42 42)⟩,⟨Z1491,(R Z5647 u120 120),Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z6554,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3328,Z7105,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4838 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,(R Z5774 u36 36),Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6736 u68 68),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3591,(R Z7229 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5007 u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2122,(R (R Z5987 u68 68) u94 94),Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6840 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3767,Z7390,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R Z7423 u94 94),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5013 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u106 106),(R Z5998 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6846 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4074,Z7662,(R u65 Z232 65)⟩,⟨(R u90 Z1318 90),Z5178,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2378,(R Z6199 u82 82),Z2378,Z2378⟩,⟨Z3200,Z6976,Z3200,Z3200⟩⟩,⟨⟨Z496,Z4636,Z7792,Z496⟩,⟨(R Z1497 u94 94),(R Z5655 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2573 113),Z6562,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,Z7110,Z3359,Z3359⟩⟩,⟨⟨Z671,(R (R (R Z4849 u36 36) u72 72) u96 96),Z671,Z671⟩,⟨(R Z1865 u104 104),(R Z5781 u36 36),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u102 Z2796 102),(R Z6744 u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3613,(R Z7235 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3842,Z7465,Z35⟩,⟨(R u84 Z952 84),(R (R Z5040 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2242,(R Z6034 u82 82),Z2242,Z2242⟩,⟨Z3097,(R Z6873 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4174,(R Z7694 u94 94),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1361,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6250 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),Z6995,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4678,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5700,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6619,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,Z7133,Z3437,Z3437⟩⟩,⟨⟨Z708,(R (R (R Z4885 u42 42) u72 72) u106 106),Z708,Z708⟩,⟨(R u102 Z1906 102),Z5833,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2870,(R (R Z6763 u68 68) u82 82),Z2870,Z2870⟩,⟨Z3647,(R Z7256 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,Z7592,(R u1 Z89 1)⟩,⟨(R u86 Z1058 86),(R Z5117 u36 36),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2288,Z6079,Z2288,Z2288⟩,⟨Z3122,Z6899,Z3122,Z3122⟩⟩,⟨⟨(R u40 Z360 40),Z4466,(R Z7724 u94 94),(R u40 Z360 40)⟩,⟨Z1404,(R (R Z5598 u36 36) u96 96),Z1404,Z1404⟩,⟨(R u49 Z2514 49),Z6403,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7034,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z585,(R Z4733 u72 72),Z585,Z585⟩,⟨Z1712,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1712,Z1712⟩,⟨(R u84 Z2689 84),Z6690,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3496,(R Z7178 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z737 15),Z4915,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5852 u42 42) u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6807 u68 68) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3701,(R Z7289 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3998 u72 72),(R Z7635 u94 94),(R (R Z165 u20 20) u36 36)⟩,⟨Z1247,(R Z5146 u96 96),Z1247,Z1247⟩,⟨Z2338,Z6131,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6922,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7755,(R u65 Z446 65)⟩,⟨Z1447,Z5626,Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6514 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),Z7058,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1797,(R Z5762 u36 36),Z1797,Z1797⟩,⟨(R u113 Z2739 113),(R (R Z6720 u68 68) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,(R Z7215 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4984 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z2040 40),Z5915,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u90 Z2998 90),(R Z6826 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3745,(R Z7348 u94 94),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,Z7432,(R u1 Z18 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5017 u36 36),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2211,(R Z6009 u68 68),Z2211,Z2211⟩,⟨(R u127 Z3063 127),(R Z6852 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4096 u42 42) u106 106),Z7679,(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5189,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u102 Z2389 102),(R Z6211 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3214,Z6980,Z3214,Z3214⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4656 u42 42) u106 106),Z7809,(R Z507 u106 106)⟩,⟨Z1510,(R (R Z5660 u96 96) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2595 49),Z6570,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,Z7115,Z3376,Z3376⟩⟩,⟨⟨Z683,(R (R Z4857 u72 72) u96 96),Z683,Z683⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5786 u36 36) u120 120),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2806,(R (R Z6748 u68 68) u82 82),Z2806,Z2806⟩,⟨Z3618,(R (R Z7239 u82 82) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,Z7486,(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5047,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2261,Z6043,Z2261,Z2261⟩,⟨Z3107,(R Z6878 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R (R Z4342 u42 42) u87 87) u106 106),(R Z7699 u94 94),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1367,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1367,Z1367⟩,⟨Z2492,Z6286,Z2492,Z2492⟩,⟨(R u63 Z3244 63),Z6999,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4698 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,Z5707,Z1629,Z1629⟩,⟨Z2647,Z6627,Z2647,Z2647⟩,⟨Z3456,Z7149,Z3456,Z3456⟩⟩,⟨⟨(R Z718 u94 94),(R Z4892 u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1923,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1923,Z1923⟩,⟨(R Z2881 u24 24),(R Z6774 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3663,(R Z7267 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,Z7603,(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5127 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2292 u106 106),Z6087,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3126 63),(R Z6904 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4486 u42 42) u106 106),(R Z7728 u94 94),(R u1 Z408 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5603 u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z7038 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z595,(R (R (R Z4744 u42 42) u72 72) u106 106),Z595,Z595⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5736 u42 42) u96 96) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2701 49),Z6698,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3506,(R Z7185 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z744 79),Z4920,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5856,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2956 113),(R Z6813 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3719,(R Z7296 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4018 u72 72),(R Z7641 u94 94),(R u1 Z195 1)⟩,⟨(R Z1260 u26 26),(R (R Z5154 u36 36) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2345,Z6154,Z2345,Z2345⟩,⟨Z3177,Z6929,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4542 u96 96) u120 120),Z7760,(R u65 Z452 65)⟩,⟨Z1457,(R (R Z5634 u42 42) u106 106),Z1457,Z1457⟩,⟨(R u49 Z2544 49),Z6535,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4827 u72 72) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1801,(R Z5767 u36 36),Z1801,Z1801⟩,⟨Z2750,(R Z6726 u68 68),Z2750,Z2750⟩,⟨Z3577,(R Z7222 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z765 15),(R Z4991 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5959 u68 68),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R Z3012 u106 106),(R (R Z6831 u68 68) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3756,(R Z7352 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R Z7440 u94 94),(R u65 Z22 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5029 u42 42) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2223,(R Z6015 u68 68),Z2223,Z2223⟩,⟨Z3085,(R Z6858 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R Z268 u22 22),Z4138,Z7684,(R Z268 u22 22)⟩,⟨Z1341,(R Z5441 u87 87),Z1341,Z1341⟩,⟨Z2401,(R Z6219 u82 82),Z2401,Z2401⟩,⟨Z3224,(R Z6984 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4661 u42 42) u106 106) u120 120),Z7817,(R u15 Z524 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5671 u36 36),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2609 49),Z6594,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,(R Z7119 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z690,(R (R Z4864 u36 36) u72 72),Z690,Z690⟩,⟨(R Z1893 u38 38),(R (R Z5818 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2823 63),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3633,(R (R Z7244 u82 82) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7577,(R u1 Z43 1)⟩,⟨Z1023,Z5052,Z1023,Z1023⟩,⟨Z2274,(R Z6059 u94 94),Z2274,Z2274⟩,⟨Z3113,(R Z6882 u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z314 15),(R Z4430 u36 36),(R Z7703 u94 94),(R u15 Z314 15)⟩,⟨Z1388,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1388,Z1388⟩,⟨(R Z2502 u104 104),Z6310,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3250 127),Z7024,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z567,(R Z4710 u120 120),Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5713 u36 36) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6663,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3464,Z7165,Z3464,Z3464⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4901 u72 72) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u102 Z1958 102),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2920 49),(R (R Z6782 u68 68) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3689,(R Z7278 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3895 u72 72),Z7625,(R u65 Z128 65)⟩,⟨Z1141,(R Z5135 u120 120),Z1141,Z1141⟩,⟨Z2301,Z6094,Z2301,Z2301⟩,⟨(R u63 Z3139 63),(R Z6908 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4498,Z7736,(R u1 Z421 1)⟩,⟨(R u90 Z1424 90),(R Z5609 u36 36),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2528 113),Z6474,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z7043 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4749 u72 72),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u102 Z1757 102),(R Z5745 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2713 49),Z6707,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3536,(R Z7190 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z749 79),(R Z4961 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,Z5864,Z2016,Z2016⟩,⟨Z2966,(R Z6817 u68 68),Z2966,Z2966⟩,⟨Z3726,Z7331,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4026 u72 72),Z7647,(R u1 Z207 1)⟩,⟨(R u90 Z1265 90),Z5168,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2352,(R Z6170 u82 82),Z2352,Z2352⟩,⟨Z3188,Z6943,Z3188,Z3188⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4564 u36 36) u42 42) u106 106),Z7764,(R Z481 u42 42)⟩,⟨Z1470,Z5638,Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z6547,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7080,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4834 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R (R (R (R Z5771 u36 36) u42 42) u106 106) u120 120),Z1813,Z1813⟩,⟨(R Z2775 u22 22),(R Z6730 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3585,(R Z7226 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z785 79),Z5001,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2107 u42 42),(R Z5970 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3030 63),(R (R Z6837 u68 68) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3762,Z7360,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,Z7451,(R u65 Z28 65)⟩,⟨Z937,(R (R Z5036 u42 42) u106 106),Z937,Z937⟩,⟨Z2237,(R Z6023 u68 68),Z2237,Z2237⟩,⟨Z3093,(R Z6862 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4162 u42 42) u106 106),(R Z7689 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1350,(R (R Z5462 u87 87) u96 96),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6227 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u94 94),(R Z6990 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z536,(R (R Z4670 u42 42) u106 106),Z7849,Z536⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5689 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6610,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3425,(R Z7125 u94 94),Z3425,Z3425⟩⟩,⟨⟨Z694,(R (R (R Z4876 u42 42) u72 72) u106 106),Z694,Z694⟩,⟨(R u102 Z1899 102),(R (R Z5822 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6759 u68 68) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3641,(R Z7251 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7584 u94 94),(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),(R Z5094 u87 87),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2278,Z6067,Z2278,Z2278⟩,⟨Z3118,(R Z6890 u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z344 79),Z4450,(R Z7718 u94 94),(R u79 Z344 79)⟩,⟨Z1393,(R Z5587 u96 96),Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z6338,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z7029,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z579,(R Z4722 u120 120),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2682 84),Z6674,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3489,Z7171,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),Z4909,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1968 102),(R (R Z5848 u42 42) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2932 49),(R Z6790 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3694,(R Z7284 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z146,Z3971,Z7631,Z146⟩,⟨(R Z1151 u24 24),(R Z5140 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2326,(R Z6102 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6913 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4514 u36 36) u96 96),Z7742,(R u65 Z434 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5613 u36 36),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2533 113),Z6491,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z7051 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z616 u68 68),(R (R (R Z4761 u42 42) u72 72) u106 106),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R Z1787 u36 36),(R (R Z5750 u96 96) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,(R Z7197 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z757 79),(R Z4965 u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2028 u104 104),(R Z5869 u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6821 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3735,Z7341,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4042 u72 72),Z7655,(R u65 Z221 65)⟩,⟨Z1277,(R (R Z5174 u42 42) u106 106),Z1277,Z1277⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6190 u82 82) u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3195,Z6969,Z3195,Z3195⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4622 u42 42) u106 106),Z7772,(R (R Z485 u26 26) u42 42)⟩,⟨Z1492,Z5648,Z1492,Z1492⟩,⟨(R u113 Z2568 113),Z6555,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3351,Z7106,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1846,(R Z5775 u36 36),Z1846,Z1846⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6737 u68 68) u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3596,(R Z7230 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z811,(R Z5008 u96 96),Z811,Z811⟩,⟨Z2125,(R Z5990 u68 68),Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z6842 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3769,Z7392,Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34420 ok34420)
