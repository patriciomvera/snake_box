import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s22669 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136350381572140) (lf 155653) (lf 155653)) (node (lf 6863008549520194945170) (lf 900818886352863276) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 860285396771553322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 7453376421863937851452) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9731940485) (lf 117658683621440) (lf 9731940485) (lf 9731940485)) (node (lf 103916399648939) (lf 900818886352961588) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 76971719622664) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 10738671766) (lf 8043465042451602014224) (lf 10738671766) (lf 10738671766)) (node (lf 8486466157489772093634) (lf 981894675969933376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016824868412175078228012) (lf 8117477196528920117260) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3244363)) (node (node (lf 1335331) (lf 819738699360550936) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339945998) (lf 105012755791880) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114405) (lf 990899676335603748) (lf 16712114405) (lf 16712114405)) (lf 3506559))) (node (node (node (lf 1597579) (lf 1135002774548742190) (lf 1597579) (lf 1597579)) (node (lf 7852236853) (lf 1135009369000722476) (lf 7852236853) (lf 7852236853)) (node (lf 15101305051) (lf 122607492595762) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 115461874925636) (lf 2105583) (lf 2105583))) (node (node (lf 13892706443) (lf 1008916280780783688) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860077) (lf 8265060178308352278580) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 12616957960) (lf 15906676933) (lf 15906676933)) (lf 3162407)) (node (node (lf 14698111115) (lf 9150404794865009737744) (lf 14698111115) (lf 14698111115)) (node (lf 50033081294923) (lf 1117024657037197376) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 311316) (lf 16175194319) (lf 16175194319)) (lf 3424599)) (node (node (lf 32438747504683) (lf 918817891968090136) (lf 32438747504683) (lf 32438747504683)) (node (lf 16309248211) (lf 860285394758287372) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 801734195516096550) (lf 16577880247) (lf 16577880247)) (lf 963859940119330832))) (node (node (node (lf 13154484357) (lf 1135006070465789987) (lf 13154484357) (lf 13154484357)) (node (lf 3691405351) (lf 1117004865827602476) (lf 3691405351) (lf 3691405351)) (node (lf 16980353229) (lf 107764958036036) (lf 16980353229) (lf 16980353229)) (node (lf 8658067553) (lf 8707809069770579001418) (lf 8658067553) (lf 8658067553))) (node (node (lf 3422724115) (lf 981897979403911246) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 9298167918430513791028) (lf 1564855) (lf 1564855)) (node (lf 2040037) (lf 765688905285795852) (lf 2040037) (lf 2040037)) (lf 3178809)) (node (node (lf 270351) (lf 819738698689380376) (lf 270351) (lf 270351)) (node (lf 8634058123378647646346) (lf 9150666034429723279432) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974511) (lf 720916) (lf 1974511) (lf 1974511)) (lf 3440993)) (node (node (lf 59927477723179) (lf 7896125281440327368728) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106587207) (lf 107764957872148) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 103365502009386) (lf 8255135803) (lf 8255135803)) (lf 900827138058944536))) (node (node (node (lf 10403029131) (lf 107214866481210) (lf 10403029131) (lf 10403029131)) (node (lf 4362510361) (lf 9150404811357684154414) (lf 4362510361) (lf 4362510361)) (node (lf 1153045214564941984) (lf 14764728412) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3219847)) (node (node (lf 10268893331) (lf 1080987066810892384) (lf 10268893331) (lf 10268893331)) (node (lf 11953940561512599404548) (lf 9150512902146787754038) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 7305712370893166362636) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 1564823) (lf 7600842268271616311320) (lf 1564823) (lf 1564823)) (node (lf 112713566560397) (lf 9298276018015710412876) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 882803388063301668) (lf 16309182643) (lf 16309182643)) (lf 3178869)) (node (node (lf 131403384971407) (lf 8265123213309972791320) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348809) (lf 122607492284452) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329235005) (lf 103366038880306) (lf 68727329235005) (lf 68727329235005)) (lf 98966985670700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929061901273685835922) (lf 1008905279020367916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 1004418177033715754) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 12617187388) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 918813498284261508) (lf 123156241842240) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001260109995) (lf 981883680853590068) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 129749619998728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293461)) (node (node (lf 10738671766) (lf 9297843639466133225488) (lf 10738671766) (lf 10738671766)) (node (lf 8486466157489704943750) (lf 1135017065582231616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091597) (lf 129751768203276) (lf 139104396091597) (lf 139104396091597)) (lf 3490125)) (node (node (lf 417827) (lf 7896026202248525037592) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 122608700391432) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664461493) (lf 13556596772) (lf 139104664461493) (lf 139104664461493)) (lf 138549404860483))) (node (node (node (lf 1089541) (lf 900827139937992756) (lf 1089541) (lf 1089541)) (node (lf 33538661720085) (lf 131948912050220) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103053766861) (lf 1099000916571226162) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 134153572876356) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 927853684363739212) (lf 1187857) (lf 1187857)) (node (lf 68723570810925) (lf 9150512901047276126260) (lf 68723570810925) (lf 68723570810925)) (node (lf 7986798631) (lf 1062957271447273480) (lf 7986798631) (lf 7986798631)) (lf 3162411)) (node (node (lf 14832607387) (lf 8855337954478412857360) (lf 14832607387) (lf 14832607387)) (node (lf 99740291233316286277107722) (lf 8855355999663247949896) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 891810587452260372) (lf 16040911023) (lf 16040911023)) (lf 3277145)) (node (node (lf 102816082649227) (lf 1008889885857677336) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 14966423564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 11945787430) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116982327450206224))) (node (node (node (lf 4765048839) (lf 100066497396790) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258023) (lf 1080981565829988396) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 13288333382) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 129756465823826) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013756563) (lf 1117005970372755534) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 900819985864589366) (lf 581699) (lf 581699)) (node (lf 1974473) (lf 9395535884) (lf 1974473) (lf 1974473)) (lf 3359035)) (node (node (lf 778255) (lf 918817891967926296) (lf 778255) (lf 778255)) (node (lf 59928551710789) (lf 8265105227498765598796) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 1062970465587003412) (lf 7986913395) (lf 7986913395)) (lf 3539297)) (node (node (lf 59926403915789) (lf 9150503878454858579992) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215151126) (lf 122609103093780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 107763548586026) (lf 16980598971) (lf 16980598971)) (lf 927848735823216664))) (node (node (node (lf 13624270987) (lf 927843788759089210) (lf 13624270987) (lf 13624270987)) (node (lf 1405189058061565976) (lf 819754092523339828) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 942187) (lf 15839518828) (lf 942187) (lf 942187)) (lf 3326211)) (node (node (lf 12282159251) (lf 1135030264486920288) (lf 12282159251) (lf 12282159251)) (node (lf 15369609413) (lf 9298276005921082507318) (lf 15369609413) (lf 15369609413)) (node (lf 9224444023324234301610) (lf 846753701665669132) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661)) (node (node (lf 8191210140627507527822) (lf 9297942723055982067736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793800333) (lf 9298276019115222040654) (lf 121509793800333) (lf 121509793800333)) (node (lf 13724918087124272316468) (lf 945853783786012708) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3252619)) (node (node (lf 16174669969) (lf 8855446045267516456984) (lf 16174669969) (lf 16174669969)) (node (lf 48934106505241) (lf 122609103093796) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658288700) (lf 7748515314347014651954) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 10939269164)))) (node (node (node (node (lf 1335429) (lf 900815593925050414) (lf 1335429) (lf 1335429)) (node (lf 3557187605) (lf 100059853537324) (lf 3557187605) (lf 3557187605)) (node (lf 68725987057755) (lf 1004406082942500914) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 1062952873400926268) (lf 1056879) (lf 1056879))) (node (node (lf 3154255887) (lf 136350381572160) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150619963546) (lf 1135006070465888308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 108856349065224) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 3959644171) (lf 1116971880478507024) (lf 3959644171) (lf 3959644171)) (node (lf 48933166964745) (lf 1117004865827602496) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080994218402152652) (lf 8707854071681992327180) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3490127)) (node (node (lf 10773348927599370608674) (lf 9150404799263056248856) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 50033618214931) (lf 1826824) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 14093533220) (lf 8121147479) (lf 8121147479)) (lf 810737552788455440))) (node (node (node (lf 4630585349) (lf 981883685752750132) (lf 4630585349) (lf 4630585349)) (node (lf 134702859460787) (lf 963880277192015916) (lf 134702859460787) (lf 134702859460787)) (node (lf 16980386013) (lf 14966816828) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 115462009143366) (lf 2023647) (lf 2023647))) (node (node (lf 1224996691971784712) (lf 1008918479804039244) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16980091061) (lf 9150548929844295155764) (lf 16980091061) (lf 16980091061)) (node (lf 1892551) (lf 111056580591624) (lf 1892551) (lf 1892551)) (lf 3391789)) (node (node (lf 14832607373) (lf 8265105194513416765456) (lf 14832607373) (lf 14832607373)) (node (lf 113813212455051) (lf 8265105225299742343240) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723052) (lf 891820483057057812) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178845)) (node (node (lf 1053944579064422562) (lf 7527172385566955733016) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482309) (lf 1098983321835044876) (lf 16443482309) (lf 16443482309)) (node (lf 8121131097) (lf 13153894438) (lf 8121131097) (lf 8121131097)) (lf 783715955561054232))) (node (node (node (lf 40133852274697) (lf 927841589735833654) (lf 40133852274697) (lf 40133852274697)) (node (lf 1107989974220161174) (lf 1135030259721961516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827023) (lf 13556768842) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 16375513176) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182836929063844724740) (lf 1008923977362178134) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1630403) (lf 1008906378532094006) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1098955282677268492) (lf 7315742795) (lf 7315742795)) (lf 3375425)) (node (node (lf 1319055) (lf 1080947480969183256) (lf 1319055) (lf 1319055)) (node (lf 59928551710733) (lf 8855419052257054507084) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 129749620146212) (lf 16577896691) (lf 16577896691)) (lf 3342701)) (node (node (lf 1433647) (lf 8855364980474223640600) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 122609640030228) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 8707755008982864412714) (lf 16846250171) (lf 16846250171)) (lf 1008895936929988632))) (node (node (node (lf 42334217707533) (lf 1116999922454822970) (lf 42334217707533) (lf 42334217707533)) (node (lf 33539064487963) (lf 9150404814656219037748) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990885) (lf 1062972121699680338) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 14429905047) (lf 684626311150501904) (lf 14429905047) (lf 14429905047)) (node (lf 47834058006599) (lf 1135009369000771642) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722662957) (lf 107761535320076) (lf 62129722662957) (lf 62129722662957)) (lf 3260743)) (node (node (lf 4362346513) (lf 7527082313574408159256) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 8855446079352376918102) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114419) (lf 103359999082532) (lf 16712114419) (lf 16712114419)) (lf 3219847)) (node (node (lf 32439284441139) (lf 9298239960631389061144) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 122609640030244) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105067180253) (lf 11946098738) (lf 139105067180253) (lf 139105067180253)) (lf 112161125400620)))) (node (node (node (node (lf 1335431) (lf 981880387217866798) (lf 1335431) (lf 1335431)) (node (lf 64324987412517) (lf 102258876825644) (lf 64324987412517) (lf 64324987412517)) (node (lf 1567305453124927564) (lf 11946156082) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 909407) (lf 111063828348996) (lf 909407) (lf 909407))) (node (node (lf 9731956871) (lf 918844288233209928) (lf 9731956871) (lf 9731956871)) (node (lf 35738222026797) (lf 9150485879449511854132) (lf 35738222026797) (lf 35738222026797)) (node (lf 1941733) (lf 134148203511816) (lf 1941733) (lf 1941733)) (lf 3227941)) (node (node (lf 1532059) (lf 8264952072126085890064) (lf 1532059) (lf 1532059)) (node (lf 1477229061188648968) (lf 1117010363385823296) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1957999) (lf 294932) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 10846928735012479320070) (lf 8264979098121896673304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12470512453668770955282) (lf 134155384815624) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 16375513124) (lf 16712130791) (lf 16712130791)) (lf 107212047908880))) (node (node (node (lf 2483200005) (lf 1080962877555081268) (lf 2483200005) (lf 2483200005)) (node (lf 16376045746) (lf 1135017065582231596) (lf 16376045746) (lf 16376045746)) (node (lf 16980386013) (lf 13154902084) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 134153707094086) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87970662170764) (lf 1135019267223158860) (lf 87970662170764) (lf 87970662170764)) (node (lf 516155) (lf 9150566944242804670516) (lf 516155) (lf 516155)) (node (lf 2040039) (lf 129749620555784) (lf 2040039) (lf 2040039)) (lf 3408175)) (node (node (lf 990895282853200012) (lf 9150666003643397701648) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 129207314768011) (lf 8855419050058031251528) (lf 129207314768011) (lf 129207314768011)) (node (lf 202318730371182) (lf 990899676335603732) (lf 202318730371182) (lf 202318730371182)) (lf 3342685)) (node (node (lf 33538124898341) (lf 8855337958876459368472) (lf 33538124898341) (lf 33538124898341)) (node (lf 16376283332) (lf 105015306240020) (lf 16376283332) (lf 16376283332)) (node (lf 140754200477940) (lf 15838576678) (lf 140754200477940) (lf 140754200477940)) (lf 878301993096364056))) (node (node (node (lf 2885787659) (lf 1116992774085738550) (lf 2885787659) (lf 2885787659)) (node (lf 8120623157) (lf 810743594733699118) (lf 8120623157) (lf 8120623157)) (node (lf 12987084341976450695200) (lf 14966997074) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17248952545)) (node (node (lf 1243022085866012676) (lf 1008926174237950042) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11953940561512800755778) (lf 9150485880549023481910) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16846266603) (lf 765688908372852748) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 1269903) (lf 6715398552731947221016) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 9150593979034708475980) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 93464394285092) (lf 16577880275) (lf 16577880275)) (lf 3457393)) (node (node (lf 11142328850567594819598) (lf 8265105198911463276568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999917328870719638) (lf 134153237331988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732084845) (lf 129753781469226) (lf 68727732084845) (lf 68727732084845)) (lf 1116999920173121560))) (node (node (node (lf 9887797121270128132100) (lf 112161125400640) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 67623924949035) (lf 8043618184630142189620) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 1099008066416705644) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 48929945329673) (lf 684626312492679184) (lf 48929945329673) (lf 48929945329673)) (node (lf 127007486189767) (lf 9298077849736501100602) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792233005) (lf 7453376395475658784780) (lf 68726792233005) (lf 68726792233005)) (lf 3457353)) (node (node (lf 1319057) (lf 8264952076524132401176) (lf 1319057) (lf 1319057)) (node (lf 1062970472097415308) (lf 9150666047623862812768) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662517) (lf 909834881834975268) (lf 16443662517) (lf 16443662517)) (lf 3506557)) (node (node (lf 100617462112403) (lf 1116988373152940076) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 122608700391462) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 107764756545596) (lf 141304224653533) (lf 141304224653533)) (lf 119857706909740))))) (node (node (node (node (node (lf 286725) (lf 136352529055788) (lf 286725) (lf 286725)) (node (lf 8929061901273753084066) (lf 918833285130780716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675210) (lf 882810541734133802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 108864268189756) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 112709673787525) (lf 117660831105088) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916399648923) (lf 918833285130879028) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 2416082952) (lf 1925283) (lf 1925283)) (lf 3178773)) (node (node (lf 10738671766) (lf 8264825971336519286800) (lf 10738671766) (lf 10738671766)) (node (lf 7896134315035445444742) (lf 1008916274136809536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 8707773006888699510796) (lf 139104396091627) (lf 139104396091627)) (lf 3260747)) (node (node (lf 303139) (lf 7379517368183718068248) (lf 303139) (lf 303139)) (node (lf 12322920488879339913230) (lf 14965440520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641205941) (lf 1062957271447273508) (lf 136905641205941) (lf 136905641205941)) (lf 3539327))) (node (node (node (lf 1335443) (lf 837768497676632116) (lf 1335443) (lf 1335443)) (node (lf 3557072917) (lf 109955995140140) (lf 3557072917) (lf 3557072917)) (node (lf 14832853197) (lf 990896933328093234) (lf 14832853197) (lf 14832853197)) (node (lf 2105567) (lf 13154058308) (lf 2105567) (lf 2105567))) (node (node (lf 11745222791) (lf 1080973872671359048) (lf 11745222791) (lf 11745222791)) (node (lf 35738221977645) (lf 8855355988668131672116) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 1062952873400696840) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 14698373275) (lf 9150422809263519252496) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385855918146) (lf 1135039055815114816) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943823) (lf 129749620146196) (lf 16040943823) (lf 16040943823)) (lf 3473751)) (node (node (lf 32438613270539) (lf 927825091357048856) (lf 32438613270539) (lf 32438613270539)) (node (lf 14698569875) (lf 882810539720867852) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 846770192460890150) (lf 16577781975) (lf 16577781975)) (lf 981874338628845584))) (node (node (node (lf 1105927) (lf 1135006073083625524) (lf 1105927) (lf 1105927)) (node (lf 3691405335) (lf 1135019264605519916) (lf 3691405335) (lf 3691405335)) (node (lf 794719) (lf 122608700555332) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 8707854105766852788298) (lf 8658067521) (lf 8658067521))) (node (node (lf 5570207763) (lf 1008919577168183374) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 9150666023434607001652) (lf 1564847) (lf 1564847)) (node (lf 1876169) (lf 801717702841630732) (lf 1876169) (lf 1876169)) (lf 3211577)) (node (node (lf 778273) (lf 837753097467297816) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 9298239987019668127816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 15838576660) (lf 1974509) (lf 1974509)) (lf 3473761)) (node (node (lf 59926403964941) (lf 8043699234030272217112) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426915254355) (lf 122608700391444) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599027) (lf 846770194340085802) (lf 16980599027) (lf 16980599027)) (lf 918823944382414872))) (node (node (node (lf 11476770955) (lf 900822190994817082) (lf 11476770955) (lf 11476770955)) (node (lf 8120705077) (lf 900815587818078254) (lf 8120705077) (lf 8120705077)) (node (lf 140752589668512) (lf 14967079004) (lf 140752589668512) (lf 140752589668512)) (lf 3285391)) (node (node (lf 10268893319) (lf 1117015863829921888) (lf 10268893319) (lf 10268893319)) (node (lf 13758963909) (lf 8855446061760190873654) (lf 13758963909) (lf 13758963909)) (node (lf 16846250187) (lf 7305757406889440149516) (lf 16846250187) (lf 16846250187)) (lf 3227973)) (node (node (lf 1826967) (lf 8264925054926368129048) (lf 1826967) (lf 1826967)) (node (lf 130306960629963) (lf 8855419053356566134862) (lf 130306960629963) (lf 130306960629963)) (node (lf 2007157) (lf 891810587452260388) (lf 2007157) (lf 2007157)) (lf 3277173)) (node (node (lf 1071961176664260750) (lf 8855419023669752184856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526963769431) (lf 122608163455012) (lf 66526963769431) (lf 66526963769431)) (node (lf 68726792364093) (lf 9002857882564526833714) (lf 68726792364093) (lf 68726792364093)) (lf 107214463729708)))) (node (node (node (node (lf 1106053) (lf 837765199141748782) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 1080962874132037676) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 990896932791222314) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 120958896275516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1171471) (lf 123158389325888) (lf 1171471) (lf 1171471)) (node (lf 7010609527555859234970) (lf 1008905279020466228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 93461307228168) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 1310873) (lf 810727101253910544) (lf 1310873) (lf 1310873)) (node (lf 1646665) (lf 981896874993221696) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 134149814779916) (lf 139104127590605) (lf 139104127590605)) (lf 3359055)) (node (node (lf 1400995) (lf 8043600154838469885976) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 122608834625544) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549813) (lf 945866977925742628) (lf 16980549813) (lf 16980549813)) (lf 734170311808974864))) (node (node (node (lf 872488965) (lf 918833290969448500) (lf 872488965) (lf 872488965)) (node (lf 64325524299813) (lf 136347495432236) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832853197) (lf 882810542942093372) (lf 14832853197) (lf 14832853197)) (node (lf 2056415) (lf 8707809066472044118084) (lf 2056415) (lf 2056415))) (node (node (lf 10035172900632860393480) (lf 927853686511222860) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12685107381) (lf 9298086853637220974644) (lf 12685107381) (lf 12685107381)) (node (lf 6912794663) (lf 1098986069003108360) (lf 6912794663) (lf 6912794663)) (lf 3195179)) (node (node (lf 12684894349) (lf 8043708236831480463376) (lf 12684894349) (lf 12684894349)) (node (lf 99740291233317385788735498) (lf 9150503904843137646664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 11945787412) (lf 16040714415) (lf 16040714415)) (lf 3359067)) (node (node (lf 129205167055019) (lf 1080947480969347096) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832787653) (lf 945860934504169484) (lf 14832787653) (lf 14832787653)) (node (lf 2039929) (lf 891816085010481190) (lf 2039929) (lf 2039929)) (lf 1134996725959720976))) (node (node (node (lf 13355835527) (lf 107214598045750) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 1117010363385823276) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843423) (lf 14966898758) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 134154512400466) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161240211) (lf 1135020366734786638) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 918834384642506806) (lf 614467) (lf 614467)) (node (lf 2040009) (lf 945832893064970252) (lf 2040009) (lf 2040009)) (lf 3391803)) (node (node (lf 86441664369572614215221262) (lf 927825091356885016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 42336231399437) (lf 9150548943038434689100) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 93461307244580) (lf 7852679251) (lf 7852679251)) (lf 3342691)) (node (node (lf 59927477723149) (lf 9298077831044803428376) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215052822) (lf 1564692) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 7748515309948968140842) (lf 16846315739) (lf 16846315739)) (lf 963859940656201752))) (node (node (node (lf 11476885643) (lf 981886984287633466) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058732654616) (lf 7379517383576880857140) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 106994141370981130044981282) (lf 16375513183) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 14429642899) (lf 1135039058432458864) (lf 14429642899) (lf 14429642899)) (node (lf 13758931077) (lf 900822184887844922) (lf 13758931077) (lf 13758931077)) (node (lf 1941613) (lf 8707709956493916209164) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 2214797329) (lf 6715425574329711493144) (lf 2214797329) (lf 2214797329)) (node (lf 130305886822541) (lf 8265123247394833252438) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936101522781798452) (lf 1098976173398310948) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3424633)) (node (node (lf 1974417) (lf 9150593950447406153752) (lf 1974417) (lf 1974417)) (node (lf 66526426882073) (lf 1564708) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672121417788) (lf 7453376416366379712562) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 13086752812)))) (node (node (node (node (lf 1597573) (lf 918829992434565166) (lf 1597573) (lf 1597573)) (node (lf 7852171315) (lf 900819985864507436) (lf 7852171315) (lf 7852171315)) (node (lf 68725718605901) (lf 882810542271004722) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056863) (lf 7453376426261984362564) (lf 1056863) (lf 1056863))) (node (node (lf 5301739535) (lf 136352529055808) (lf 5301739535) (lf 5301739535)) (node (lf 9224227823600260169882) (lf 7896107282434980642868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 294920) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 6107389979) (lf 6715425569931664982032) (lf 6107389979) (lf 6107389979)) (node (lf 48933166948361) (lf 1135019264605519936) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135039063399416012) (lf 97859890610196) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3539279)) (node (node (lf 10773348923200854310916) (lf 9297978751853001097240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12470512453668972421186) (lf 115461539381256) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 720932) (lf 8121147447) (lf 8121147447)) (lf 819744752043212816))) (node (node (node (lf 1409392645) (lf 981891933230809140) (lf 1409392645) (lf 1409392645)) (node (lf 12617949362) (lf 1008916274136809516) (lf 12617949362) (lf 12617949362)) (node (lf 1843421) (lf 1004418178241675324) (lf 1843421) (lf 1843421)) (node (lf 2023615) (lf 13288276038) (lf 2023615) (lf 2023615))) (node (node (lf 1224996691971768328) (lf 1080976071694614604) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138551150198964) (lf 9298122882434240004148) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911047) (lf 720904) (lf 16040911047) (lf 16040911047)) (lf 3457325)) (node (node (lf 103364831690892) (lf 9150548910053085855760) (lf 103364831690892) (lf 103364831690892)) (node (lf 129207314784459) (lf 8855401035659521736776) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723052) (lf 909834881834975252) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244381)) (node (node (lf 1053937981793255562) (lf 7600959361861928157208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134155184259268) (lf 14965571604) (lf 134155184259268) (lf 134155184259268)) (node (lf 13872528070710259515480) (lf 13288128550) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 878297595049787416))) (node (node (node (lf 9739988966106397196292) (lf 963877534855512118) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135252682399894) (lf 1117024657037197356) (lf 135252682399894) (lf 135252682399894)) (node (lf 1843297) (lf 14966931530) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 129757136912476) (lf 17249050865) (lf 17249050865))) (node (node (lf 1243006692703223812) (lf 1080981569252753494) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1663171) (lf 1080963973643763766) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 6936741460621285212172) (lf 7315742763) (lf 7315742763)) (lf 3408193)) (node (node (lf 1564833) (lf 1116976278525018136) (lf 1564833) (lf 1564833)) (node (lf 59929625468997) (lf 9150566957436944203852) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846332147) (lf 846770192460890148) (lf 16846332147) (lf 16846332147)) (lf 3285391)) (node (node (lf 61026049810471) (lf 9150512885654113337368) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164759) (lf 14965997588) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846119099) (lf 111062083518506) (lf 16846119099) (lf 16846119099)) (lf 1008913529116033048))) (node (node (node (lf 9887652990688889487364) (lf 1135009371618508858) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 67624059232307) (lf 837768491032854580) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876163) (lf 1098993770618060882) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 1253401) (lf 1253401)) (node (lf 98530627489893313900199942) (lf 9150485882748046737466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930637) (lf 7748515293456293724172) (lf 68727060930637) (lf 68727060930637)) (lf 3293511)) (node (node (lf 6509830161) (lf 7600869289869380583448) (lf 6509830161) (lf 6509830161)) (node (lf 1062962225558880396) (lf 9150593984532266614870) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905641320629) (lf 1062952873400696868) (lf 136905641320629) (lf 136905641320629)) (lf 3375485)) (node (node (lf 92487031319406406334308386) (lf 9298275989428408090648) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426767385) (lf 14965997604) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067180221) (lf 129754318340146) (lf 139105067180221) (lf 139105067180221)) (lf 112163272884268)))) (node (node (node (node (lf 1597575) (lf 1008901984982138926) (lf 1597575) (lf 1597575)) (node (lf 64324987412501) (lf 900822184887795756) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101305051) (lf 14966734898) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 7748542345840383574084) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745239183) (lf 963880284506996808) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311931) (lf 9298059832039456702516) (lf 68723839311931) (lf 68723839311931)) (node (lf 2007269) (lf 846770192460890120) (lf 2007269) (lf 2007269)) (lf 3260709)) (node (node (lf 1794203) (lf 9150395787665754980368) (lf 1794203) (lf 1794203)) (node (lf 13490512069) (lf 1080987063388209216) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 115454224138260) (lf 7584211023) (lf 7584211023)) (lf 3293523)) (node (node (lf 10847144907794593103878) (lf 9150422813661565763608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 105012755857420) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 129749620555812) (lf 16712130775) (lf 16712130775)) (lf 900809545336029200))) (node (node (node (lf 4630683653) (lf 1080971125033140276) (lf 4630683653) (lf 4630683653)) (node (lf 134153036538034) (lf 981896874993221676) (lf 134153036538034) (lf 134153036538034)) (node (lf 16980353229) (lf 13154115652) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 13556711498) (lf 2105473) (lf 2105473))) (node (node (lf 1204243) (lf 1135019269370642508) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 9298140896832749518900) (lf 516151) (lf 516151)) (node (lf 1892553) (lf 891789696731086860) (lf 1892553) (lf 1892553)) (lf 3506479)) (node (node (lf 120958896783500) (lf 9298275985030361579536) (lf 120958896783500) (lf 120958896783500)) (node (lf 8634058124478226456770) (lf 8855446071655795523656) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 202318730371180) (lf 1062957271447273492) (lf 202318730371180) (lf 202318730371180)) (lf 3318163)) (node (node (lf 24741897609229) (lf 9150485864056349065240) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184259268) (lf 122607492284436) (lf 134155184259268) (lf 134155184259268)) (node (lf 2056315) (lf 6936777505910978658346) (lf 2056315) (lf 2056315)) (lf 89620398735384))) (node (node (node (lf 5033271307) (lf 1116999922186387510) (lf 5033271307) (lf 5033271307)) (node (lf 4362526745) (lf 9150395804158429397038) (lf 4362526745) (lf 4362526745)) (node (lf 12987084341976450662432) (lf 1564760) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 1157563659344281824)) (node (node (lf 1243022086067363844) (lf 1080983768276009050) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11953832472922519257092) (lf 9298059833138968330294) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906726091) (lf 8707628891700623392780) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 1564827) (lf 6862972505321892069400) (lf 1564827) (lf 1564827)) (node (lf 12249124504285601153036) (lf 9298167931624653324364) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 1062942977795899428) (lf 16577880243) (lf 16577880243)) (lf 3482023)) (node (node (lf 11745452175) (lf 8855401009271242670104) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553951382) (lf 134155384815636) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 134151828045866) (lf 70926889558125) (lf 70926889558125)) (lf 1134996726496591896))) (node (node (node (lf 9731940491) (lf 112163272884288) (lf 9731940491) (lf 9731940491)) (node (lf 94902964506261946789871642) (lf 8264979113515059462196) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892547) (lf 76968229961736) (lf 1892547) (lf 1892547)) (lf 3375377)) (node (node (lf 5972893717) (lf 7379382255796850196496) (lf 5972893717) (lf 5972893717)) (node (lf 113812943986823) (lf 918844280247222336) (lf 113812943986823) (lf 113812943986823)) (node (lf 110016824881924623630630988) (lf 8707754992490189996044) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490121)) (node (node (lf 1843361) (lf 8855247886883911794712) (lf 1843361) (lf 1843361)) (node (lf 1695823) (lf 9298240000213807661152) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 13153894436) (lf 139104933028069) (lf 139104933028069)) (lf 3359103)) (node (node (lf 133602945179827) (lf 819754091852234796) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626206978123) (lf 1564710) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653501) (lf 7748515319844572790844) (lf 141304224653501) (lf 141304224653501)) (lf 123156241842220))))) (node (node (node (node (node (lf 155655) (lf 138549404860460) (lf 155655) (lf 155655)) (node (lf 8929043885775664726162) (lf 963869282075574316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191345281055680184474) (lf 1004413778987139114) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 111063291478076) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13758505101) (lf 119857706909760) (lf 13758505101) (lf 13758505101)) (node (lf 103916399583387) (lf 927840484519837748) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 107756703088648) (lf 1990851) (lf 1990851)) (lf 3227925)) (node (node (lf 10738671766) (lf 8855121781696298680336) (lf 10738671766) (lf 10738671766)) (node (lf 8486430125394151096454) (lf 1080973869248479296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639757) (lf 9395961868) (lf 139104127639757) (lf 139104127639757)) (lf 3342667)) (node (node (lf 319523) (lf 7527091320773662916632) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 14965571592) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114357) (lf 13288128548) (lf 16712114357) (lf 16712114357)) (lf 10939293740))) (node (node (node (lf 1597587) (lf 878304193998700596) (lf 1597587) (lf 1597587)) (node (lf 7852171301) (lf 112155286831148) (lf 7852171301) (lf 7852171301)) (node (lf 16980353243) (lf 1062954527366152242) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 120959433146436) (lf 2105535) (lf 2105535))) (node (node (lf 13892706439) (lf 1117002669690388552) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311925) (lf 9150503893848021368884) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 13153894408) (lf 1892455) (lf 1892455)) (lf 3309863)) (node (node (lf 12684845197) (lf 1008885487811166224) (lf 12684845197) (lf 12684845197)) (node (lf 99739700883462732043010058) (lf 1135043453861691456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 93464394285076) (lf 16040943791) (lf 16040943791)) (lf 3178841)) (node (node (lf 90068884478223274941366282) (lf 963853888912883736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309182611) (lf 1004413776973873164) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 11408850982) (lf 16577781943) (lf 16577781943)) (lf 1008895936393117712))) (node (node (node (lf 2617319431) (lf 1135006070465912884) (lf 2617319431) (lf 2617319431)) (node (lf 3691307031) (lf 1117005965339246636) (lf 3691307031) (lf 3691307031)) (node (lf 778331) (lf 1062957277017636932) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 14093582418) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013723795) (lf 1080977171206242382) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 9298239976024551850036) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712081609) (lf 846753699786424332) (lf 16712081609) (lf 16712081609)) (lf 3277113)) (node (node (lf 221199) (lf 83567179038744) (lf 221199) (lf 221199)) (node (lf 1679437) (lf 9298276015816687157320) (lf 1679437) (lf 1679437)) (node (lf 17248952557) (lf 16375513108) (lf 17248952557) (lf 17248952557)) (lf 3490145)) (node (node (lf 33538124849165) (lf 8265060162915189489688) (lf 33538124849165) (lf 33538124849165)) (node (lf 65426915254343) (lf 122608834625556) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599019) (lf 8707709972986590625834) (lf 16980599019) (lf 16980599019)) (lf 918841536568459288))) (node (node (node (lf 13624254603) (lf 918836589504331834) (lf 13624254603) (lf 13624254603)) (node (lf 8120606745) (lf 1116988373153087534) (lf 8120606745) (lf 8120606745)) (node (lf 942181) (lf 15839256684) (lf 942181) (lf 942181)) (lf 3293443)) (node (node (lf 12282175639) (lf 1117015865977405536) (lf 12282175639) (lf 12282175639)) (node (lf 112713432342661) (lf 9150593966940080570422) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846250155) (lf 103363488743436) (lf 16846250155) (lf 16846250155)) (lf 3260741)) (node (node (lf 1564815) (lf 8855220865286147522584) (lf 1564815) (lf 1564815)) (node (lf 130305886871693) (lf 8855446074954330406990) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867061) (lf 909824986230177828) (lf 68727597867061) (lf 68727597867061)) (lf 3309941)) (node (node (lf 1433745) (lf 9150566928849641881624) (lf 1433745) (lf 1433745)) (node (lf 53332287348761) (lf 122608700391460) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672658419804) (lf 7305793456577180106802) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 100066497314860)))) (node (node (node (node (lf 1138821) (lf 95668450885678) (lf 1138821) (lf 1138821)) (node (lf 4094074931) (lf 1116991671687872556) (lf 4094074931) (lf 4094074931)) (node (lf 1810525) (lf 1062972119015325738) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 129754989428796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1140973579) (lf 131952334995520) (lf 1140973579) (lf 1140973579)) (node (lf 9224227824150620029098) (lf 1080962874132135988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 103358119837704) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 3959644179) (lf 79169132527632) (lf 3959644179) (lf 3959644179)) (node (lf 48933166964805) (lf 1008918473160097856) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298240007368016167116) (lf 8707809035685718540300) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408207)) (node (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 1564680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 990902974870536228) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 89619861700624))) (node (node (node (lf 1409359877) (lf 918841538447507508) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299797) (lf 138546787123244) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980353243) (lf 1004413780195098684) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 8707854102468317904964) (lf 2056383) (lf 2056383))) (node (node (lf 1224988445433233416) (lf 981896882039767116) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 139100906021045) (lf 8265105214304626065460) (lf 139100906021045) (lf 139100906021045)) (node (lf 1958119) (lf 13288128520) (lf 1958119) (lf 1958119)) (lf 3309867)) (node (node (lf 14832377997) (lf 8265069165716397735952) (lf 14832377997) (lf 14832377997)) (node (lf 120410416455883) (lf 9298077857433082495048) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 945853783786012692) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835)) (node (node (lf 129204361715851) (lf 1116976278525181976) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482323) (lf 1004418175020449804) (lf 16443482323) (lf 16443482323)) (node (lf 8121147509) (lf 12616957990) (lf 8121147509) (lf 8121147509)) (lf 89620398571544))) (node (node (node (lf 13355901063) (lf 900827140072210486) (lf 13355901063) (lf 13355901063)) (node (lf 104465887019158) (lf 1080987063388209196) (lf 104465887019158) (lf 104465887019158)) (node (lf 1827035) (lf 122608834773062) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 14764703832) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161436819) (lf 981902377450422358) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 927841584031465526) (lf 680003) (lf 680003)) (node (lf 1117024664420122824) (lf 76971719819276) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3506491)) (node (node (lf 1319067) (lf 963853888912719896) (lf 1319067) (lf 1319067)) (node (lf 59929625469003) (lf 9298122895628379537484) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 103358119854116) (lf 7852679219) (lf 7852679219)) (lf 3244397)) (node (node (lf 11068316684945203691532) (lf 8043708241229526974488) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 103367511432038389123694614) (lf 778260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315707) (lf 882798991359115306) (lf 16846315707) (lf 16846315707)) (lf 963877532842246168))) (node (node (node (lf 13624500363) (lf 1008908582051905594) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 8264961099116549947444) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 16376389748) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 12282159239) (lf 1135043456478969976) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 918836583665762362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930661) (lf 7305793435686459179020) (lf 68727060930661) (lf 68727060930661)) (lf 3211591)) (node (node (lf 4362346521) (lf 810731500105793560) (lf 4362346521) (lf 4362346521)) (node (lf 130306960629901) (lf 9150566962934502342742) (lf 130306960629901) (lf 130306960629901)) (node (lf 13724936103172250566708) (lf 882808885621522468) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3449251)) (node (node (lf 16107552912) (lf 9298167903037351002136) (lf 16107552912) (lf 16107552912)) (node (lf 66526963769417) (lf 778276) (lf 66526963769417) (lf 66526963769417)) (node (lf 139105067245805) (lf 7748524321546269409330) (lf 139105067245805) (lf 139105067245805)) (lf 109962102112300)))) (node (node (node (node (lf 1138823) (lf 918841538044854318) (lf 1138823) (lf 1138823)) (node (lf 33538661834789) (lf 1080963973643681836) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057741) (lf 1004411580500721714) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007727) (lf 108864805060676) (lf 1007727) (lf 1007727))) (node (node (lf 5301985295) (lf 138549404860480) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 8265042163909842763828) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 5905874952) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 1269907) (lf 810727102059282448) (lf 1269907) (lf 1269907)) (node (lf 1477229061188665412) (lf 1117005965339246656) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1135037413930598604) (lf 107756703219732) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162451)) (node (node (lf 10773348927598900822020) (lf 837753097870065688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12470404365078690807826) (lf 122609640030216) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 14764703780) (lf 7986667575) (lf 7986667575)) (lf 837759150552727568))) (node (node (node (lf 2483134469) (lf 1008905283517022260) (lf 2483134469) (lf 2483134469)) (node (lf 134153036538034) (lf 1080973869248479276) (lf 134153036538034) (lf 134153036538034)) (node (lf 139103322218701) (lf 1004411581708681284) (lf 139103322218701) (lf 139103322218701)) (node (lf 1958111) (lf 120959567364166) (lf 1958111) (lf 1958111))) (node (node (lf 9731956877) (lf 1080976073842098252) (lf 9731956877) (lf 9731956877)) (node (lf 1564735) (lf 8265123228703135580212) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 15838576648) (lf 16577781959) (lf 16577781959)) (lf 3522861)) (node (node (lf 120957017735308) (lf 8265123208911926280208) (lf 120957017735308) (lf 120957017735308)) (node (lf 120410282221707) (lf 9150548940839411433544) (lf 120410282221707) (lf 120410282221707)) (node (lf 202317723713644) (lf 13153894420) (lf 202317723713644) (lf 202317723713644)) (lf 3277149)) (node (node (lf 1053944578863022218) (lf 7896107267041817853976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14765670596) (lf 14965587988) (lf 14765670596) (lf 14765670596)) (node (lf 16712130805) (lf 720934) (lf 16712130805) (lf 16712130805)) (lf 878300893584719896))) (node (node (node (lf 9740205138888510980100) (lf 1008906383028650038) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362526773) (lf 1135039055815114796) (lf 4362526773) (lf 4362526773)) (node (lf 12987084341976450695256) (lf 1062972121162809418) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050849) (lf 134156257230956) (lf 17249050849) (lf 17249050849))) (node (node (lf 1243022086067363858) (lf 1117010366271782998) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 1728707) (lf 1116992771199598646) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 93467883945996) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 1826977) (lf 1134990677302935576) (lf 1826977) (lf 1826977)) (node (lf 51132458639373) (lf 9298140910026889052236) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662547) (lf 882798990016725028) (lf 16443662547) (lf 16443662547)) (lf 3375473)) (node (node (lf 11142112669538808283150) (lf 9298086838244058185752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116066455) (lf 120959097602068) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 11409227818) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1080953530968047640))) (node (node (node (lf 9887797105876965343236) (lf 109962102112320) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 67624059232299) (lf 7527109350565335220276) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876131) (lf 129757338239064) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 48929945346057) (lf 6715299469142098378768) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217821732469624815622) (lf 9298059835337991585850) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 8117450174931155845132) (lf 68727060930605) (lf 68727060930605)) (lf 3342663)) (node (node (lf 6510092321) (lf 7896017195049270280216) (lf 6510092321) (lf 6510092321)) (node (lf 1062970472097464460) (lf 9150666042126304673878) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980549875) (lf 1098981670956531748) (lf 16980549875) (lf 16980549875)) (lf 3391869)) (node (node (lf 92487031301390908245950482) (lf 95661806960684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12691792317210438467608) (lf 129757338239012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224719085) (lf 134152364916786) (lf 141304224719085) (lf 141304224719085)) (lf 113260637044780)))) (node (node (node (node (lf 1204363) (lf 1080959579020197934) (lf 1204363) (lf 1204363)) (node (lf 4094074917) (lf 918836583665713196) (lf 4094074917) (lf 4094074917)) (node (lf 123709890977997) (lf 1004418177570586674) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105595) (lf 8117477227315245695044) (lf 2105595) (lf 2105595))) (node (node (lf 13892722831) (lf 981894680869027912) (lf 13892722831) (lf 13892722831)) (node (lf 33539064504365) (lf 7600977391653600460852) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876165) (lf 11408850952) (lf 1876165) (lf 1876165)) (lf 3309861)) (node (node (lf 14698111123) (lf 9297969740255699828752) (lf 14698111123) (lf 14698111123)) (node (lf 13490503876) (lf 1117015860944044096) (lf 13490503876) (lf 13490503876)) (node (lf 7584210991) (lf 5905874964) (lf 7584210991) (lf 7584210991)) (lf 3342675)) (node (node (lf 10847144912192639614982) (lf 9297996766251510611992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16309215443) (lf 122604942032908) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 1062970465587003428) (lf 16712130743) (lf 16712130743)) (lf 918823943845543952))) (node (node (node (lf 4630814725) (lf 1116991674574110772) (lf 4630814725) (lf 4630814725)) (node (lf 16376103093) (lf 1008918473160097836) (lf 16376103093) (lf 16376103093)) (node (lf 1810637) (lf 14966882372) (lf 1810637) (lf 1810637)) (node (lf 8658067577) (lf 120959835799626) (lf 8658067577) (lf 8658067577))) (node (node (lf 1543675923) (lf 963883580894396494) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 8855446060660679245876) (lf 516143) (lf 516143)) (node (lf 1974501) (lf 9395404812) (lf 1974501) (lf 1974501)) (lf 3522863)) (node (node (lf 120958896832652) (lf 783709901133545496) (lf 120958896832652) (lf 120958896832652)) (node (lf 8043708269824413548682) (lf 9150593976835685220424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194349) (lf 990902974870536212) (lf 16175194349) (lf 16175194349)) (lf 3375457)) (node (node (lf 59926403964965) (lf 9298059816646293913624) (lf 59926403964965) (lf 59926403964965)) (node (lf 16376365252) (lf 105015977410580) (lf 16376365252) (lf 16376365252)) (node (lf 8389615707) (lf 97867943788586) (lf 8389615707) (lf 8389615707)) (lf 107212584779800))) (node (node (node (lf 5033517067) (lf 1135007172595253302) (lf 5033517067) (lf 5033517067)) (node (lf 8120705079) (lf 9297969756748374245422) (lf 8120705079) (lf 8120705079)) (node (lf 140752589668572) (lf 778328) (lf 140752589668572) (lf 140752589668572)) (lf 3162371)) (node (node (lf 1237015) (lf 1117012567442522202) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 9002776796880513089548) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 1826971) (lf 783709902341521432) (lf 1826971) (lf 1826971)) (node (lf 121509793849541) (lf 9150666036628746534988) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315731) (lf 1098971775351734308) (lf 16846315731) (lf 16846315731)) (lf 3506545)) (node (node (lf 16040452267) (lf 9150548914451132366872) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553853078) (lf 14965588004) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366109) (lf 8707809052178392956970) (lf 68727329366109) (lf 68727329366109)) (lf 1135014318682636312))) (node (node (node (lf 112709673787531) (lf 113260637044800) (lf 112709673787531) (lf 112709673787531)) (node (lf 94905178124558541550665754) (lf 9150422829054728552500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 882782497342062600) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 2214797321) (lf 7600743184681767469072) (lf 2214797321) (lf 2214797321)) (node (lf 118210990497927) (lf 927851479636181056) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623630630956) (lf 111060070252556) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162443)) (node (node (lf 15100813465) (lf 9150395792063801491480) (lf 15100813465) (lf 15100813465)) (node (lf 12322920488879339946054) (lf 9298276037806919712880) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980582645) (lf 945863679390810148) (lf 16980582645) (lf 16980582645)) (lf 3383707)) (node (node (lf 102816619585683) (lf 837768490630152236) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398212635) (lf 1826854) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664527069) (lf 882808886963765308) (lf 139104664527069) (lf 139104664527069)) (lf 123158389325868))))) (node (node (node (node (node (lf 155659) (lf 810743601377476654) (lf 155659) (lf 155659)) (node (lf 8929061900174174208146) (lf 981883680853491756) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675162) (lf 11409285162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 7748542341442337062972) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13758472325) (lf 119859854393408) (lf 13758472325) (lf 13758472325)) (node (lf 138001394393259) (lf 963869282075672628) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 163848) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 1253526) (lf 9150269686876188377104) (lf 1253526) (lf 1253526)) (node (lf 8486466154191170060422) (lf 1117002666804314176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 120955675049996) (lf 139104396091621) (lf 139104396091621)) (lf 3391821)) (node (node (lf 352291) (lf 7600878297068635340824) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 122607492284424) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549861) (lf 108857557303332) (lf 16980549861) (lf 16980549861)) (lf 95668450910254))) (node (node (node (lf 7158066364012550996100) (lf 98966985769012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852171285) (lf 123151745286188) (lf 7852171285) (lf 7852171285)) (node (lf 1810651) (lf 1098983324385181746) (lf 1810651) (lf 1810651)) (node (lf 2056439) (lf 129755526299716) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 1117002671837872200) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311917) (lf 9298077846437966217268) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449927719) (lf 107758045659144) (lf 7449927719) (lf 7449927719)) (lf 3326247)) (node (node (lf 14832328845) (lf 1116971880478670864) (lf 14832328845) (lf 14832328845)) (node (lf 99740291179273090748661770) (lf 8265060189303468556360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 882803388063301652) (lf 16040911055) (lf 16040911055)) (lf 3211609)) (node (node (lf 90068884532266470469812234) (lf 981868287690801176) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 9396019212) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 1062942977795899430) (lf 16577650871) (lf 16577650871)) (lf 1080953530431176720))) (node (node (node (lf 4764803079) (lf 1135014320561684532) (lf 4764803079) (lf 4764803079)) (node (lf 30239992635415) (lf 1008923970718318636) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 1098986074036666436) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 120960372670546) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161207443) (lf 1117005968225271886) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 9298276004821570879540) (lf 565315) (lf 565315)) (node (lf 2040049) (lf 882782497342259212) (lf 2040049) (lf 2040049)) (lf 3309881)) (node (node (lf 188431) (lf 900803493190008856) (lf 188431) (lf 188431)) (node (lf 51132458688581) (lf 8043744298613848326220) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105585) (lf 129749620555796) (lf 2105585) (lf 2105585)) (lf 3514795)) (node (node (lf 59927477723173) (lf 8855355973274968883224) (lf 59927477723173) (lf 59927477723173)) (node (lf 103366625961301253300994070) (lf 111063492804628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599003) (lf 7305793452179133595690) (lf 16980599003) (lf 16980599003)) (lf 927831143637172248))) (node (node (node (lf 11476787339) (lf 918841538850160698) (lf 11476787339) (lf 11476787339)) (node (lf 8120705049) (lf 9150485876150976970798) (lf 8120705049) (lf 8120705049)) (node (lf 942183) (lf 15838576735) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 14429659287) (lf 1135030262339436640) (lf 14429659287) (lf 14429659287)) (node (lf 13490495621) (lf 9150666024534118629430) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 7748479264659274694668) (lf 15772246187) (lf 15772246187)) (lf 3293509)) (node (node (lf 1826959) (lf 9150368770466037219352) (lf 1826959) (lf 1826959)) (node (lf 130306960629957) (lf 9150666037728258162766) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724936103172250681396) (lf 11945787428) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3342709)) (node (node (lf 1974447) (lf 9298140881439586730008) (lf 1974447) (lf 1974447)) (node (lf 66526426882121) (lf 122608834625572) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792889672658419772) (lf 107764085456946) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 102265520603180)))) (node (node (node (node (lf 1204357) (lf 107214061174830) (lf 1204357) (lf 1204357)) (node (lf 3557187621) (lf 1135006070465789996) (lf 3557187621) (lf 3557187621)) (node (lf 53332555817037) (lf 860290894866645042) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872510601273245884) (lf 134153036005436) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1140973575) (lf 131954482479168) (lf 1140973575) (lf 1140973575)) (node (lf 9224227824150620029082) (lf 1116991671687970868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 107756703219720) (lf 7315693637) (lf 7315693637)) (lf 3473695)) (node (node (lf 6107127827) (lf 918813493921415184) (lf 6107127827) (lf 6107127827)) (node (lf 40136939708425) (lf 1080976068271767616) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416036) (lf 1062926485121859596) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457359)) (node (node (lf 10773132750418740527108) (lf 8855256894083166552088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728595) (lf 778248) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1062960569982205988) (lf 2023543) (lf 2023543)) (lf 783715955024183312))) (node (node (node (lf 2483101701) (lf 963877534721294388) (lf 2483101701) (lf 2483101701)) (node (lf 64324987297813) (lf 918844280247222316) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305037) (lf 12617244732) (lf 15101305037) (lf 15101305037)) (node (lf 2023663) (lf 8707773038774536716358) (lf 2023663) (lf 2023663))) (node (node (lf 1224996691971784716) (lf 1008918477656555596) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16980091067) (lf 8855401024664405458996) (lf 16980091067) (lf 16980091067)) (node (lf 2023655) (lf 13556596744) (lf 2023655) (lf 2023655)) (lf 3375405)) (node (node (lf 14832607393) (lf 9150512881256066826256) (lf 14832607393) (lf 14832607393)) (node (lf 129206509478091) (lf 8855365006862502707272) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 12616957972) (lf 1974385) (lf 1974385)) (lf 3490139)) (node (node (lf 837765199679471754) (lf 1134990677303099416) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443400389) (lf 1062972117002059788) (lf 16443400389) (lf 16443400389)) (node (lf 8658034805) (lf 1062952873400696870) (lf 8658034805) (lf 8658034805)) (lf 107212584615960))) (node (node (node (lf 108861718642823) (lf 918841538581725238) (lf 108861718642823) (lf 108861718642823)) (node (lf 135252682399922) (lf 1117015860944044076) (lf 135252682399922) (lf 135252682399922)) (node (lf 1827031) (lf 13557555274) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 15838576728) (lf 8657838145) (lf 8657838145))) (node (node (lf 945853788618670227) (lf 1008923975214694486) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1614019) (lf 981884780365217846) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1062926485121433612) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 1319063) (lf 1008889885857513496) (lf 1319063) (lf 1319063)) (node (lf 51132458688525) (lf 8265123241897275113548) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896947) (lf 311332) (lf 7986896947) (lf 7986896947)) (lf 3260781)) (node (node (lf 11068532865973856059404) (lf 8265069170114444247064) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116164807) (lf 1826836) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 8707746001783609655338) (lf 16846250203) (lf 16846250203)) (lf 981891931351760920))) (node (node (node (lf 1155085) (lf 1080966176089964602) (lf 1155085) (lf 1155085)) (node (lf 33539064487979) (lf 8855256909476329340980) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 122609640079442) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 14429642887) (lf 1135043458626453624) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 1116994970222854202) (lf 1630279) (lf 1630279)) (node (lf 62129722662989) (lf 7453367388276404027404) (lf 62129722662989) (lf 62129722662989)) (lf 3227975)) (node (node (lf 6509830169) (lf 7379508360984463310872) (lf 6509830169) (lf 6509830169)) (node (lf 1062970472097464516) (lf 9298140915524447191126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104933028083) (lf 12616957988) (lf 139104933028083) (lf 139104933028083)) (lf 3187075)) (node (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 1826852) (lf 53332287234073) (lf 53332287234073)) (node (lf 139105067245757) (lf 111062620389426) (lf 139105067245757) (lf 139105067245757)) (lf 109964249595948)))) (node (node (node (node (lf 1204359) (lf 927837191689322542) (lf 1204359) (lf 1204359)) (node (lf 29140480991253) (lf 1116992771199516716) (lf 29140480991253) (lf 29140480991253)) (node (lf 12839492374438441861196) (lf 1004413779524010034) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 974959) (lf 8707755023276515573828) (lf 974959) (lf 974959))) (node (node (lf 9731956875) (lf 138551552344128) (lf 9731956875) (lf 9731956875)) (node (lf 35738222026805) (lf 8855337974269622157364) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 129749620129800) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 1269899) (lf 7379508356586416799760) (lf 1269899) (lf 1269899)) (node (lf 1477229061188665352) (lf 1008923970718318656) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1135039063399366860) (lf 108856349065236) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3227987)) (node (node (lf 88255274414894044026257412) (lf 7379535382582227583000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12470512451469747699730) (lf 14965997576) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 15838576676) (lf 16712130803) (lf 16712130803)) (lf 89619861864464))) (node (node (node (lf 4630618117) (lf 1008913530995081268) (lf 4630618117) (lf 4630618117)) (node (lf 134153036538034) (lf 1117002666804314156) (lf 134153036538034) (lf 134153036538034)) (node (lf 15101305037) (lf 13153894463) (lf 15101305037) (lf 15101305037)) (node (lf 1958079) (lf 129755660517446) (lf 1958079) (lf 1958079))) (node (node (lf 10805715085) (lf 1117004870861127756) (lf 10805715085) (lf 10805715085)) (node (lf 532543) (lf 8855419039062914973748) (lf 532543) (lf 532543)) (node (lf 1974503) (lf 16375513096) (lf 1974503) (lf 1974503)) (lf 3359023)) (node (node (lf 120958896832666) (lf 9150593946049359642640) (lf 120958896832666) (lf 120958896832666)) (node (lf 129206509461643) (lf 9298122893429356281928) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723052) (lf 107758045659156) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293533)) (node (node (lf 8633913991695749628042) (lf 8265042148516679974936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16376365266) (lf 105014769303572) (lf 16376365266) (lf 16376365266)) (node (lf 17249018101) (lf 14764703782) (lf 17249018101) (lf 17249018101)) (lf 819744752580083736))) (node (node (node (lf 9740205143286557491204) (lf 1008913531129298998) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691421721) (lf 1135043453861691436) (lf 3691421721) (lf 3691421721)) (node (lf 106390194929471084095537184) (lf 14093639762) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018081) (lf 1099008059235991640) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182836929063844724740) (lf 1117010368419266646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1613893) (lf 1135007169977516086) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 7748398199865981878284) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 1269911) (lf 6641611576436974796824) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 8855446073854818779212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 11408850980) (lf 16443662515) (lf 16443662515)) (lf 3408241)) (node (node (lf 11142328850567594852366) (lf 8043744270026546003992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951430) (lf 129755190755348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 120957688315946) (lf 2072701) (lf 2072701)) (lf 1116982327987077144))) (node (node (node (lf 81000834017446539126980612) (lf 109964249595968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439015923739) (lf 7600896326860307644468) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 134155384815704) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 1677893641) (lf 6862873421732043227152) (lf 1677893641) (lf 1677893641)) (node (lf 118211393167559) (lf 8265060181606887161914) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722466349) (lf 8707745985290935238668) (lf 62129722466349) (lf 62129722466349)) (lf 3375433)) (node (node (lf 1319065) (lf 8043591147639215128600) (lf 1319065) (lf 1319065)) (node (lf 8707854107422429315212) (lf 8855446081551400173658) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576181) (lf 891820483057057828) (lf 139104664576181) (lf 139104664576181)) (lf 3416479)) (node (node (lf 102816619602099) (lf 918829986595848236) (lf 102816619602099) (lf 102816619602099)) (node (lf 12691900403601495359512) (lf 134155384815652) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224719037) (lf 7305793462074738245692) (lf 141304224719037) (lf 141304224719037)) (lf 117658683621420)))) (node (node (node (node (lf 1335435) (lf 1116988376039227438) (lf 1335435) (lf 1335435)) (node (lf 4094074901) (lf 1080966172666970156) (lf 4094074901) (lf 4094074901)) (node (lf 139103322218715) (lf 105015306551346) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 8707773037675025088580) (lf 2105591) (lf 2105591))) (node (node (lf 11745222795) (lf 1008916278633300040) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860085) (lf 8043699249423435006004) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 1062942977795899400) (lf 16443613413) (lf 16443613413)) (lf 3326245)) (node (node (lf 12550627467) (lf 819734301314039824) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 1135030259721961536) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 129749620129812) (lf 7449731119) (lf 7449731119)) (lf 3359063)) (node (node (lf 1400875) (lf 900803493190172696) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1004396184787566604) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 1099008059235991588) (lf 16577880279) (lf 16577880279)) (lf 927831143100301328))) (node (node (node (lf 13221601413) (lf 1116999922052169780) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1080976068271767596) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 1004418178778546244) (lf 2072797) (lf 2072797)) (node (lf 8658067569) (lf 129755928952906) (lf 8658067569) (lf 8658067569))) (node (node (lf 1812111379) (lf 963883583041880142) (lf 1812111379) (lf 1812111379)) (node (lf 1564859) (lf 9150593965840568942644) (lf 1564859) (lf 1564859)) (node (lf 16711983305) (lf 76971719688204) (lf 16711983305) (lf 16711983305)) (lf 3162419)) (node (node (lf 270363) (lf 810731499300421656) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 9298167929425630068808) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194349) (lf 1062960569982205972) (lf 16175194349) (lf 16175194349)) (lf 3408225)) (node (node (lf 33538124898317) (lf 7600977376260437671960) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 122608163454996) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7231970447087142141994) (lf 8389615675) (lf 8389615675)) (lf 900809545872900120))) (node (node (node (lf 9597722763) (lf 102265520652346) (lf 9597722763) (lf 9597722763)) (node (lf 8120623129) (lf 819750793988456494) (lf 8120623129) (lf 8120623129)) (node (lf 123709958095008) (lf 1826904) (lf 123709958095008) (lf 123709958095008)) (lf 3187075)) (node (node (lf 5838675991) (lf 1135026963804553306) (lf 5838675991) (lf 5838675991)) (node (lf 11953940559313576148996) (lf 9150503894947532996662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 7231925394598193938444) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 1237135) (lf 7379481339386699038744) (lf 1237135) (lf 1237135)) (node (lf 130305886871749) (lf 9298239989218691383372) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315699) (lf 846774590507466788) (lf 16846315699) (lf 16846315699)) (lf 3539313)) (node (node (lf 16040452239) (lf 9298122867041077215256) (lf 16040452239) (lf 16040452239)) (node (lf 9076798001593970114710) (lf 122606955348004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 1062942977796276266) (lf 68727329366077) (lf 68727329366077)) (lf 95668450738220))) (node (node (node (lf 13758472331) (lf 113262784528448) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550600218) (lf 9297996781644673400884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 9395339272) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 5972893705) (lf 7895891089861657165840) (lf 5972893705) (lf 5972893705)) (node (lf 127008023109831) (lf 963880277192015936) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016382146554406048989228) (lf 7748542315054057996300) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195211)) (node (node (lf 15100813457) (lf 9297969744653746339864) (lf 15100813457) (lf 15100813457)) (node (lf 12322848423038629232654) (lf 1564767) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028021) (lf 107758045659172) (lf 139104933028021) (lf 139104933028021)) (lf 3408255)) (node (node (lf 133603213631667) (lf 98960341893164) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 14965997606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 8707746011679214305340) (lf 139104664527037) (lf 139104664527037)) (lf 131952334995500))))))
set_option maxRecDepth 524288 in
private def p22669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3e347814a8d1b1a4c0a546698d1a052a004c6690011199633280088cbb19740044f1386f20d0213dc2b904f509fe15c827e87ff11141ff43c9888e0f221e6c44707990f1e22383c68797111c1e5437f88920dfa1bec44906f90e0e2248382864b0b2c192432985960ca2191c2cb06450e66166839888af110c22b445588861152781c18b1e053bee15f8efa9cef113473b44638896118a775c18b1dd53b9e15f8ee69a0702146814f1182e63b22770c4d51dc13ace1698eb29d6b0b4c75a4ebf8ac23afa751c2d31d453a3e2488e8e9e1f05ec73a427d857209f2754c2d31d510bd616482f49cf30b3c73c4e63885a398a0f1c2c303c50e36228838c835f062c0d741b3831606ca0d8c18b03610bb616782ec88071134201434385a60d0a19ec2d306790cee169833a870f11441c3438588a20e121c5c4510715093e160824e84a70b041294293857e0a4a146c2bf05190a2e15f828a836b062c0da4201831a0802102c18d04090ea616a83a8860f0b4418343df889e0f7a1eec44f07b90f6e22783da849b0b04126425185820942104c18d0411080e0c68202840f063410341b7831606da184c2d106110c16168830486030b44180430385a20c0a19fc2d3067d0d06169834087af113c1eb43d9889e0f6272ec5211cb9102e226840a880f11342034405889a1012204c44d081135ae1698d6a88bf112c22f445d88961172230c44b08c133d60c58cf49d03113c740413d831a04f2743c2c11d0d3c3624d858c9e1700ec16f4f099da60b7a783c4790b193c1608c81329e07076c03381b29e031a243b245078a06141c2444eff8146027c01342df858e0b7a77ec2c10b3a03941284eed82ea3bb277dc5c90519116e221845a9df30b04072824c9def16cc77ac7410ed71db43b54ef38c3e189c3024ef1858e00ec06b8ed305bd3bbe16a82cf0771266e4d6899b0532254a776c4430c9e115c74d8ad49dd70b4c2738488851f0afc1474ee99d1605dc0ab813683eb06240fa4ee78b920a3a338c73b0ce1344604881d89a0705e4157844119ed0a4615f82909a030afc2e4829099ef046409c4cf589ce01b40da45658c7a15942f44cef8a52149424443f787820fda231c65908c52cc61f98b3094e30fac1f283e9167929a65618ab91d9a2b1a4c8c99114d233d41a48d1094d32644534834719ed29a61a689919a0634041a98cee92d726444b58ee714d2099c5384ee784b6097c547496b932225f44b5825d12d92d7e5a88b5f08222d5a772c63f0bd138b61a7834b1c593b8e01b82e09dc3061c02e81a69dbf15541da42e1891e0b82373c73b0dcd3b760a68edb82ae042276cc0c3007208bc7418ed79cfa035a344c73b0d113b5624f85ff0b193b4e374868b8d9e1a2a768c47708f21752767c51d057a02440eb4ecd8c7e16f427984130bd614dc3ba87770ead0b1632082b702ea0a9c1624ecb8a3a13d429b4ec98886192c22c4ec7891a177c28041a58922134c0c380591d1e069435486949d8b3aac32886389d870b44228844f061101a60f18069014e0cfa5adc05d03491afe3b786be94a3294427a84f716b5294651e84f314a13b0604e80b88217042c71384931ca9042e246848f1c51041e083814f02153afe06683a89d7b00c416e4ebb85a2012c05383089d73388c1a98e4c9d6f388c1ab8d049d6b019419e4eb38236045c19e4eb18da21ade3be86b682cb054c0b280b89d5f192c221851b07063ab629c86fd8dfa1c2a755c5c50b861222754c065067d3a967548e271d4a3862754cea906960d246844ea99c7e0d5c67e4caf994a32d41a48cae9d4f171c216860a9d4b0d441a48cf08713114405383889d4701941a04ea19d42389c1aa8d089d430d4c1ac8cf09d3f341c72983571c493a7624c84db0a213a6e36c87458e8e1d1213ec5c1022609f274cc57d0c1104f62b080cd040904ee09d814d02793a5e10d8e958182036217ac4ab00920bd202ac0550cdb1a5c3b8866c9d271d3434c4e918bba0d6428042d9858e0b62747c183006a07240cb4e8d858e0b82745c17702091d363b4874c9d13177c2b546678dce199c34e81929d0f169c07882509d0b030c06c4e83892a08bc0cb4e818b4e03c41ed4e7f81b239f634d86878ea61a1a73dc5b50b6e18e273cc03f05d939de2e384069ceb112c2314e7185a6139c036833e8007000c0008e70871314ac1c4460f88a214ac1c6460d8c1a18743074e73809a009a738c54d03e91a9e22883888cd719ac35346f38e761bca38cc61b0a721dec37ec77d0ea91bae3b786fc8cbf197c37546ed86d6365a354c76f0d51198e33187188cc319843764e6f8e021da438b4e6d8c7e14e2351c7710d4539ae017802b19911a863b786a09cd302cc733c7430cfb1d6c33e4e6582f2020409a451781d603bc01345138a2e11bc28940e381da03a401340e181c603840134e638b8e046c2034e61812202c272fc4f900e20d6a72ec44d065a0e2256ac2b7058926464c88ad504ca09644c04ad593222b5412b89ac9323098c12a82611321378e0a7815702712d2e4e48b5907ca2d2a6bac0e5021135ae08b811b0681357e0a881590271064e0c18192844308846af420d9ad6083410e8d669ad737841078d6e9abf357c6ba820f1bc50886110820d043a35aa6afc213044a357a72dc6230c3a048c2034e5981ca041a16dc2c705b5) (q (ReplayFast.packedGroup 6 0x194c506809b14b63dac14c8a7d02321724680860b00c6140c0d94faf8ca6026c7d785090c1538b63278e2c9f5f10342208f25054e2b1a2cfc59f0c713eb61908fab8a3e0e022adc55b0c713ea628f81d69f4f13dc7d2cf111f1b3e343a14fa3838614da716c2a7058a3c947168fa18db21d1422d4f9f8ba20a42716c09b081a378c7168411029a05dc55c897d07ca2ac47cec39b080e189c1ed4e2d813610342088e2d02713e6e048851d0f053e6604880ae9f2f04f41474f958cb2118276ec4dd0361026e04d81eb1db93ca63218f909dbb246c04d82951dba19640bd8a8f02e21184794840d086e10845638aa51572190c2de8a0d09f23e4656a85eb0ec61b4a7c4c17100e23da276ec91b157e05cc14a8a8f0c9e3c94793840d0db21d1422d8f89158e10542088f91154a2ae409581771dba25f454c83e505c62ac41cd83b49f132a3c3278173052a3c9c36c874508b63c94206809b1f12283404d829502e62a3c79386d10d923c94206864f1f2a2a940388f6b03ce296a7caca0d055e29f404d82951f062ae40f385c10226296c7c9c1a104fd3e46547864f02e60a5479386d90e8a116c792840d013620fc41e841508222a9455c811b1efe29a47c4caa901263da40378edd09922a62534ce5d065a029405084050746009a04dc09b1f16026c0bd845f1f22246c7c48aa501362b0c14a842114d214740f28a5a9f233e245528ac3052a2a3c506817109ee3e3e79986d71f1b1d6429a4f8b8caa3ca27c4c09b1f0f10dc78dc17b08bd026e5618295157e192c78d82af151e28340ba8f331e4a1b5c206875901362a9427b840f0a6e2ae428c851b0a3a171c08d84091552296c7c2ccf51e87029c0f1409b95862afc78d8a8f02ea0a545068f330da21adc1578a7d1e8605e4042809b01713d0e5618abf0c962a3c0ba82951e661b643a2845b0cfe20fc41e891b03da0b0c7a1806f010e049403f812b015e022c0498aa908a205a428b80e115620f944be4f4395862afc78d8295151e05d4792840d0c963ccc36c874508b63b747a18a989f07171c7a2c11b1e893b761f7897d1dba3cf278dcac7157e0a5478d8aa5082a2a3c7c0c1751e493c6e5638abf15860a5454781751e353b8e77185369e373c9420684111e662ae436b811b0eb23c6a7bfc087026910d632a843508b93df632a84351e293dee34f86e89ef301441f780b31eef399c22d4f758d6e19ea7b9c5c1064210027b8c0e304a53dbe04a83829edb174c2054f218a363c827b5c0911ed32b5479580ae9ecf072466a4f658226170413f4f6399b207246ef4f5982ee39947ac4f618aea18127afc2e306393d7617183b29eb7044c2004f5981c2040a7abc32d15713a5e0a88e969eab03941294f5385f212227a8c641082a13e4748ce9103393d3e08d84089e9b146c1c04f4b89d60de27a4c15901713d1e0bd843308bd3d1619684089e870b8c1bc8f418bfe0ef2280ce930a013cfe28d8aa89e7b05dc09a4f1b958e18fc50682b309ea174c29b84090a363c6a79dc32d07113b2e049851b0a6e1d74388838305de0c723bac5bf0eea14740d087550d6e1b2476581d69e731adc0eb4f3782f610bc23043cd879a2ac229dc1230ba6102229ac53b0c2214d279ac4211ca53cce3268ad49e6305fc73a4f2f85c60de204dc08b0136296c28e8f2d8342075a795c67f0db13ca621c845c9e4f193c56a4f258c9e2b5474d819c9e4700540da4f2181260e0278fc64b0a363c7677185389e370cb45544f198a360bc41c14f178db61d7a78ac17f08c13b8e750845a9db304c42304ecb828a09fa75ec43302693a863a2875c8f031e0405841d98a3e076274fc7810a713a661a58d7a9d2f057c0844e918bd61d8c39f4e839cce02c2734c08502693986348873c9c5b046c55c4d119cd23c425adc14b0d251e0e05785370f031a043af477f85ee0f723bec09301611dee0cf827e8eef03342b0820680d30b4c03447758c7e3b2a3b8c48d1d211dbe7508e9e8edb0d44716476986ae3b8a3adc2bd1a211d1e0c18ed885c30b1c17041a58392069239dc2c71d791cbe26a8b5a8dbb00e4741445980763a5a1cbc6511d31063e0c1818e83af0af40eb41a7830e069a195c2cb06550c9e0b88e60833b110c22c4185830a06720cdc185033506660c2819883b30af40ec41d5857a07520f9c2cb064d06560c181948323060c0c841978306065a0c4c18903e50b7616382dc85e700ec16d42cd859a0e5a164c2c905e50e4e1668392872b0b341ca4401888a10021c0c44907011a3636e868c8db71b7436d46bd8dba1af235ac6dd0d691a0636e868082971d1c0a547098e8e1c22388c7470e211bee3a3872e8cff1d1c33f46cf8e8e1bea004c6cf00111a7e367869e8cf31b3c33c46738d9e19ca332c73b0cc91cde39d87368cef1cec33b471b8e761c6a3acc75b0eb11c3e3ad870e8df31d6c37c46b38eb61aca390c76d0e411d8e3bb87748e5b1ddc39647078eee1c1a365c7770d951ac63bb86b08d231df434846698efa19a2395c77d0e551c7e3be871e8e171df438546c98efa1b223a9c7530ec51cd63a987348e531d4c39446c58ea61b12399c7690e651c063b487008ceb1da433a47278ee21c9a361c7710d8519763b7865c8e2b1dbc38a461b8f06186a3a5c77f0c351a4e3c0861a8d231dec30d446b8e9611aa0a5c6910295) (ReplayFast.packedGroup 6 0x3fb60cb8feb8ad23fa63a9869a9fcf15342b44fe58bfe0aca1e4c3eb07910ae615c85bf0d213f8e3268f6982e23da22afc03d0cce0b622adc55f0ab517ae2df85ea9fc300e40c74fdf894639e22bac5750b0e33ba7d5c0951f553f763a286fb033a04fc2004139810a05e409c4fdb805e12541128fd980ae3f5e33681949ce705a40638e729fab048c2e984069fa719442be85b89fa3195c2dc4fc5812e02640134fc38866195c22e4fbf8c8210440ce4fb9881e0c8471e4fb78cae39d27dac1731f913ec60b9845a8793037c2c883c896e71b2c3a5446b8d3e11aa5abc49705bd2cc62088b5294e3038c01381f904a129465388a51149929c65288b7b09f22d5a4ecca7113d626dc1f389d894e329c45988b7293bb293c51983f3129d26d64da83ef13b90f7e07883de966b16f44be49b59f622cd41f889b49f630f8c1f289ba93bb0fb41f089dc9c3b26443b68e1d06ae390a065c3f11695031e06580c702d13ebe27b84f314ad3e9e4aa84f312a13e5e27b89f09f2b0e6c1eb4f83857e04640b44f5782320a42199c11b066610227a9c43d010e0bac1bc4115887a3dfc08a8026835706cc29181aa9e7f14ac053838a9e4f0a64748c1a11ec9396e13f8e5b15a9397e0ba81a1053217040898f2704fe396e36586d29c5b018c26e81b29a033ac40eb4c31855e3ed25b6c1751e4d2b1e2e081130d9209fa359c4291f051abe0d08299039e1abc35986b70dae075c3088ad4958704647734abf9cce02ba55cc64b02e63f0a356c61d0d591a3e34780ae95630e6c1ed4aa9808a0612552c4e503692a662de85ea951f03a41264a7d8e1e1d0a08ac115026909f60f8827c94b71b2413e4a0d81e20f724bec6411d211c86390839b0c4e101a48dc2d505a6101241fc3e516d920f608c81368e430e6c20283db066a145a384c51b1d3d1b5619686d48d1b1a3438946d58c3a188420481590d4d1ab60918f971cb5196634486ac88c705ec7ca41ab89ce1a9a0a3c4b5060d026e0a3809b03d62b0a04dc1ab1f162afc0a38463010a2a9405a808100f62a3c5068179013620fc41e84f70cb21b5414c8a7d057e04647738d010e12103c55c844d1cc63efc0b447099ca613740f281b28dab19640a38463010a2a9454781ab1f162afc0bc809b1f02103c7e84659828e118c0428aa5141a13dc54781ab1f162afc3278175016a01bc206842d033a2ae439f87430e0e1d641ad8537063e0c8428c86a7155106ae0a38463010a2a945478a0d01362b1c15381aa88c72a3c506814702f2026c2318ac303d2296c36a8cf7027229f408b8299034206bc6e044638cb2118a36ac43f08c7051c0bc8ac70daa2afc384846315851c2656386d5157e2a3c50682a7013614bc27a8e0d1f0e144a36aca8f141a05d471646599f162afc3258a0d028e05e404d80b91d82022c6af8aa9088210b45528ab909ee3ee20d5c4f91c1a06a60f58512828f246c50686591f162afc0b98a8f03562a940a3811b02322ae453e840f05323c920a3ce5f028e079c561414783562a9472f86591f162afc547864f03521c24037891b02e6283404d84f71e7e051c14c8a7d0b920a4403181dd011200fc09b815502ee25f47bc8a991f4e3b2c2078aa915720e2c73182ef05ee0e3c55883c787ca037c22d83c7079b1c843a04147923619647c58abf02e6397c384806f151e193c0d58aa5141a13dc79f809b18623c9c7928f890daa1b5c207814701261c843ac8ab9155214dc731852b0716185c1c7839b05de0f320d5ca8f123619647c58abf02e628347a9829914fa17247d78ac30232397c32c8f8b157e2a3c327870900de246c0b98fb11f8a397c04d8659141a2a3c7a9829914fa172414881ab051e1c247c58abf0c9e06a4037891b02e620fc41e8f569f63397c04d8659141a2a3c7a9829914fa172414881ab051e1c247c58abf0c9e06a4037891b02e620fc41e84eb1eaf18342ab813702ee25f47bc8a990b0e12ec2444f539cbe19647c58abf151e193c0d4870900de246c0b9809b107e20f47938f690db2022c04987450cfe2aa422d80b3071214ac1c5832f06ca0d843068df906262a642c385751ea5397e32c8f8b157e2a3c32781a90e1201bc48d81731f6207b20d4c1a9151d1c2604d8a8f027606a632c8f8b157e193c48d8173141a026c2068441085a3c940ce8aa505321d0c0388a7d0cfa3edc08c85c9052202bc52d81ab0352024c1a0838915511966506891b01362b1c54781710c860a9c7e9806f1ed63da452d809315520e247ab8abf02f61c242308659158613d470683650a251c265638a8f123605c450682a70c863f4c0378f6901262aa47b58a5b07123d5c55f831f15aa1b64384840d086e397c5524f579e4a10542088f5715493f4e5068ac7151e0a9c48d8171013638b46728abf00e23e1c5524fd19572046c09b4fcf9cce3e627e6c17b08c53f2e0bd84371f293f2604980ae9f8f3dec16f4fc586ca0e245548fc38a36024c3c14f9b89e63e6a7e0c74503393efe071813c9f7b045408b80269f77046c09c4fb98a360c847dc468f8cfa1a3a7dcc5370dfa0e02396c72d0e193ede0b9809b012202bc33d867d0d6e1d0c0ce86110c82075c563819f034229f47dac1191a013e8e08a81369d9f1474048873d0e861adc33e87591d9e3e8c0574fb38c3e189c3054f3f8116029c79f87829f63))) (q (ReplayFast.packedGroup 6 0x60c36e4e63889a398a16ec03d05b9425e0c6818b212b0acc849c119052542462498ff8941b169c506508f895a12bc31c508d893a39e2844c4272111422e2108462a1130e6c843c11b080d326611182271931421623d847309990e9e2e583a6a1070134181508182ae053c09a43a782360e9c2158406a0ff137c1a1507d89ae1264244507b8c6e18bc22780ef07ba41e6025816886ff024c1bf507782f202640b44df5818240da5a4cb49042e08bc6fa4b499a8a086469549c18cda014a3e6c55b040d1f2e3e587cd09110efe2d583bf16920fc44e048d591aa0f9447150758a361b5c3ac8538a0e7148c244441d883a0cb436a8461029a054420486290d4d41c627a863f0a6d0e0e049851b070541be03181b4a0db103c788506b82f2021476050698a363112833c1731f7d419612e825b13d5086e117821b17c1418e20889caa0c317fc09b505f889e113482ec5550751416e0618e7ca0b3155c2c65037807240da82bced301b1415624f84dd209d0e66111819486530fe41cc8328a0a70b8c0445051887a04d2333c0390ccd413e2ff850e984b00e46124ff181863fc2826c3a9077113ee3a684faa00b018c0d94fd9805e01147ec4c2b9a2230ac4bc4d1187c60fc44ba4ba5894200fc8024b9f973e40045d24c7182e6344262acc5507f231c2825c1bf00f141262a58568981b07240dd8c0c8cf33a34374867900f1411e26e81b48d1b1a341c0504589ba143a750cea10a6d085624b821488b31a2c22c504389a20d341fc8322a0830d2c746477183861dc281dc3df0dd1400622684511f5301b427383429f23155c1034f498b0a25fa75fc28105653a56225844d1fdd39fe227844d184d34061aa8e8c98fb162c304410982c605540844b4d812a3ea25a3c44f089a2d1c2088b4c8e4f31040ce40d39da6034a370c3f50e4e1b82623c0950a3e3402622c64b1e223106750853896e717045b9827c98570fac5564c2785aa3afa612c22f0329308e226845109b60cea60fc6430b7a3e42609c2ad1dcd24ce0a68f48926324c44994c0f82fe3eda38dc6890e36035c1f582cc981701240cd432980b60d3c1944c0383921b721ccc4690731300625883048ccf07143334bd988fe06d25ebc28119e92f5674283990e2a1a0a5e3c22b038a065a5e0c28103692ef62e384029773137428a4ba389ba1442333c2290ccd2e8614082069703016c268835103e50f7e34580d6857f169c1ef4215807a065a0fac035005e31f20dbcbeb036e07d415f82148ccf39fc0cb42158cce2e0410a821717792e0601e8497032a1a7434486671d2a2f2a333c497007a2ee46078229032a1a743448bd6857f07d45f581b70cce08e45d18bb70d361d4c34e8689092e00f415f82c117960acc2eb80d901b603040798c2712d616ac2b64667892e00f415f8b8120022e8410581311fca199a5d0c497007a2edc34e86e71d1a2e840988bd517820d1c81d8bc6974300f45db869d0d122e845ebc0db01f6307a5dbc497007a06525d0c0c1007a39fa5c0cba11736030410b8b8097472f645dc822f184d199e3338bd7042e3092333c497007a199c74686e90d3e2e8c5db81bd18452e8e10b8c031801199e5e08ba3042e199a601c1bd0ccd2f065ea835317ad2e8e0de8353181507d65f581b717f6304c5d18bc10482085c01c8c4103ea30ac6228c03031d31160608e7e83eb00e410b80c103ea311c62281950d3a1a247f84c45892231142ff8543203a40fe042851283eb12542a6819503ea1afc34a4bd98432085c5ec503b8bfe40ea611c497007a064a333c497007a308c1a986671d19300e0dc9001180540f607c8056a077127c1b284db0a2940e614d89fea03f19ac3744c7388ce07d20dbc1b717d530e632e868297271a840cd41b783de2e4c24b849509222e8c80f8c47188a082c11881b718562f04601803918e606e47f0869d0d12035c07d8c409703065434e868901ae03dc5c04b9398722e4c5e5500b801e00740444b93807a402c81c822f032a1a743448e8501b603dc5c95039807a31cc11190379cfe0652639c0bb18e540d602280f700a54076161854303d93a262a58e8892b309741338958a0230d9480841b7857e0b0c26e81b69d2707240c9477189a61dc2194c3f9065113fe74984fe8ea313fc80e8750a0670b0c0f6503181fe3f6a817c1951ef60b72816cac904be2c1a639c0c3057e0b0480582090aae31ca815c2250329284612f826714211c8e23b850c8e1f1c3c391502988da11dc2885027808e015a812c03901ee3f62811c47f0b19408601e8fc70329407e15f82c1188e3ff460941b780c606da80ec69f0325406e7e38192a0331b9c16f40cb877e2d2406589c0a02f27245a5d01715bd0efe1df8b4b07c60fac4e2501784b6097c588501593ca103c4f5493187d60fc449849339266241c1f289368cdb19b40c9501391ea097447c501189b63a8a807c0ff00ad403602e84d50651297e52f825f12b9402e15f82c1201303342b08208a00f136c28644fd8e9a13f203bcffb00ed40161b582eca0072c8412f8ad2a0030afc1618ff6942f28ac12d8a169fff0afc1618edc9e03035c78085689ffb155c1014ffb8cea1a627fcc31305bd3fde03181ae9cfb00e406b8e7d03293fd601e8b569fe712c41834ff181f6035a7f7c97912ef25dc208897e94d729ac4b7825b1501) (q (ReplayFast.packedGroup 6 0x45160dd8dc0a05f125c01e902e9ec73d8c8a2514d9ece37628a5c17f1d8143ee87d8b1ca29307dc77d4ea18c963a840ce4f67a29206f47b351499992070c6ab4d538386072c6a94f639ec635640e18ccca28f070c0e48d56a28b377c68781bb1b353f1e6748d710376370a10ac215092e00f47e348d38faa234c1f288e085bb08547bd82dc9d4715342b549c1808a2702393c64b0e4d2cae2918ea3223926c64d88b2a930f09744c34055808a01527b1c1bd1ec537fe07b8d1c80ab00bc02a81949b9f360c6e781b91bfd450e0dc8e108a0307242804ffb9ff6063a8a0c039190944fe24881949b67011c0228db2a27b099c4e24a11942225126e2c64b18812b3612f8acc928328444a089529ae7192c89e4ceb99d637140dd8d72a27b13dc771512782f202e285ec1a1169941960ba816d0fa12b968328ae504ce263277acef5128d387e85e8e1ea1f72c5c1f589a88abf125c2af498584ba099c4c250bda24e099c87d4f8d9f1a42f2571cae304b627a289dc2b1047944e61f883f3160544de133825d0f6d43ce0ba8e9b8c9e116c74d8b6c946f254c1f78a368a6719342998f179e2e3cca041c07d0106038a773cefb21e63b9a89ac14f02be02e2899c64d0a6d26c61f889b09b1b27741f88d8ca2630b44167831ca24b03341dc4ae5a0ca2b9270fd1250fb12ba64f9825b15d1387620a819c9323046c79e476d932238743b6835906aa387a024c04903092c7e2108f4e8c93192458f512fa1b226d2896c2291a8944ae0ba845aa02744ac4cf4e399c72404c493826511f1404e1308263120d38e604d891504ce23ca490c71f044a38a471c830f196d247e72882251b391186230901304ce097c48f4461924e241c12d8920829b0534230466d8cda015a826c4232099435e31790d720e524c60798930a25709945405129829e094a889d11319653d8631486211ec1449e87d825d0f712c7e31e8b1ea24b224c12d885a91c70fc41f9889e914b229447183ef0fad34de01e80391a6d448e23e84830a5931f63148621084a31f25bacb75224a448c4f4512587e20fac5b8512387c6276a890c4b30611447e2ab8204a23b02741c340998132013a801c98f04ba26aa573cae72005446e1cf83daa2332c145a08267137129c63b48a70a22f309c1db51159966388c1878e32a22703dc6a050a7a14e2a32888c4b30601434e00c80150016038c0274b3d936e099c59e49d9a1a627124dac9b513b1436650b90d8a21f099c131896e91374444887911307c6226a888d11111c9444e1f6910ea223235c1f088a6a21f23441f388a0a21b1264873406180c2017c0b4430580960c12885c4e1036544260c682329faf162c7eb4d8f831606344428d8f10bd441e06e8250a20b10542088a9ea20713840d85101864238fa87fc4f509ee2a9a87ec74513e23efc4f143a1884e0e8287dc7bd04be212a87cc019060943de23c847f0a5943d6130809a8443163411050f3823e06ca878c2f707ad43be26b850ea1db046415581f7051d43ae21e813aa1d3063412750e7895a1332872c4d70a21435e17b90d6a0e7149c83943a18742421a871c1fb049d43861ce83db07ae03bc1824a139446096c5094a1785aa0b441eb4a119422285a86fc18d05aa158424447af8f5a1ebc24448039002200c24447fd8ff61ff424450dd83f6094286dc5610771436628b83dca1af0e741eb50d580ce06ca869cb2707e62d62396cf730e5a3dfa868c31f06dd433e867826704c624fa867c94504ca27fa866c0c3206d432e08d842b081143262168f4ea18f0a040d84b49888a2d22862c64708b52dce0fb8e8696930aec5b942139692084a573c26704b62b9a861c16f216943062c883caa17f192c22d50bd8c96115285dc41f08113f5e158860880a73f5c02950b9807a3a3285bc3ef07e22c1a85ac64b1dc527ee130825b13f527d64fa8267127942ce078825297272e4c34a46cf8d9e1d72858c3ef1f6142be157860a89fb13f434c4c0b8956302a856c14f1ce935fe6bf8c908507032414150ab887a3cf25bcc28104712dd65bc89ef07ca2dd257dc9b115f6099c59550a9887a0dda853c9ab04ca2c825d0c2311741429627a8b12965b13d427b8b2ca14710a43024d9d9b2635ec1898c929b1f048c1494a219442363c6c183471b390a0e1418206a143191c0b783f108b5084e6cc82131acd361e4a783e3129935fe1f883eb148d32464a98a4f07ca292a379c6a50de60bd238fc71f1afe323c1868c909aff0c441898d768e3f32546bf830f1b0d1bde38f86f69deb28dc1338a22928309744a04e43805a323a6c6c3ed128d360650784f3140535e609883bc818f031c1d44a2d88260c847214a21944236041a68d7894430d241a98d8c94333bd422d429f853e0a9414b8a20853f286414f8a2ca13f018c044509d9486287414d8a24987330e406c509b82f204ca4e0c02f13813de60b58f789e27137c789504b80b2412a820c03b20813a261168e88966b104459a5025844640923bac2a10ee942660bd8ed89ed705c47b54069858601a283ec4ad20f93a4e01a8e92873300e41cc504f893e413a7d6c0372081300e0c18c029a0300dc6804f7f812a3eb27b9c1131ee53d1621e8f7e9e4b05cc79242dd892e0b723b4c0ed04a507d601e81f4866710ac199472f88563d12163c2c70ed1061e0c3872e8dbb) (ReplayFast.packedGroup 6 0x11cc24082cf0fd6144427b8e26829b21ec8ea887f111e024c1698f1d22f61d743888f4d06420d1c443814d0a1a3cd253ecc4110f61e648ea887f111e0b3c445864b14fa3b2c78ec4f70fd529f63cc81730a3621dc53e889307da453253ec79910ee29f48ee88829883223c8ea887f0f320b548338f871116310443b805114fa1ef44418f1921093106265888b0c9605cc28d88931882477c44183e31e39477e16882d501cf039c1ec4c419126222c325851b0f7a31048505067911e419c325863f111610d444b50678f32223c8ea887f0a36024c8338897086a222c0b98e9f016147762cd8a16a0cf475443f90671f0e222a8eac52b23a9476e43085bd23b3107c4435067812605cc058867d0e863c44833840d23af246c44351d585a20b4c053838ca3a7055c0a78136a3a314841c2491b8236246a7bacfb51eea2d328b0cfcb22c1183e053860ea39f05dc09b4e779f221ddc0648e76a39b13cc75051cb96f208f27c1c1771f0517e607381048be317e42f8863892df25bc1f983ed12f125be54a83f112dd47260b781751355408e14d85ea8e43108c39044d789ae136431c501b892e406a569c46f204529be5378ad304b6095c54651c78446408288dc59b22350cde05083368af715bc2bd8488a03700f480d4ad392f609544d54a6f94de263c1308ad2866f0cdc35351c586c6401a810c49720413c66073859b07b529f604983e11e3229f48bc51c3a28a35ba862c17321893c267848000a01f03fc81341b3808a403a036c06d09ce06ca8e0c47908e213328dfc59d1ea93b7e76f858ca37b0ec409b51bb83d6402a2cfc44f0b3d46e620a897c9e03156c10443a38a96030c780411d823a0e8c20242db86960b6a5e3c495178d2f560bc81368ccf2b9c4f740b38186199c114846517a902b60568141016546de0ab828ea36b024c7f14f3982823ce43aa51b388823fb222dc3ef08b546c628e91738c9631048bc4ecf8c963b3c8bc47c590f621e401347c38f8a1f0c0134e999d3243d44e44e9984c6099c4b84d899d32362266dc4b909821222667c48308ea145257ccccf0372336a50ec37122e60de2508ca1114860a6c50e4a11854e0a6457c4941928228428d7ce4f1c760d446824faf9f5e294c27c8b7c8a1b1204239850ca35b11dc23784cca357062c0f141f983f2093227fc49109fe3a4a8d4c16d02e2240a8d3c44f08a20c6c8ce51a58932150c28751a3807a00ec6894b938942401a0c9cb930325468608d817b084204da2c0c5810ae212228cfc2c30a5218e28cec4b10601466e0738e8aa333174c8445197885e2b3e0bf845e93172b3c133825d13152b3e4d3825f159d3f8624f850c9daf3f8401c80c11dad4656196836e8a4f2b8c58d42ff8a4e0bfc1c544d585a6127c26a4ec182f23b0285dc2f90a4e0e2a7b6c08506e1107e0918f6c829b195420f814d2175464e2e585cf091134062498d00a32302741c544d589b61222195c53f0c710176224844500ba1354195432386460f341fa472585ee0c7232fc06501110c96224844506490e4e2a58445088e0e4a1fac4450886177420b42c987ea011c392865f05911ca6223844301f20fd41ca87150e491bc639486f0a31f017c03286a68647112422284d106450c9602d83249cdf39bc1cac445088e030c1ca43cd8dd61cc21e5d0bf079a0f2a8c6c2c10b3a18e27f6c2b10c193526008801f01112a9616a839f1dfd0a1e1438aa49a7f12547f64d3b9a9234ec1a38d3e8abb15742ac8638a317128417645538aa6154431c518982e2461e1538ad4a30b05c414c8ad483b302540ec5183893213322ccc5990b2e12228c0c2ef1e7d45fe2cd8fd2a2fb1374837517b8a3614da3bfc59b05ee1dfc0af838aa183037c1f590c0a2db07b4053852b22da0e228bcc64b1f6145de32886048ed70bdc79f47418c8a3ec43a087430ed61d642d986170a7106de03781b6a2eb021c09d517389b60d0a8b8c4b50c7145be84784cca2db33d40f1505d877a41741da516b80960c0a8b4c17115a9459e0b8864d20ea2b528b2c6450a71458e23e84750999458616982cf090211cc287836ea1f311f487c515fa2be2a041538a9aa2bf0a8c1548b08a2bb0b541da47ef8a3614ca3f6c7ed0fde009a8adc5bf04fd40e623684770a1d27f64fe9039141d456626c850ea2af10fc30651559d0e1ddc740514d8c8a3c72886c43f1cb7162c306427f85320684326851d04fe075c0a081451cb509fe35c86b70d961b4413f813f1e6514c65a68fab0e221aea06dc4b7097a3aaa06ac49720b5000606d800101a91006190851b0c7e13cc20985bd0a621d7437d8711080205141c050e3818603046f44ff9805a3fe281ac02d20693a262468e888c93191c32450bb8b8e42ea86ec53d221943262d090dca16716848714f6f8a3e3dba848c03121213a4e2488e928743172c1d04e738b8e43226e2c5a721650cce2e7833295870abc5614d8785a239ca346c4490d191c6e061871a8e43246c3904a69923629a26bfc58b047933ae6e290be992332446bf8d8691ab33ac46a87d699d733ac3e883eb119d33ae1f883e30f95334e6608cea998b3d9c8a68d090376365a660ccc5039607040e38cc0998b354c66281bd19a5354e0e48d52a2a7341471d834b1c4514b6256852ca2a333d41b8514f82ae101a371c4170e661b8a67ec34719f9)))) (q (q (ReplayFast.packedGroup 6 0x19663f1882f02ee19621efc25510a50e461ef839107d710f421f88ba8723085421983df0fd61ed42eb80f3087a0fac77788b70b0a0e4441647eb804a006c0108013087a22c41f287c28f6b10340bb843d084e22c44568eef026619042de8563023217a44338a5b0ee50f7e10a843307be10fc1f587eb07ca1ed43de87d88f6b10fc10a83df0fc60e443da884702ee04cc0ce8119053620921c8c7e3090a00941c88205033a0a9472c87dc8fd71214239848108f6239447487e3106e0aa43fe47e38b0a3bba1f5c3eb07c61f4c3dec1771db604ca3dcc2d105a60b5472083c11c5d1ebe2c283b887bf1ebc3dc834b0f790e461c8822907bd1f1670d83c11c251ef616782d105aa37ec1e08df68f730b4416a8ce30782339a3d7c2d105a60b5470083c11c0d1e6616882d5057e47748ef8e1e8ef305bc21f8fbf11dd107e50b861f05a20b5485683d885b70b4416a8a170c3e477c8ee82bf0f72216c1f88f0f10ad085616782d5042a082c16d91dd083e18041dc441f890a11cc16782d50b1a0ee21ffc48508e6120423d82610f950b6e16d821504161214239848108f604bc21e8433084e10fc20f83ff0f9619666ba885304aa067220fc295090a009400d84730042120423d8013040a35d43e787dd0f861f4c0ce87af0b7a05d47a843ff8722088c1efc2d105aa35a41e08d6287230b4416a8d2d078234a216dc21504c2067210aceef090a009423985630c021ef42c68799040a081c14082d505a6107c419826d23ba20bc16882db07820e441ef82151a2e03ec08387b4842b477441783c105a2085465d80fb01a908568ee882f05a239643da83e507d220dc4148215085e13140dd81c90a2637421efc2cf05a20b4c6768d771b8e384c69880fb006a06ec06b86591dc10b6e16a82d3083e20cc14a82cf05b6372c6798d7d03761f8a16dc8470b7a103416982d50fd620a4262883b1dca1f143bc8ccb1b16346c37d80fb006e0b6c1ff86e9021e0f7a3e2c829098a11cc24082d5042a1f1466b850f037a34323f5c2d105aa0c3471847c588e6120416a8829042a13140dd81c90a1e37723dec2310f330b3c16a87990f7a0f043e28d6119be349c01a90e31fe21a0c34387150d360b3423283988f8b1e643de91a3061a1f148108d128f8b0c3416980c30f8a330c6b28ff11da60b6a3e2c30d092e03ec77847bd859e0b441698deb1bca358c6948ce12346125c8208ed31fe11e6616782d105aa37a46b48ded1a5a0c348e3476d9baa06ec6824757839235c23a8c59d049d1cb637586df1f5911ae08c828a8307060c24884d108d6065a386c02f09221d42286c2cf05a2445428645eb83ee093c1268627236d1436898810722261f02255c3b90c020ed222acca719620d2465c44318a3a146c40a91d5115510a6313861d0b7101262558048878714746b941e9881e1cb20cec1e9033a225c012801b0042004c21883c30f8a10a401082cf0882021450e442988522ef2218c2d105a644721e1c19d112e0f0c443842517790f0e1e1887f1116067444b814d101e103c190872d10c230c40cf85308787067478e41e9829a07b40ce88970036004c012802107861f1428481e887870f0c218888b0f3205cc0a6880f05a60b543f580711f323dd433d81a10e1621847bf91d8886311540ce8431112d11560ce8897177a221c3ab8f8b111510860b980ae833b0674210888b081a10448eb43c38bd621fa0cec19d08aa10f41e14455833a13ac210888b0c820534407876d00de115479a879888ab067404283c390f613e43f5419d8842222c3208a2d029a203c15e88bf0a1a246c44384110f7a212c44991dd11061c342f287790e8a1bec0ce8455027e0f0c1ff470d8a1a0b3c16a870c8f7b190422182cf05aa1a443b985e50e1b158c1d9450d887a1084445887b0a1a223c386891b110e1d5e16985eb1f7221fa386c421111621ec20a850d111e053440787570f7a01bc2f5887f1efe0c84386870706b51ef6210888b0a1a223c16782d322a629f43de8877098a224a79ac0911d9b05cc55fcabf03391d5e21388868a1b1084445850d081a0534407851d0c8228b429b87570ec617942b18eee8a1b14bc210888b0bae246c44384111d9a0b3c1698e531eda1432766c14d101e14743cc81731d4110862eb8421086e4582210c4330842221c43d84130bae118c447850d09e6394a516c2d305aa16fc8ed48bf829a203c16882d30a32147c1c2887e8f7b0f8c1f8888323be1ef22f5c2d105a647420f4c2cf05a610ec1b7414d829a07a40a687eb145a225c44784f523aa21fc23984810a1e0b4c16a85eb083e221c45f843d10f613d416991008bd71fac44b888f0c7e146c43082a11e6a21ec8388ecd0eae221c3b1891b081a17aa79ac48108e6143c16782d3010a42a2516c14d05a639cc44387eb23aa21fc0f4888f1e6a28b443d84f722013cd62398481059e0b4c288808508820dc2516c2cf05a602142208376917f0b4c3b68085145a21ea3b6c2cf05a60ddc3b6887a8fe713d427987f281cf0b4416a844708921f2407388be8bd713d42f54f19859e4572765c3491c792ef616982d51779310628d90b490970b4416a85930b22212c15f8882829b079c0a64a7d85aa0fb41f783e111261ef478c8882829b1e644478c4114fa3b2c0a6863f1e3b3e2c44b44218842246a765c87b111e) (q (ReplayFast.packedGroup 6 0x1a20c1c41f0a2901a60d186c30df60a3428d82970532193c15b8173088606340c5878500d236946de8d5704e209cc123814b0d1e2d6c346875d006a12a42a781830a7d091e0c680dd048e09343f240698df60a6414b81a30d860a343f0829b100a146c14a841f031a007c241818b04de36a435181871bde0e041a187130d0231f4034842b1f6a078c0378d5e8d471aac3518c0b1d5d0a36136872b03ce0a34049864f03161dcc7b491c30ffd1dce049864f031a11d4241818b1ed21ffc0378cc50a1e413c158821310711bee36181a30df61dcc14a828b03ce21ba3b9c1a30d861bec39580930c9e3da403781e7031a11d4241818b10de1ffc6628ac30a1d1cae20f81e711891bee327841f031a1bec7c08b6d20ea21a409188c108222b0c46546fb883e0a5414588690fce062c37d8ab90382071c6ab46fb831606fc0e28d568d873d1c0d1841f1186079c47081e511121e943fd86c3052a0a64145886c8d8705c428d818b236a451c299427784ee092613c824704922d6a219d023183e10ca35ac64323111a5e6b382111a311a4e0378f688cb30ea41db45e7831a062c84945958fd22254150885e8a2b1fd414c8868851b1ffc446829910dd0a2e0c6818b05160a340ac86292355115e0af81e288671e8c0918794886333143f8441f814e14ac8d541a38862145422b8433024a1f7c2ca841f1036204c40e84f7090611d42888787031a06040c590990c3a425c149820b101632d46cb8df31bb236e46a18045005e068c0608c388a2b107c40d8655213210ca218c7df08ae165424184750a22145220fc80d08ae204c219841f1f02105421888208b2b150c3ef85950a2917966678cc48b2b115c0f58d488acb1424662445788ae10c4219453f8a3644ca28ac18b1989115e2b2881b1042145440c8123101616fc215811b101a190c20f853f15aa1b4c3b186d90e8a115c79e87b1026a05e43c790b110220b8c1de85631e96179a2b2c8210a2a165440c45159042159420885148acb20842de880d0c86107c29f8ad50da61d8c36c86fb08ae10cc3ef8c1f09d613d440e8fcb10363bb42f2880b055604644038565103e131421e8f3d10220fbc3d845e5904216f422b8f5b063e121621e837488af10cc22b8431856210c440344578fbe2034042878f00de14fc20f8821090a190c8c486d90cfe165440d8fb5102e07b422b8e5c8b2b14fc20f87df101a3f2c20e881d102e13d43f7453f901a05d428acf871035121641088190fbe121427a881d1032203420f8fcb103610447c04485901a107c0428c1f0822206c239cfcb03d910ce239843308ea120c242808503d61442242c41f0fbe062c8e184848a1b146c0ba8532890b107c67244738866107c3ef81ed0f1e11cc28488131a9212060388ce488e7107c3ef818b08e635bc23dd14519c911ce3ef880d1042190c3c791890db219fc0f68433199e3f2c40d853f083e01bc1b28fb5102e1a9c22bc08b1ed110ce20f8d6f083e1f7c21981bd1c1910ce0c58dc1083f1f7c4068299054e0a8c4058821083e201a218c80d04c2098c12a87b1103e46fc40442db884e04da091c12305b5107e0c6818b055a3bea1ffc52503c505ee0bd8ebc8313004c49980811f7906160c2846703110b7e157813681a700ec06982de87bf44541c8c3df07220c3465643eb8a863a921efcca507230c441898e1485b706340c585d305250b5635a874885a70a6474d42d18d861a5a167c59d04a50afe3208456842b189c304419d82e643140388fce829b05cc76740e782e63a0a012c1750c823e841624021855620f2009c50d1e3205340739131002600841f283e10f81008600991310866053407387d307d22282009c14d086644c444d801300421f8c41b819d004a095442b402188660534898889b01ce004c1f0819d0fc60094010414d886644c432c91df23ba0afc3e040e7833a041c07387e307fe20ba073c48108f611cc24283de804b04b46ba402190520954426401381ce004c0a6834508e6120421f85148037193429c4013887a10cc0738447042a07bc012801b0042004c45883e307ca0f8445b87c311323bf44278595059e175c1f542cf859e131445a42cf916222ec32081ef1dfa213c15d840d0862109c45685bd0d223bbc3b985630fe617920a6c2cf05a20b5416d814d05a60d441c88cf285b70b4416a82db0f720d2c68683c119f50e461e08cec85a70b3c16882d305aa1f120a6c3570692053216dc2cf05a20b5471583c11c2d053616882d305aa33e41e08cfe81cf0e448ee91df01ce10cc012801b0042004c21e814d0f850afe45083f1114d0a3e28d8ea0829b22c41f888b681cf0e4410a80e7083e0e42073c2d1142e18bc16982d507b2057c1c681570c4e102c16d82bb0b1e477c8ee840d051e1f4c3ec87cf0f92039c323843f06421f742de8fdd0d26147c3d9825d02990a3e0f7828f04ce0672147c2d1142e18bc16982d507b2057c1c681570c4e102c8ef91dd057e103447288dd11921de439e872b1ee621c414782ab12d519668ee865907de0fcc4724659a3be47743e983ed0fb10e462428473090211ec1c883df91ae10cc46883f1020e1f2a1c8c215059e0b543d7819d03de20bc1ff8efd07bd08d62c28234842b1214239848108f608543cc83910866234432c88d707e21ef43e546598fc620bc32c83ff0339) (ReplayFast.packedGroup 6 0x126428747df809a41e23eec4151d911f6e3dc813485bf046416f47d982f239a23e9c0a5004d1f3e213811b239d1f2e10e81908f9310548e6478182d601443c091648de71bcc02447c5805a40f2259c4b322e10e961d28557019d15ee21e811b05a60cb404383708027004c2bd47c38026336a2c0c0130b011f0600991928f73004c7de40db8026036a2ccc0130b311ed60098f708107004c04147b38026435a3d8c01321a51ebe0098a708f43004c8394799802641f22bac0130ae91e4e0098fc4822b004c08a478f802633ba3c5c0131eb1141e00985068f0f004c762478580263aaa071c01301c5038600980e08a2f004c28b40278026009a244c01309111de6615809a8ee7004c73d84e50b011d6e2438475090611f446a4277831a09dc424472b865a0272137cf3104dd1c4e30f8e748e1310f479746c3906a104441846ab8b0a08e2346c06910ea227c72f889c8d0316ac6c646578c7e3e6a2cbc6432045006e28e801a88b705bc22d427d8b2e09f22e0c6571e6d1656327912a8a7f00d45e3453782ea46a20fcc0e903f112061af8b9288d70ab48a4443980c60a1a19bc523066d10b600981d100d23bfa1c0d04d07790b4e2118a68852f2cac8c8427d88f2438211ac3ef21850886241818b234a33120e9c06908d6074c0d0818b052e37020e9c235052e08840e981eb1f161fec6a487e91f02103409d41d3846a09f43c6846b0d56044c3408173052e06340c58dc11bc2074c6d6427d83d608d6235829700d20af42438475090611f415d82d30d8610b43f487ff0fca1474326868d0ff6110c5b686d10d920e0409c811b0ff2170413e86910fc2164c11a4381885a0aec3ff82970fd21a343fd8b6d0db21d140ba87f11d92103c1c087f8885b0a5c0c580690b2a11aa169c221087e120c23a82bb05a602142888221031a3ecc1274381844210b408d8bd485a70aec0bc822105a610b47dd42d3844206341c0844105a50e060c68e87070209cc2358297044201a415e84750906062c2888cd30fd21ffc3fb88010ff2147432685910b8204ec34884390da22db43fd446b80d2074423581ed04421204235818b031a3bec3f3829719a635247e5886d00de1e54034885f0c9e3daa240c18d0316088477d87e708d61e5414b85091a921204432446b831a062c1108efb0fce06340c582211df614fc7be886d0e1221bc32580690a3a021414b8cc10a6e1d7c36d846a8e1314fc0428297031a062c1108efb0a12334c3f3453f831a062c1108efb0a7e01a40c6818b04423bec0f5886f10be1474432829702ea14cc27b87e68df7110409d4235846a200a361c43f04411a8e21f813a813b027435342d39bc6093214bc2d30d460a6414b91090fc11aae11086530a123a9c3fc46a385a61fa414e9109104d1a367c582208d033f2c3fd42d3831a062c1108efb10be4424169453f9f1621b2169c82305461f9a146d13705a6216213cc89104e6212213bcef90f7509262218069057a06343278b6d0db21b440a5828d0d21074e03481d30f1a024422182bd04f209dc3f282490c9e1fa213bc44300d20af40c68e870fee1fa43278b6d04e61b4413b880088d72db442f42bb80d20a2e0e881ec844301a40c5822108d6165423586ab0d46088403482bb10be14fc3218681081a11ac23a84830d1a143c7e5886d058a0a2c36c86d1023619fc35b81390f2a1b0c6af8e5d10d22d347da81bb1add1b0e034806f1ed51a3611080690576217c29f864308d6062c669806f0d191aae29f82bb10be190c235822100d2062c6a98cc109f22194346c0851ed61e52340c2bb08d614fc110868110be1a3427a84f910de21947e58f8110d91a36235868d0d47333c706468d85761a0442f846b0a7e382c21b842b10da21ac0ba8c1e8d0311ac1108069031616560d08dc08a9f07ac446446b8a7e08840c6818b054e11ac2ca453f844206340c588950a7e0a642a7453f844201a40c6818b0a7e06842a7c46b10e514fe44a818d0316368c6dd824110ba09cc77c88ed04ce1f6a28ac5bb0b7a16fc6c744a996da45a43d2424b8da21adc36c82bd012205c43ad824b02950e06223844511990b4e12d825d0fad08863f4818d22121f8411082550ea21f9215dc18d031611aa110c487031a11d41058220856f4194444816f0f750a362c79106851721cc208886a84ef16443484273831a1d42138c01f09060cfc459840f082a236c73988ea846b063411a426f831a3a1c2438475090611f477c875111a9091e325851b1d3e3ed20d1c3c50f41060e17183768163162c7f640698d86068c03481e5031a1e5c0f387a701621e54091828b0f460a547c0841115861eaa058c41f0f3e146c3c6864f02ea110c0c6829905a63e045b68533081a1b6436884eb09ea1c4436487ab01621e4c74387a107c60f943d491bf0f1502c620f879f0162022c8d586210c52182c15882550f2102c61c080b1063e0ac4739879104fa1e8a058c2bb031a062c6f08dc104ee36b2034c0690d86068c20f81e7111a21f4049864b0fd205cc0c580b11ece01bc38480ae8163024c28d864b02e614dc55c8ee30eba01c433f871110f202c41c1831105de3d7c43a40698d86068c37d828d00d2193c20f8b6d0dae1d640c1808b2356146429c41838c9e2db483a87f50dae1d640c58fe300de3d9c29a406983461bec13681830126))) (q (ReplayFast.packedGroup 6 0x68c0c08c52834706041a7834703aa0d1c61e8181039a469c0d18c4b1722317c023851317de0c2c0b1863109960424129896b01fe162c7ed8c6c849312645d142458ce21f120c0cc230301090e0228bfc83ab068c61e8ba517510736228844d039a0cec2a181a2839b0734121834f17520d1c61e803f08ee11fc2418507089e11340f5900b01120ea400a8c591d86312c0ea8c5e8487073426d8c5283ab112c227844d07f20f045b7841516d507360c081a398d20d346294181889a114475a8c6906b22ea20a5c11b05a60bac2bd41238a8a0caa089c5050a161662088c5830ae61222086c22701ee0e8a06ed1051542104c55a40198a3a14ca004c1a303a6006400487ab05621e42055c695227d002600c81a3001202ac421882701ba193c7c5883481bb074c14a91690da21b243f080690122074c14a82af10463c9c41886b31f1220aa055c1d3056200640558171112902ae00c81d301560aac43940ab803220140d18069012200240d080dd0222044c08688df112a0aec055867b0cfa1adc36b81d70c224612055c1d3112a01a40d0878901220a540c085212116239c5b686d10da61adc35881d502461abc05581cd005e011412c412380de01c412488b881bb01a40d08091031609146038069057a06340a580dd0246093442e41238486048a122c0690342074c14a86bb0d9a075c30a8f928247074c14a8069057a06340c5827b1b421b34122814a8033048c15d85d700321e741258d490515092e00c879d0f2e190c0e982950f4a12a420a81750da61d8c21984f90f190926196842b0789006600c8fcb0f4900663cb80090a42132400c84c70f5100663cd800903a60a5400c847d07da3bb4206841104f21e8a091c24b0346002415d82b90492074c13b812305561b0a13bc52104ee1324206801908fa09e4165427783a6175c2908295090e11d4241847d06160bc40b8864315aa1b641fd82770ff90fee0e9829500d23dac0378220878b1a9c193c15902a204d2178c40d003211f44448411110a09e6196811b080a0e6c183838484930aec15c824b0bae068c00481d300d2062c124812308561cbc15985bb04f21fa442f81a11bad09e60e98295031a05c43218ad50da61d8c13c85e8849301a40e9829505e21fa412488270a2a222444282ab0c82217c0898f931f821b32178c1d3052a0bc47c088d885e305c432181d3052a307c0e9829500d2062c7b58f8100de3d9c3fd42cb8046006400f80110fda1a3443142b99f96092a13cc5630471092e2eb8d4904f2092c15d828b999e11d400f8483002213241768ea521160d0213cc5d70316352466784308497074c14a824b0fd2222428a84f902e646e2125c1d3052a01a43218f6b04e2092a13bc7452162041c3d642598cca1a7489f41a38576063413c84c7034609dc13187d71df221620d1c23f04b2068a13cc26504ae098413c4271882a3e02125c7fb00e222ba124c1731f0e22220ecc5c72145068e42c82551121043e0e18d9e81eb046c82e400980d20024297828a801309c423981d3052a01a4004879f0f4a1e5c224851f0c9e43cc5b68f810db21b4420687111f563dbc18f80f50f5610443d1811b024610143ca839b03460ae207ac1d300d20abc73987950f1a397c3d1400983a601a417883fd0012239c46182af10da1fec0d08531169a0c7c35c8e730d963c9c46c400980d202440e982950316193c7b5806f0012232c3fa8f890aca22a2004c06903a60a543278f6b16da1b6433f832700561b4435b87111f0243cc28f8fab1ede2d340ec834f00b600241fd866080130c4402382cb03a60a545b686db0da2193c0b9844300d2024415e81810c360f1417a86f50dde0024380900d021e19a4124824b01ba03d474587b687fb074c14a806910fa2254157885f0fd206842988b4d063e1ae473986cb1d222212178c06907fa0bc422186410bca21f428a88490a3e165a2f2c64103a60a54034818d21e62db47c08f6b0db21b4420a841100de1c4435b85e511522304428811b21563a1c3e383e5117917960348fab1ede2d340ec900d0e0a19ac02442f183a60a5403488891186190c8b486d90e223dbc0c688551d0e233c17884c9113d0ff60e9829500d20af42f288891186190c224851f1ed645a436c86d10da61c4435b87631f562d34355886d0bce048c3fd85bb11b2070c3488a9907fa092a355c06903421fea2f2c06903a60a5432085e521e62db47c08f6b0db21b4420a841100de19fc38886b7064e00ac33088a91182046c85587c704ce131c46346619f563dbc5a681d90622403438286ff0ce6198481383e505e917960b981d3052a01a443e85e510be048c3f488851f7e2cd439e87430d6e19f45a681c31f69179635585e511211aae034851f0a2a190422182bd0b26186c35e90bd0fd1179613685d703a6063435582b28b2f01a415e818d1d0e09cc440889107c6164473090c484e311cc3d3888d11c223142cb88eb0c82074c14a806921e62db47c08f6b0db21034138841100de1c4446d8fab02360c7c20290ab0736234a2cbc1d3052a01a4157888d10de1ffc5b681a1188d11ce0c584731a92165c7c585e48b2f11cc3c687f10fea1fa42cb8f8b1009165e03481d3052a190c7b591690db21b4c38887631efe3eac3fc8351069e048c2cb87e688e701a40e884728fb310ac08d87d88fc7) (q (ReplayFast.packedGroup 6 0xa6487945458f2602e2298c0951d5d148e2c2823c8a430f8c1f889d68a3f0e6c2118fd48a2b0a043bb4507892e42e2216c42d03c5135e0ac8eb31ad6148c1c544c589263c2a259c4cb180112a60358168890f2cb459484f9168511ce19f833d09c6101a234c495042e3f9c3b3869f0731116622c80ff01f6320a22ccdff1929064624881908047008c3ef4451804612ca091c0230245113e0118772889b008c26b444b80463e0a219c0230be110c60118f008827008c8cf43fd80461f321fdc02322dd0186011806087f3008c2ae43f78046154a1e2c02323190e8e011907686d3008c847433b8046156a195c0231b0d0ca6011878685e7008c73d42e1804618e20b4c02302d1031e011855d018d0b3600380d0852716642dc428b871206aa121c557174101de747803500ed042654a83e31525008e0118c63048604241498b888213090c5cb8109059a2e62084cbef007a090c5cb828b0212008c63183ad172a2d5c374868b1fe22e0a149c3b104862e5c1498b988517090c1458b9684870b8462f80ff05e631b45f782431fb50c360028e7c85c3317c0118c63075a2fbc017810905e60ec48108109187e0b845e1866f0d0e3fc2170c1b317f10b365c2856305160a4c5c4803d16ae1ba45c183b9071e11641704293970a008c63183ab17062e5401c854b01860a4c16683c1234e2e2a149c1090e3a1a2c742428b86160a2c1498b8a86132bfc1f2899e85eb0da484642f386160c441458c4a85e30c2c81042eb8cde1a1c00042e1889e11345c38c271729092e0e483570abd084600e81b482c7240c47f83e3120d057647a825511f104260848bb504462f72084c15d0c62058c12981090046318c1758601075a082c5f98bf1176603ec1088be10aae081400b83b117ca126c170905917ce16ac12542eb85d62fdc1138bb285d7088c1128bda84970c3412586f107ed0ae65448a8b08222a4210fc69d0d12000210cc6eb0e2a0ca2084c109044608745df41099766087c5f140238432008c08482e306160d14206844f089a41741da80bb002e39fc1708c35178a305410882b918990b86227845102a90ae607d803b20760bca10cc2ef00463d7c084415589620c22084c10902aa03ec07f8b8282ab04245f78155089618c42278163020a26d47e986230b72161474a815d84462f3a084c28b0572008c206815502ba31345ff821917e60b8463a8543026a0214822810885c32f4c1118039089e1134248913f0d2a1a8402482411842309c8668c6e84332fcc3188fd317a605540b1810504a6088c10c82d38b1625aa10ccc77092a0862165c25715a10ae624d840d093a0ef2149c31117210a2e2278451233909de01d8f0884b312ec244424b87820bd210dca07141210445074219881a0edc73f8bcf1bea306a0f8c49504323a8a0eac22b038e064434d86990ea61d342b584691d8d06061f283ef166d059e5db84971ef642e2084c63502ce078c0f6402383aa112c0c080231cfe2c340f88109138907c622581630c62096c1288adc80470754225818100462a84206816302aa05743188137161a0edc118858516b2094412e8adc80471134227821b184e07c4225818103aa2d3c51e802308a2092c75a8c5504b206f40e3828b07f230b413b8c04851711342278c271866302413bc28100c6079c0d7421b8436008c206815502ba09dc82f91bb026909de0f8844b089a06040ea8b4f147a09dc125c24b051640046068bf503862f7a145cc550392096213bc44b089a06040ea8b4f08a23ad412c827707f2307410b8bd084ef305c10b8bc884972ebc5ce8bad037a0fe45cf41f183020754125849f04ee0a4c225828b03e22b72149c62b02ba2b0c5dc82928517058c318825083e3112c51e8af7053a082c0f88fe5182109de1258557041610340aa815d026e04d476a844d089e309c011840d076a13147ef425997d20fe45f8424b889a103422791170435075608480230302113412c81a303aa099c263824a84b304240c0825904ee09e674c8b11134209945414277881a008c31586230afa150c3024259881a18ac3118fd684972cc45b041d59616104458941a3a0c6270a011c40d02aa057409a8bcf03460604206844b049609dc0118a5118d1008e225844d030210340d1824b04ee2d7c73f802304f211340c0840d0346092c13b81d5168e112c5af83e504b2058c74589ca804711340c081d5168e103431186310596008c14583e3057210442dc8b608573188c318844d0b722d4a145c44d03021034145841109ea31e42f090f316150a2e0aa815d026e0a548798b1280470ebc82f858501760074011900b05160ae2165c1810896113415dc0dd154d0ae663a8c4317e634dc82b82e084ef39fc31586230c0a182c82f82950b1615f400e8023201609dc145827921e62a0a145c44b089e05743c580ca84f3308410b8bf284ef112c5ac8aa104c62c32125c24b089a114475a8c528497068c62c8181089a0fe45a88a3b04962d5412cc4f518d1092e2268181081a18ac31186050b1615f454f8b5304c62c2a0eaca3b0822290a0d1c44d030210343158623089e13ac28981a30c120a54158824b0436309c0ea421b84362f6c5d982191775092e225845115462a8454e850d1505086e10d8c29042e2fda0eac40d03460eda0e6c47f08e214420d1c513081a05540ae90608303) (ReplayFast.packedGroup 6 0x34923d2c0c9040d1e8e3d187a48eaf1e841c2456588fe215a2afc55f0eae1592115c22b225915ee2bd8d6e85f320ec17c88668eaf072c3ab4803900a200c0e481cb1add201e660880690f314ac89042f986aa33f20b4c9a507c626b2097c2f9065e1222094c12f025205a243bc18d0f7121d6095812502d108ee15591bd047521ce16080c9151d1e26317878890e311b478340c9818a0322437c11b084e1142436c49f089a17b4287486b957a25ec1f28aae90d315f47f046f1a1ee0fda26fc4df0de1219e678834f1c3110de21b837090cb099c87a48638bfa1e1a430c2c10b3a1132391c46d0e45217e6828e3b069e393242ec6510c110e0686d838090b729044a4826714492166036837290af11c4287485589aa0dc216ece2305ba364a019cd411a0a38ec72680331c89214e3d0838a90a3187c787441b8b42102a1d4c3bd0772106c1d4484f9a22026a069c31301a52136188900e8d5f43fc6c04639a1f21aba19ac53d0c7109be13780088243048419a40eb81d6446a425c1eb00111efe3df912e816700e405944ff839213fa355c3450d55212675b8e4e908f0ee41de84270751210e2118378907b059c71146498c921904592425184a243a4071483b9c7a341c1a58e24881743a43da40d988160eac06c41e994b229cc5448a8b03d22a1241bc261137520d65a289bd04ce2c223dfc8a511c61f441f687be9067099c12e89928d772b9435d42cb859620c6418897904aa2632418c25b04c229b2417ca6b04aa09844c1482d802616e2064c0c902d120064d483e9162d0f6e23f84e50f8e0b821a8c51707b501de1a880768f4742dc3d1899e8fd31eb440082670fd120ae867895321ea28aa414c94f149e099c513459f8b3e0b82413c29f13f920864108944904b08e41568208903f01ec04080269033283440c881f129e207c1f48a468c1718a4305482392aa10544a4482192aa0a6c4a1413982720214499481f90320f841f7894c903b28f48798a249037328470483111c0520664a38a3307ca28c2340c681146e277227ec4fd032d06260928630826f074c0c48136902b01ec0408814902f29e453a8a7b1f7229da08fc121023e175240ac2c101c6009c0b480c904a10e8e7e383a319b206e466643a3837e07146ac4115810a05e40b29135126602e41d1811490270214408c93308a1203e041913481e3169c0788e8721d2122486481ff056520366c48cc88ff71fec64b4053805e014a3f2c7e51aa11f9e3f381bd038e368a3fdc7fb193d1fc63f881bd038e3702405c80b19160704646480b837a071c64d480984624162403ccd315f206fc0e28d5a900b34246cb81c51c191596666856519d1200e66481c719c91ffe5a68eb105890436016810c8ffb36146c9831119251fee0dc8ca28ff30d8484647f7a286377a3facdd9037238323f9c2e301951fc66ab81c11add1fbe28b80e30f8d1fb64b6858b135d1fae17e80268fcf352c0e08d4c8fcb369c0dc8dae8fc332740de8c928fbf011c0228daa8abf38442af8d9a8faf10fc77947cd95ea2cfc2a98b088f2332540e48c80836306c40d7846f0f211f1e25785a88f8b284457682a116251ede3db8b0905422baa3dbc2a705322bd23d5c7a71376260c12e899e8f5307f415947a7a05a096c1338ad88f4b26a489c8b1c84bf405c12f89851341097e12f8b4a8f470fb44d6466b8cd617a62f482251a891e7e3238ef71f611e7627484888f3712643c5479785c60ee23cac4990a2118f64f786470c7a2dea2c6c49b07ee16323c9c499230640e42fd85f307f5035607b80d48f2300341764115812e04522e8c62f0c4216e22e6c5cd0ba21f0a3c6ce4f196a0c4c71347898c4e1e223c5c44d0a1d1e2627485a0877740241dd4787893e2b4c28747738a1614142d04763890611d428743d380c60aac0d740c787a6031a198c3310d4d11460bc813485870b0c17085a708a10f1632883c48e3b033c01342cb95160b2c4d445a389b21734244459f8b3e168c2444705922a23cc12d89128d231a4459246bb95a21aec58e470182de23e2228c2c308a23aea2adc68d191203ec65c425f8ab6097c56545a589f23e5a2d0c5a50b4212220b1c93102c51bfe01f90528deb11fc10446f189c60b82377cac70e791b362738cf502222de2361c2e30a250c261848b028d7b17cc2fd82e08d77097c4d44147809a051a35cca6104b6259a357c51721051aae7388ea48d232b5c12f89ae8b331664287468d81fe03dc6a346678cce37e2337c159025b054409b4127825a049c0b440d381f23fe406986e9000a19cc3e2466b8bd23462334c2231cf915ee2bd8e0e8ccf382c1a38e048ccb380c650830f1bf116662cc83288897038422546618bea0fda31cd0f70f3118d6531895f04ce299a030c061011118c605b80b502d118ae0ac815f019d188e7c8820301d2178a30dc96f01350a3614688910f76097c42445f18f82100a2f4c223044e36622f3cae72006199a2f2cb1504b62b822f1c2cf04a612bc2664597892a30921ecc51707b1160e2a58fea85271604149457b845e34ba10ccd971b2a178c6b740d98f821022019c0c30066086434180d880ef016c03b43e78eee14ec613410987ce04222b2c1c70abf071468743e787da0f9c55643d58446083c6954335866a10120a3c3d5028d157624c91c48ab7096c1338ade8aa7))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc0da491b8906007c1a1401b9e2e006a416c651022614144164527820e07ac293491383a60a5400c80689223262c4f240ab8d4202aa039c0351ff601ca487c3531d95182e310860a921b3ae472748df921e28bc520879f147919b6017866c8adb15b427c88de91eb33d41bb48ef92920fbc51e46cf8d9e25e40b68a8a91db127417648db91b646ba475cdb9196a01546cb41ab80c606aa46ecdb51b2601546594291a072411414842fd85fa2372474c179126604ca473c8c706e923960e48d9291c7366472a81c91a1523861a3816691bf13dc59146cf82de05d44b64315a2ca1b3c18a48859f5e2d8427a8b5c8b4b041c0f585a5020e07ac44248dd8a2e02622acc3cf096a15642d448db80da3d8a280c4910a023a4a303c6550c0d23660f591ad03ca401246bc04500a523566ed81bd1b310a460e98290866b12640f581e509720cd42cc48d3960a43cc59d48d1967e43cc58448cf83a61e1442e48cd9fe60f7a465c1e311224442436c6270c3a21b237ac2810dea431a201cfd519ea06d42e784028c13144c81486088e0312845d145378a6e1c02462c537118a05ac49248c9837a3372463c06d1989231629b87011351230e0de8dbe86930d4c1a48d3c873f00741cf83508eaf0bdc3ab48bd9992342c1178cbc8e0305cc38047fb854e3ca234bcab307ca2b021eac3d50d2d1c764c389a281bb03743fd42bb8f721c7206ec2bb01ba103c55d40cf804e0eb4067484b82aa0c72315c1e30c5610b22f2c8c50bc907562ef81d480ef072403b414b9096052a14fc8bd053d228e3219186835b027c0d641e189c207822a7c54f001120e600481eb10711f5600481eb0fa9205600481eb11451b360c586cc8c47155c31147c182f2205206cc7c101b10f6e27083da826f05e409b41d5891a07523f9c7f313691e7e1f6879e8b4311ec171888d08f50cc629588c3066107ee0fd85a104a61e3c22b48c584ce2b3235cc6b914c9230e17d88a89183115c12948bf90f60b8245ec2a3053a0aa457848b989ba3b9c76e48b3a01630c4104421184220b82351c0fb01fe321a23dc23d0d450e8e1d1882a837f06fc459847a83c3078486a46a383da1a8c45c8513158645f480588bd094200fc872842c917b144c45dc43f077922e6351900b039a144c1038249186122de04d893f04ce27fa45ac43f0a251a8e3518512916707140dc8cd4837f33246ab81bf1add22c6458809a8b47103c4f344e58c3e1392148c5a3052122c6132826712ad22be28d851d12c122b63d086a691570a0c09a4381a24a0e02454c0a1071520f641e8d92914f27641f683ef13910cc601380a10661202e4058d928d171a2c00044d78bda17d41fd412d8716135c096405785d6015a452c42f07792166018803b190507a60f48a82906f05640a881328fa704f41da40a181421f4a417cfe908c9202e80d8e22842b187c10a4433895e10ca304c7850c1115ee30f857a8ff703745604647823610122bdc6270c5e167a272c6270c5e18cc2cf422b8af608ac6cc822d1a31138e2718ea8851326840d18eec84cb2964532826512b908462728289042210c2023c107008d0e9e19983a7091116ce3238a190c8e16ca3c6c7850c0d12a603384a88e1b3a5c0f14705998a207227dc4fb0d310386043807f01c105760ae8704891f1edc5118a1b053628e2023cfcd008d095e535882f133e095c56443eb961226f412d8ada86e301b41b8432f9426251a183c80b0ff5011e2638046814b029488788370135097659e8b02814b404c5834047899209740f580090a5e150c02381e7097a12dc1978dc510920fac1ef8d9d0f1a2254183800b002a029420d81ab099e3d8c27f870d19010fae4248ef515f621647b1432f8a862504662806d07d60dcc12f40478a861504264825d03d612f425b88a5065e38cc7118cb31c9e364c1ef8047091e40946a048a583d60974264854303ce250423086bb0f5632cc6da8e4f1b2601440e381bd1c1243cc6ea89811fee09041408df0865f37140048895060e463c0058089065e106a444c90d1222099c47848319112229441889a8914b09941308b1c91432c3489e8b589113026c545826712f120c613189ea904b26bc1328b248f8b1f1484e425d8a860972400c6031e810c26184880107de0f844d24255905e20c442b83ef07c209544c447a7911226bc150899484bb079c0f584c7099226d43d186811b8a1aec230864f04ba0fbc1f6878d1b3a259c0e381c91ed509763d3898304ba26ea1dcc82504790e762bc839d07710cbe183919d00960cbc353489f9966393c3868d92913b393c68283591c990b462fe851284d709ac16881949137195428943c19c6a0f04723444f8316113a0d6c1ad03c5183e2958f850c1d22661b48488912f168412948959b8a0c0484184b504a5224e5d190e503c522462958f42911f06f48178dcc828f093c0a3824c90cf364c72781bd1ba91fde43387f7038e06f46e1486790ce366a3b6c76d1b25223621e83bc911726c45934889854e0a644ce48878b42093a087ccd1021e3572442c9c709ea272a441c4f513e5220627084e505e515b68528b0e8acf032410444658ada11942b3487f863e0d6a37ec6fd07050f9e36b875910750ece1f383b290fb018c43dc1dd2215219e6ac81c11ae1215e1f083ef12e920ee27a8534900b156c22c8223037a) (q (ReplayFast.packedGroup 6 0x1bc2758619089211140a181490c261bc435e83650712174c495878316c51bc60f38e2c8d7b3e2c28945d3a2fa174c58f41858482083c0c2457f8a2615fc89d405b80b2016c6e946af8d5e282c55184f9158907c62ee81f08d673cfc0f643e787ce1ad21bfc31f06fd1a3e0118c008cbf13d415385328c8f13d475046338bfe074c1504217842e3b5a312cd47197e072468e459f83da166629481e28acf23040f640bd817a159a150c0bd054110ce05e8432895302f425443d7817a0f5a19ac0bd0669084605e8210824f02f40934061817a01822c6c0bd0f49113e05e844e8b1302f444040c9817a0322094c0bd025115ee05e878a8aef02f44364537817a21d226fc0bd09bd118e05e86f0889b02f435e43db817a0f6a218c0bd0b3d062605e818887fb02f42c643fb817a1e4a1fcc0bd0b31008e05e8022824702f409143f7817a11321c3c0bd08610da605e83fc867702f41fd432b817a0fe2194c0bd07ed0c3e05e836885e702f419d42e1817a0caa160c0bd06510ad605e82f2851302f4170428795620e6c8a74285812602ba128d06f11e9092e351911284871e4465c41fd8aee162424441f389820a4a0f0c59b156106de00781fd04a106c6453888a82cb0ec426484c708c607840db81e1099212740b282ed001e0ec423183af098e150c0f38107136a3a044018cc50dea06c41ea82ab0c350786264849d02ca0bb4007800d0762118c1d784c70a8607847b1855f03ce100c12181b1052a236c083828504f2228460991130511078605e813b052a118c0f58009099212dc26385430ac615042a383f7091207842c784df050e46bc38241e1913a237a0b2c0bd076207ac00484b70a8614bc24e834506ea05940f385410a8e01b41fb8f630912133c44f41658762118c26484c702ca06de083868082cb0ec42a183750a86079c463412f825e22b2009c0bd093216dc2da84b9089a004c3c541618bfa150c21e851282b7243c71f83471ca5054e79f806d03c104161b0865e8203124c18740bf9bfa38441258d70817b02f40b280bd02a602fc0ad8134817f2fac0828491017a06dc05f8b9b07620e641d58bb118b614dc5d540bf97d604140e4816102a6040405f4105a03a3192081c0f7000102fe0db8625058218cc1d885b9128102f65f581b702062e9463287f9189e13442488b8d17960e1c846834516fe1acc0378161056a054c082838d01ee088c1cc86690af61a5400380bd017e1bac347809303e50e1e0db8103174a2fec0548beb171a31945e5804501ee12441c345e58bca1c744e94057808a00b407b805682072fac185816102a6040c3238b8d02a606dc0b0810318b618cc18d83dd0d661c6c26484cb0ef20b8c632901d0f36144a38dcc5b06162fec07f84911fb1191e10586468d6718940a98e748c8f0b044b584cb04ad0e1e1118052836f06dc0b283868383373c0e081c7118507066aa81c11ad918de3fa8d968c5b18dc68c802d1925188e2d584648b4b123429b8c028af739f400280528a6f1a6c3a9869d007208bc2a5871b209113861a285a5020e07ac7d3427384e61e9a20ec01f0af50ef627083bc878f00c441f438d918a09262298536835b14940d6423b83d609220fdc18d03f5052e24d8622823b046411d40a18236109c40a86b30e5e0cb420e814b168618a43168647023a2cec320872b071e0e6c050892916660e340b982ef100205dc1e389b8900320547a2832b00fe4142050c1511e8a02823d3c59d0f5d09662618258849309243d3880120891e9e25082490f4e2232400c1e51a063b723edd17d22a11e9e82a849f09ba062c8d28fff0bda17d41b484890aae079445c479b8b16031a39dc1770fb519e663f8c9d0376324a32ac8d51ca918de0178039190d08a66a082291b2502be0b98f77015d18c6337836d106d182621e866e8b47127c287453d8472472c804430f861e302c80f873a8867126486e84cd08661c8a11bc2b1046d14b6448916b1195140e076824c89af1e9c41041a3834610542d14387808e40ca12ac25506110e1601b86788543127c28184d6853f18dc310862f0a7a1e6a14cc29f05422a44507829914fd0a862eb882705420a9c53941e1870a07841c343bd83ba14b2063c43f018e0c6c1de40c7818e19442fd8655061618c450686088c63041c054822b0c6208f43bc46319b26257c46e4609847a25ba063c43f1022132c0f588bb018e12643ca8483087e18241608107056225aa063c49903d622ec8728795089a10fc24186091d3a40a44ba8801016e02d409280d9018e18c24bac43f076d22ee17188ba92df041c4b5489989b622622bdc4890f1e06b21ebc57b07ad08a61148e0892bf125472840d584460352458c313204122ae24a802f20552266250835f0a2120fe18981b28fd7180c1b3851284ef03e418982768f3b0d8473c426591620994131826112cd14863c2879c881f103c290883f20291e360e98651097213043c640af815e1084462466da1b20e7e1cf87ea8cc3124481b412d825a3aa2302c4911cf91726022866c8b8b1724857434d915604ea1a4cd3b069234e41a68d328b8718142e285c30f85140e329849b0bda140c29e8661113125361f78594928f0c847904781812214743c049438c7e13cc8bd4931820e3cc464842018402080c00e8bd8917f43a4127855709110a1e14388be924b) (ReplayFast.packedGroup 6 0x365c6a18e2701aa32d20edc043055e005c67a85570562081c00e86011cee0d340a881db03c607b40f4c165008d076e2ab818d1e2641fc25187a0802f155c02182b1055e080c10380e904a6010c15785570562081c00e820301d2005c29b812d031a161c3c4412d83b606ba00bc0430aae0ac41578207040603a400e86010bee17bc2be818d002e0ddc251825303061e240d781e70675005e02182af0aae0ac43008207001e005c0c6873b040603a473b857d1f16094c2d38e39105620c413c807110be103c68340438b0e010c329843f0b8a04b472d8ffc825b10fc8e98fb304a5010e21f813b025a021c03f81ed03a207a41b08389041a076c02141939a82393c6c991130c09010e7d9857d1f1606341d786ff23a60d44745862d045226d418183011b6a364c7048e4f0086129424881c7032508a6745804f136a009c6c98d411c9e08a405d866085a7399c8bc420d83da182c2ab818d0cde166429041e99cb607a4096836f03da021c03f83450c1615f47c58557031a083404d8c310b8a076c775844b05a63ea428f8c2b107907a6096836f03da182c2ab820d18623bac305836f041a30c40ed85c5031a07a4169c6d505fe309c1da420d99ea19bc0f141e984160dbc043807f1f6630c42e28fa90f6a1ab2096cfb30aae04b4618909f001e474c72d8253040904e61ef87aa825b3ecc2ab91d3025a427c0078253041104b63058fb3025902be04880ae825b155c2b388b2824704b42f685f5017a17fc2fe849f0512048c09c90e4825b17b405e812303da17b42fa80bd051217fc0e98574817b17f42ff813b0bfe0b4c2fe8137002e04b4317849f0a8602f45d18c31064a17d42be8f8b03d2082c1b4820c83d30794808809d020e17f42c581e9102e22dc2a9883085a7150c05e849f0bfe17f4337889303d902f62ff85fd0cde04b42a185510c5e074c24f85050ee6021404384e509120ca416982df017a41bc31581ec85a717fc0e9877302ee15f41694329984e2b0c837859e825b154431785ff03a617f473984d509b612d409d836502590c962a885ff03a6127c2be83250a0a1dcc27287c6864b0c942c585ff03a6154425a84d50bfa127c2be83290a8612248d6831b1f160d1c3bc8c9102d20a8c33380ca868f0f3c1da43298bfe17f477443258b1617fc2fe8ee90a86127c2be8ba3186218bc2ff85f50bfa3e2c09d8325001e00fc1b4831d041a186a192c5fd0bfe04ec2a1849f0aa215f481485ff0bfa074c044817900f602d47d180270fde013a044c1ed083a0222191d1910d650a860e880690f1d0a2e0ee910282d343ec0b483e507e22c62008c0110e3109de008874a845b19442e141f18a8646b43ca4149945e23bc40e414389360ca4244405d844603dc82d401198ba2fb45c78bcd00220c4c07c8148802330ec5e6805d00220c2c116401180ba00441d88c61094611245d2879d0286319c6288e6f2085052622384430dc23fd2059c7990936460c05984888287052402e4011979a017413b8c57075a004416b84450886050c63081f1083109de5d3801100ba0e5433186e5058e319c24f82770bfa141c1a58c510a86471213bc011072a1c5c39982d7088a110c0a1841918c1004613b830b18762e9c191805d076200445e68c6118ce0d64222844308320174145873080230d7c26d88ed0a860044240886905410c8e61d8ba700ba31441d883248593413c2418013235909de61d827718b908b61168b8e84ef09dc5c7428b8e2a0e540a44277979a0174116c72902930ebc62b40b389b20ad202ec14901662e9c02e8c6718d608b462b83930e2a1d841458bcc845b052411683ab187508b60a48c6b00ba319c0598ba7171e12340988bcd185e08b413b8c5c85173a240988c2e829331ac02e8c6718c2052461d835307ea07c639a86e50a0d0526630805d18ce31ac0598ba7179a052424e81f082930d141b0814883e339e41858449088e110c18d8c5d171e312407c82c882930c8c62840b398d60174633828b18c22fb40a48c5701661ce439a87370d3e1d3c3b28e8f0a7e1dc40f8820b185e301c28a8c18851731ac02e8c6717da0a2c61d8037091a0d5c74686e90d3e300c5e6428b82920eac62b414998ba2f342d28bec81670d641fa405d81660d1c02e8c6b174e314461d8493029102ce1a3805d088a2f345d38c51051631841d58c570a862fb405987eb185d0c96630828b888a110c1a7828b06490d1e02e8c6b174e0d1c61d854311310d1e26d91a509b6175c1a38c6106c6150c3ca4347888a110c68083550dc50a2e3818735083105261a5872d0649050e5d38c6106aa30ea02ec5430ba60a2c2a181490bae0f340a1834718a2017461d4347818e2e9202ec28b180e017437586df0e061cd43a98c6b0a8605242eb834718c204c46178bcd045a1314232830b0b5610ca1a3c44508860d1c20b43cd888a110c1a2836d07990526289834506ca0dac6038c510c2630ea0a1c543051601bc27586bd0292050c30c43cd980e3184628805d079a105a30cc513068a301c628861380ba1bac36f85078a0e2fb20a4c06f09d6050c289836b1875050e30c84450286052430984431f1639cc5bb878312691af62a185d386ca3a72145ce2d03ce13ac037823b0ba61af403184dd1e060a2c1b287948d7b186422481430292184c221892d0f062d922e9ce2d0476))) (q (ReplayFast.packedGroup 6 0x35e06b919701ae10bc2a180d7086a1264287904508be04160a8810387fe07b206bc10308ba040c798854301ad040e2a1889a81af144c168860308f5030601484cc81131aec2f38f1f0bc9017611e805d00f602d401f853702620aac1db8239031a038c804405d847a00a401f813100ba127425d823905c60edc2b0808880fb00a40f6405f807e041202ec0c1093a39e402e80d7087200fc17a8ba50c4e187403e81030052017c26641038012189c01f82ab04720edc3d7900880fb07ac083807d1e2a13348b187af0962040a06bc05d0182127473c87f905ea00fc01491630676133430f84b100be436406b41038f7e393c6ea8d93037a250206bc1250812445c11c405f80fa018c02f859e80bb035c0818ba5093a39e43fc82f5097216ac01f820b0472017486f842909d2018c139853c81af1884317849d005216e4873405d8c5a017424680d70ece1a7c89f8c931a3204346c840d7891a11942b485dd0a96391a02eccb50dda350c724849500b9030617a8ba50c1a040c24e8e79068a030425884b903aa035c65a8db91c9e38dc02283112061075610c87fd1b2616c45a240d783aa32843ef881b20623822060c029093a148c266402d9a8632d46dc8df3005a090407b80c101ae07a434141039b322e9472a84910416351411e81e70072065c34e8689020632da0f3cba50ff20bd46a28239093a39e40f38d991caa124401f865500c60a040d7812d196e0e2402e8e4b019a14f401388950f6107a635086bf18e62aa2002ce7d0d3a001412241e79026002201bc037006200f463d41d98bd2326464141bf837e08ec40140b1805202be05884cb015d02f61149134816302c40f280bd015e15f421f819d8ca23bcc2dc40bd833a0ac41578295017a02bc3288f8b09d63a743ca8e7310c20fdc1658a6f04ae163c32585350eba1d7c3a286db08b62db44ae89a7130225b44ca851d1691067605e80af0afa19447c584b909821e348bf85b9119e13ac2ce840d045615fc1658a6f04ae215c7c640b1815e15f40588169885210fc42e40b1815e15f40b484eb087e02c20b4c2b1052a3e2c1c680af0afa19448bf85b90b3a0b2c53785350eba1d7c3a286db217e3ccc18440bd815e15f432880bd02d2002408985b882d302f428280af02d241ac19a4169817a142427580af1f1606340e982b70ea20ac41658a6f00d214740c687510996244c12b82350f7502f622080af0afa19440ec80b1010a41ac05e891b06e902f605784410afa08b2058c009045902be0f480af088202c4043807f010a002407180bd02d23ecc7798043049905a6043807f081502f60048773081502c60f480af016202f43b9818d001244d412640bd815e11040f486fb01623bcc0219081049902c60f480af0882420412940af83d23e2c058838d017a0a5415782b1106209e471c882b00e2080c0f382651f3219f436b8b6d015e45540b440af80e20e347cc867b0d6e0244057819d0c223cb45774203817a0ac47c580b104f220c4157829503d207b46e2820705be080a103ce631ce61ddc67a824f049a18bc22b4203817a0a547c580b1056220c40f482af04f220ac71c80710406371410381cd0c0634148058658840f02f414a8f8b01620ac441881e9055e09e44158e3900e2080c0f687d704a6093c0a7815f0b1a11fc21f8f61118241bc682420383da37147c5838d0246005c127824d0c5e057c0f1819f19ea39cc16f90f3214e13dc85f82d5039d02f60f4843f04063ecc05e82148407474c12940b1887e080c0588207040610fc0f48279050608bc0f4850303ca09944158f8b106205e4127824d151e187c0ab81351f16207c15b826f07861f5441c82610a9d0b7e0b4840f1f010a0e21f81371f661da2117c18d087e05e40218ef30ed221dc09a8229831203a440f4207887e02044998e648407048c06381f083d325ac2c5913a836f1ae44ac8a5e836313d43fd4193949a43cc51440db94022a6c27a8a968187021c03f81b7004d011e1c5815f07b900a608384c7018600a426480471f9a06c2023c0db0186041c2648543098e3f2c0f380470d0212141ae88e681b701bc0618107097a132426381eb03ce011c73c8fcb136a1a046e287a30d761eac4b584610d460fb432789671ed60a541538d7f13e5030e6a085470a82011c0838029097a12dc2648543098e07ac29780c305ea0ec40c984cf01b5064e004848905e6221c11c896a81b7393c6c984ff1a09030e2a38541005212f425b854303d6002429780c303d20edc1958489099e036c7264165892a014a061ce4d008e12f42a38541005212dc2a181eb001214bc06183af0656122426780db9c9e364c0b28e508187391425e8047099239e41b0803f0a8e150406184b703d600241db8143020e150c263819301b6162c00b84e912d6093403180e283270ff4105819282cb12442cb85dd09f500a60b28fcd00520d1426384c9008e15042a381e9020e23b44da800f1b8a25ac103823c82cb0d1425e84c902c900a61a284bd099200a40b2ce79008d00a61a284c90a86011c4768165113a00a41d58e511c8a364c1018d40841b00bc8a0420784720aac1c342038b2e1a74344822f1d09076e7ab8298818b1f9c3f240438aae08c414186010bfe005c1578207018a062422840178aae010c15882af0eee081c00b81db20160d8425540d59c92) (q (ReplayFast.packedGroup 6 0x36dc7268e3507821bca03ac0290496126c08384cb097202f407481e501d602a422980130afa05e408289af0f7625144ae899f09ea1dd44ca85cd02320ad41658cb506120c4483d8e3700ea3002082c57d02ea04444aa810505463d22088c17502221c9c7c0851d054e24f2088c17502f2103420a81a920d60214088829519ee135a075c2fd137226ac0c9857d13e20a9c7c090f3082a10441f081a913c60e9c4ed40e9801212e42da85b701d2137c0f940e9817a00240ae82c10b0a03ac07484cb05a2052c1ea40e9820e045462290690a3a25cc0748956822b175c20a89770352045486542d182e6004c083849b0b9a0ad403a851906a60d843e4840d082206a429d89cd06ea01bc12340eb817a057416085850996004c08388fb11e60b2c1f083d511fe3714075911e859732cc6da8e4f1b2613b427a89c08583161400480bd0972132c2db81070afa24244bf817303e616241ea814b0b9a3d5c15a89af052a0d4c082415d8b6a041c0ae8fd313e1057605e8641020e241425c80131356057419d89d1012625441538693198905760f680e9897216d42db88910a560b4205ec5850936041c2da84cb01d23f0c14a84b902ba041c3e8849b05961da405e85e282bb27a44d4864d0fa2240c17a916912c61b5c1608759129e20ec4f641118c862b5436b8759003639b428d8960820b27c400d896881d303a408880a902ba16240828fb682bb074c25c8580822312e42da81070936161408888bf02b904462c284cb020e04440aecc0f02b904462c4849b0bc61d440ab8f9f029503a625c84cb0b6a126c08885e30ea222fc0ab80e90b123e7c2c28f908223041c4f4857d13da26a4165811106c6240a088c4b903a604442c48107135215f44f681e512c6253c8ad89990b9a3d5a1b1c3e7129d0d864578726867716d42db833b05a10d7e12581a8858315bc15082c086bb124427e4359939e0d244f54355910e25aa1a4c51b22c90be628d8ead1e9900ee01d8d148587041c0f5894109ee179a149cca5041f03dc69a40ab994a35ec6d88de7005e090410780ab05f108d61f08fb082df190420a8abe82c305bc1f78cea82b721fc1c44123893a0c6c11a410d820e02c207cc06f027500161b7824b0c5a06a4510890d069232bc0ad80051c4d004e01480f90026031c00481610166043414981230a26168c8ba807f06660ed41618c2704650b0e7af83cf073d0a4e00980290bfe168c24d80b30aee05841da80d7018e0a7c014904509960c7432d810303da15ec1618558821b004c01480f902c202cc06380090b160432059c029002603e42c586c2802703e40148013052640e4117857301650a4e10681d281f303e4106802901f2004c13c85b70b6a0fdc0e984b909360a4a009c0290c6617fc0e9801281f300a426581230f0d00ce3f98032800b124407c8005227d0d36171834c86a714942e885290b010d462af906f0fed04562e585cf0f85043e72a810f03922322063c115018e048c08ac1eb0ec6045428942bf83d640fa14dc4b1045d09865a082671609064e514835314a6064c51f810701622954130841506a9098608380b114aa190c4a8816d06a6294c1308a0b04b628541ab8a1f05362b5436c874506a229247e18a4d07ca0afa1abc2ab0bd50d567e18a4c86a7041c1a98950832728a4083895103260a54058826104b629545058a15053617ac50f419386aa29341a88a49020e25441f2819286ab041c4a885c114a60d4e1338a28825f04bc429435186a2466c4a843519452096c6e28a14869f27bc4418952869b108c8ca423184620eea0a2c08b028a1dec0f1434788fe1f1c26f40bf817e33a2187c3b102750b263278648841b150c164412d801a0c3a01bc47d006d019e033812c8087010c40440178246005a01ec03d04190cee2a083bc85fb041c3ea400b80160bf219ac1f7049d0cc618588cc8657107c198432983ee0932192c6a70c523d3a0e6c6411c3906a605889cb0052271c0d489a11e8e27140e68b6d0dae1d640148535138d073605889cb054e25220d4c4f5129102be2a184a109d61c040578513039a22d40d482ed1cf23e2c09d800f0bfe0a54083824b0cd625c41dc846b22da0c920d4c0d7015e00242508899039a13ac0d4829506521d5c083824b06490ca60e684a121ca144c0d4844d2052132c2d48e590162144a0d4c513015e048c23d40af8352041c0574325938e26fc4d0850d13890c3e00e806308590c0e3f88636860312542488e54846f162c11b42ff90ca27cc131897e844f089c1128d1e85f336c40248e1485eb05c400d42f3a14e21944bd826313dd0b7e0b8816b135507d63b7900705f100de2368477110d00ae01b81f5191e00ac66341138ca2044c14442d588b22014447855a85a3113c2dc42b78b3a102a03ac5710f420ad202dc0a900b601d2141c087008109e68e08f0c84e7160c2cb4245848a4242137c5131005000e07f85b1048209a436086c70d7e19c400181b284cb125411285b11fd622aa122c6e90ce60f1a11ac4b1018108be24c80c0845b41c44ff4229a3020f2a10cc03d10b100ee01d80391c85085623b846f0181081e768830e84072544478893d2362253a0f4c30f0181079e4fa89f883ab27bc5a080511271019620384050c5201948c8847280f701ec071853680c306240958060821b144c81c856510a9) (ReplayFast.packedGroup 6 0x141d882e305ce01d424d83af02463d1c009800b0086007c0148107024a04ac03086ff00ca12ec0f282970cb6118c786811d0042120c89185d50512008c078828c804701d41d78123061600a408387c7047e092c05e402180ea0794014865b08c63c34105849b0016010c00f810701c6097c161802c800b3d1c009830b001600a403a810709360c740138009006604c4092812b076a3b7c01180210aaa082c32d916d04b2212c00283cf09bd00ce0138009063a004c00580750936010c00f8709006601040148107093600dc0fa835e806f00247a3800b003e00a403a81070252109c28b80e306be3a941a0865b068d00ce0ac815f009601040678326804f004c00580750936010c00f8107004e1c247609135049a21bc19e8ea504bd009e0bc81e5063a3d1c009830b0016007c03a8107093606240988125016a021404083b51dbe0f4c1e882e10eb6243403382d50351002e00f8075020e074c01b80330026009c05a80b7010200fc18e800b10e60324119896a8017207c005804d0046049c07a403f83ca074c00f8075020e126c10a813908362502013c24b007e3d1c0198037020e025402389ed004e0c741ef89b6804f004c00f8075020e126c25880c105f6009c0d484f30112393a023c1d3006600fc023809500263d1c03a81070132058c16589088133074c0198047006e007c03a8107093602fc4f980cb0962030417d8027013206a2065c31d07be26ea023c02900ea126c065831d042a439c2728046819712c417b80c0817f158c3a083e31e8e26d44ef831d05f6009c1df809989e610547d2402783a6021c21e86090f72009c8e983a5025d0256019803f1e8e00a403a81070ac627a44828173012a01d4083802913de158c6e2898f0b261e7c39289b8812b27a44f78b7513b616442d9403f9e8e00cc01b806f005201d408385630026092c01f831d05de02544f489f113a2241431e80931f6a05cc766816f0cf610340d4870b06fe0dba04ac095139e240c37e8358812b0254483890911fa146c1a48eaf0eba050438887270f920df420690d10351025612389d513a61d0404a80899b2e383410e8088812b13d44a540899c4e32d44588d96807f00a403a81070936030425883df137226cc4db824711f500ce00f8075075e048c0e98037007e0f6404480330dfe0852044c3b123a601d40918099026d00de1878f4721d6074c0148075020e196c01b8013012a0364044821507b6139c18585eb1d4a1f1406580be811301d4014865b003e43ac01b80d910f6074c0a1826f01110366009880701d1025603a8107093641645698354811300a403a810709621c8c43883df063a082c4da884905b900de474802921d601d4083803707be0c74137811e806f37140148075020e126c17784b101820bdc01b401f8222007c03a810709360224082825881133d1c044810702220c7417183af07620c2c0148075093611dc19b81ad01b2092c0588095047e02f60d48117034602f208bc9ed139e278420089e881b311dc00f83390be1025600f85e50d76179c12f81b704960b2404a82f9022e0c7c19080d9122104467a380750052043432d811082730c0c8028802823f1a044054111805201d408682790416022400e801f001a126c87388a9002647040608215020e07a408f8111136a045444b888703ee053c02182db040d04562f286bb0f56179c28d917319d6058416581750fd904460838089003e01d45068139093608541d783d6811301d424d84b10112041c00f8337091204162ab88870209022603a802905de005408381551b8a02240f28f470bca179c0db85310d75022603a8029002a05546e282ef020e00de2f284610bce146c04983831d5e1c2c35d87550a7218ec787403380660034009806700ea041c24d80370112225c443814f008641641d882e30bd6117c4da8350811300cc0068037068a00a403a81071f0e022201bc49b05da044412c4033805201d4083849b006e00cc1a28115076200fc20d8f1b01131fcc0f6838d1e7e022208ac033006e0ebc0098067005207b479f83b106ea0d0c2018cc48067126c01984890223155c4438075020e04162bc896a806700dc03a83af002600a408384bb095a21c47ef83b104160c8c19f8f1b136a46bc0194037805201d4083849b07be0c7406090e704f212bc0f687ab006e249446040678052064c03a81070ac603a40cf8067192220ac4a088290222079c0f28889071a1d048b989531456292c30b851b21e6037c1e5810514890446325851d0a723ce46754105852a0bbc2f5860e80cf01d4083882b00ea041c4a0806710a2093a033c10700ea250408280e903ee0a2c0338cf51e1e187c3b486a707620cc44258ef4820b01d4083894101fb117422f861f225103a60148075020e126c07480fd03ca20ac4a090b30542078c2b381510e2503f601481ed01d201d4083882b12821fa40fc80fd1262187c1298769103e44d207ecf31159e187c3b483b10662202a074c10700ea324401481930ac603a403780fd03ca224441488890c960a143a08a4481fb03a40838075192200a40c981ed0152079c414851d010a216c7278d93196636d467584ef01fa2702074c10700ea324407481d11c9e34146c98dd5034a03ae105882a81d300a40838075093603a449991351282426c021824c81d332441258202817b)))) (q (q (ReplayFast.packedGroup 6 0x92c4f78fdb0b62364a01fc10703d6179c01b803f03d6458c06085e3095e057c89a80ed0f8100fe0f5819300ca001c01f810705e6082c0f2830b000a01ec0408c93037a40bc64e806d195d020600382f11a9e36641228d9280f702a44754065806e07ac08385e7018e07ac8b181f1101e178a01bc1eb0326079423a8107093a1264261809500ca179c01b8cc5016a020403d4037852a01b446c8373006d025610a8138809f013c0524089818e2e9203cc49701a501de11e8239055608c203ac8e51c9d01ae6828cbd01f632f40028d0b1992165c34e8689117a0002034c5430a25019e033842b023601a47ce90890736053c31381211e8a18e47ca40698fb210ac4c88f47136a01a442182e907420ccc00484b9091101a6199810d2349019e215832d064e0c92031c11b03c21c840a78f44809f041c02780b11069013e03280611dea18d4031804f0eea019c8768aea80cf019403080670c6a1dd4027826721da265a033c63500ca147458389bb02da02c432f883480c701840278627020e0cd4031406580524462031c635057a3bd42dd8029009e0194031806704c2099c28e864515d606843ba88350b8e2c047b286cb04ee16446e28afe80cf2c1c5a08a6704fe2bca032c99f137209fc4cb406381621eda030c1d1004a013c10a806100ca018c12e406581ca3d5474b83290c5e06d40f14061809e074401280611cb20972031c04f03a2018403181d100d2085424e8887124a07ea031c04f000a07e48598dc507510186027802d00c242cc6e2801500c618bc310862910f20a84129848b02ae053c0ee90dd000a12740328ed902f5019677a804f047e03140e08607060e00c403287df033240643524063809e00340fc842d025a01ac0bd406183f203947aa817d0c5e018400684a9085901867aa862f01ca0ca43868215036900960318025005b013c72c80a4804b013c6e28453005207940308249136a3bd4058806511a20d5c8b6802511a600b46208afc80cb0a542f587b680c7013c72c863480c339640274059854e09c2029c43f1dd1013e08387aa809705c435a8f2b0ef901260fc87a9151d011e08685430a260dac1b384a1208a45640598239212a04ea021c1c70bbe0d7201fc2d7004d00de0838ea5006e00140d48149003e03fc0548e3b1b263414727891f00ed00de499817f22961a3c00289210e3e059c003403582320a62019c9ed21e626ba016cef509ea1f32013c0050215008e2ce80051fa1007e0118c7e80231a5c4bf4007800e37246bd80051c52007c2d582250052004424c8035208900460088de71af6007c2d580051c5211a469a4011800e3724002801f0052389c0088d7b039233c40e38df910fa009c71482250b5612541409009005a3882013c43900c60b3c6e282b7078a03b426583310506121a008ce271af6007c0028e29044a00440c8869b0ea6188c2ef85dd1bf204c471240118052064c71380051c5235ec112801f0b5633c401580270bbe176c2ec8df91a7e00147148d7b044a3a3c34a86eb000e372461b854d0a92379c00882810a3633d45c08e18804f389c0028e291af608946788e8f0d361d4c311801f803e0014714802708ee12c401b4027804e11bc01981d1194a36c40228d7b000a38a44558e230d2a1a840cd846704c900ce00f8e27000a38a40038dc91af630dc03690051c320dcc7528cf109a2140427f81c90bb227dc0198a40806f36c46528d7b11561a643a686950d42389c0038dc91c2a02ac0a98c0b03a201b486390051c32200c6fc86ab09a23b1a013cd7b194a001471480c1061636c402290311c45007e6bd80051c5212540038dc909ba150c24c91a50a2208942eb843b1b62007c0e88ca51156011434a869b0d421d4c0cd84670ad5001e6bd80071c4e009c6fc80050a8638a424a8225007200dc117830b1b6232941078fd8806f001c71380271bf2150c01b8039895e12b42269038806f001c7138d7b000a38a465288ab0d361b1434e8671005e16ac11284950932150c0cf8e230ba2132c07f884d04d238546d88241008a379c029818d01520fe403e810311220c12016c2731a69009e01680051af6087401380358bae38a46bd8ca5105e22aa013cd7b037200147148495000e389c2a187cb0d3a19dc34a86a9186e064c01a8e190ba63a74678802b004d00d6770818704ea00ce28e8032805b35ec0028e29000e389c0dc802d19e2150c289836d1c4a178401a803714ad00d614a8d7b043a38a42f08523141d00b60168d7b000a38a429f869d0cee016401a81b9000e389c289834500f100b600385431c4d001e01684d31af606f42488d350072088c14981970d2a1aa40d380070cd100b66bd81bd092209b401f8005005a3884804823f1af638a469a86dd0d361b141128043052609a2021c23f1af638a469a86dd0d2a1a842d88ca5052600a46d881931552012425383150b9100b66bd8e29005a34d201fcd7b037a379c69a8293042d00de2d88e22806716b42d78010805b0a4c3a34027868a412a011cc93039232d2010c10709c206a200fce2d06e1004e2a190448017139c1ff4005821a002c03a849b008600a4083800522c6085406090e704f2083444384af09623d1c10582ab0cb60c8c1038f95136a0452002c0750936002c021801f000a004c09183af05ce0ec484083271022013c00482ba8027) (q (ReplayFast.packedGroup 6 0x8f2057c03d0a0a003c28580c90a8602ac0628413054214ac057827d045d02be01e85430156142c150803d05c6000c1ce800e80d317d42f6841301c5003e0078002808f0b4c210400f8a8602ac057806903a2082c007803d068a03042c2919d008e001c0b38d851a9e324c0808d98808f16141b39117008d030601c838909b64692057c4cb00d302bc0028068815f00e42a19039045d01a62a180392072159432d803d00d202bc82380c103f216a42bd84a10075030614f842d05ca0a0a057c543007240e42b28499083901a62a180392072159432d83570b5212642bd4039807a10ec01c80139dd202c2007c00f002600140344013807a004c01cc2b10005003e01e8543001e00e41fd80d100270ccc8d2400f800a08f4001c00f000a00f41a280130616011c00140698a86032a024c005001e084a009c0130536003c01e8047068a00141ef80038426001c8178d671b26366464980031a9d004e24c80050972012404184db007a004c2a184290ba20384822800f01aa02ac84a81db0712028c02384b30cc901262a18005085200f42e880e10ac9004e2a18005085200f42e880e10aca126400284b9010600f42a184290ba20384822800f0ea2035474b8256801f004c007820508e211fc23c911f0a8601242e880c0809300f4009800f040a11e488f813d0a86159421d8f5d045d003e0078049015e0d148c58068815f004c09e8069015e0d9c00283b680d3001489240498996004c024803d0a860b8c43187d2809300f4009813d0f2d004e00980051cb2150c6e280ab007a032c0588ebf00920e0425082e521de10b2009c0e700d23e2c00940e7802601de21780fc802701dc002801280ef00f41b2836d06d6371400283b2802700f42a180e70972174424c80d10182004c03b82cf02be0352073c03d0a86039c26e80f504020a0437d87e281eb039c26e803d0a8612641fd85e30fc610ec6f140e78a8601dc72c8dc5136a0fec1d14077827a00f421e83b680c7039c8bc403d821a01a201dc43d00ed008610c803d0075006600c80208013002403140f18032167a076c009057503a6004866c81cb00241a940e3801207f2070c0090225036600485cc80bf006402f40d58032040a03ec01900f9034e00c81d48187002406140178032005a068c0091059033e00c838c819b002444340cb80321682064c00909c9031e00480e0818b002421840c180120fe205fc009154902f600c916c8173006423040b780121eca05ac0090e4102ce0048784815700640f640a980322412052c0191239028600c8914813b006448b40998032246204bc0191215025600c88f0811300644914085803223da041c0090911020600c892e80f7006447e407580322422039c019126d01b600c88fa80cf00644814065803223fa02dc019120d010e00c893a8083006449c4037803223e2015c019124d009e00c890080130064004401b8052043400d402195860abc00b860c80373d1c59d801b16722d0c2088b05146a0a9c7c0401b9e8e2c1400d802116860a9c0c9402180360a5421285c7072e2d0413387cf1371006e00d810d1685006e00d8b3b04e20284594401b80362cec0b9864f15aa1b6433f90f3165e3ed4037810d168609c40338b28803724a400cc24b000a19ac0108107016200dc0bc80b9012e24cc00c802b03d601ac0f28005000e009c14a801b00820aac0d781350a8a08e402180bb019a1a2c06886e90d0a1a1c16386750d3603545db855d101a016a01bc10704421eb200dc1790172022c760806b000e00dc083896d12ae25cc326801b05f21b3c18f834b086e06a2013c107037e08f449f4021800a006408380a90cd602c401082bf1b2e36e465a802711ad00661258019008700143358042803318b412580a900ca088c002806d00d600640c7869d0d120b34039401984960194002822303ca01b40358037020e07240dd81bf038a14d43aa86b70d92006411c81ef00ea25747c7813f04f60aac4ad4075806e14d43aa86b70a3a075c0459126803325b44ab80190a3a05040eb406d84460224180821f07310196002866b1926092c0548d4f05d640d2021c0a9190e34646908d45008a0592010c10701620214010403783d6064c01b81070086303c03280c70476130403681bf226a19e414a85e301fe149c4d58f81081a2042036c043006e07ac00285d100ca031c08380890ba6027412589b9072246748bf82be80cb07ac0c980650606067c0f281bf016a06ac01b8c0f000a1e34125810703d626ac4b289e913a21ffc4f84065806e010c60781eb020e0a540328005085201b44dc89ab13d247241f08f8116da276c20686d90b360a1c8bf90fc80db00dc0f5800508520a54607810700da0fbc1f48b1b16e23714571406d960a2cec0b68f8116da0f9420686d9166645dc3a2859b050e2d0c7df8b3880cb132c01b4043808607ac0c98037181e219c6c9876d1baa031c04481b911a6001c70486bd0262001471d8e4d123e2382021c00503ca019480284cf1fee09b411d8e511b2632cc7278225005e010c4558db51c121a5402282810d421afc0c28df080cb07ac0c9823b00ea01aa01fc7e1196900de032803703d6064c08385e7007e01b40408cc5031644d403d408183d639e48b1808300f7085444b406d861600fc0f5810705e601940c980050636017400f88e31b66) (ReplayFast.packedGroup 6 0x4e00884f708a6003c035838900be32d40038d971a8601e47274011868a02c4411895509e600240b981cd0e7e1c1c1ad831f0cae24f41c4828f129500260048025021a025408280750026000c1548f4700ce003c0548037058a143436c807b0e8a0d3400881a8804b00940588074804b175c01281050129009601385bd1e8e019c2088f4700ce004c0018037019e0a944be4009806e02c403a8f4700da019c0098003054a098c87982711f02016c1f081a9082201940048026802702a40098037012a009403a8105054e00c42dd85bd0b7e009c042872f055601ec28691a100cd00c601b8095004a01d4153810500fa004c054803100ce033c28681b100f6104479d802680633e1c00940258026162c01c40139e8e02540d48067004a0ac40098074804b003c012910d00e900960d48067012a004e02c8036802302a403380cf0fb9000e7a38003002610340088107116e24fc04c800f004a283c10d84151406002450283e521e627ec14a82990b3a1da412980c31bc5004e04c8011020e24fc0098097116e27ec2ce8253029e1da479280b1053200d414a800f026601bc0618c7101e21a32012c57d0339004e0808011813203640088003002603cc133809b01460314153827121e63e0405780e70822002405040138022041c0664011802202c400880d900a5004600980e50132036487f801101b600940bb8031008e0f842fc8ab2808f0294023808b1dd201a43de4031a1fe029403781cb038604ec782840d085629fc78886ef1575009606d80a50c9625fc7bc83ef039643cc001401181ca004c87f84f709e2036404c800f061610f4171802506f23d4c003806f05b21b7c0188ee9013225fc00883f1016e026a018c845108202948bc814d008e1d0c52e808d011e19f419580ad017600c432e4025802643fc072843d01b22aac07c80e5014a024c00990ff087a036404c800f1f6a011c33d870b1dd23c844bf8011063e0fc40c180870135004e06c8109081a3ba404c80e50026029403f817318822aac85a8617029a29744bf80250ed62acc06f822880ff004c072897f02120094206809901b2003c1f880110136166c03f859b00122ac41cd82870226378c87884e280ff0374171807f06f1004e06c8109081a004a012c0d9013203a40518115013a03240a680248193032404d41158146026c1f685350eba1d142ca800281d3042407280e9081a026432580d9014a3ba44bf80f91ef1042607280991f4a043405240e589ea03640078e0d054e000a064c5ab0191036614a809900062db436c874501b2043415980e51f02041c04d809907e2213c8cc897681cb165404c40d9820e02c426582b3052a02640018b6d0db21d1403e90f31f0203640848751059e0a040af80e503c5042620680990006193c12b825508b6166c1438fee803310fc00c40c98212466c30d40998006032404c810d15820f9c5044113873607840ab8404816f1dfc25f80b682231a444198ae881eb224403e40ed81ea099c076410580ea13d4054410381d213d400d40e981d23d1c59f40e9820e26f407481811b8a0faa074ca39020e114c46883eb22be0d5c24740878b3601fe043807f01d100a6014834e820300a40c940ff80520b7a07ec02905e503d6014888481a700a406940db8052036a078c0290d5d03be01491c081db00a42b640e7805221aa071c0290bcd02f601480bc815300a405440e18052259206bc02916cd035601489d081a300a44f440cd805225ea065c029164103260148abc818f00a44ed404180520102062c0291589030601489e2817f00a44d540af80522a8a055c02913e1029e0148b7c814300a455b40838bd2089c6cf406381de14da005c30503c5000e0018029151a043454880a701063f0c545800b150613cc20a8e528017020c7e18a8b021a2a44050810712da05ac0058029151a146c05582b900122a1c1f28063217d02ae0418fc31516043454880a1020e25b40b5800b00522a3428d864713fd020e005837b0052026c04180ab1f0e02ba055c0a70106041c4b6800b00522a340508f0f0c3a2c7c843831f017e1c3c79040a780160dec014843d084e02ba041c029151a002c28d810d1522041c4b68a8b2142018e3a187590459002e00584cb020e0284540896d00a200a4546810d152218fc04186f90eb220ec7e18a8b07de3de403185350632023427684f30709020e0508a8100522a340868a910c7e1d0c8588fc31515002e54280a10136002c5408083020e25b44b580511b8a2a1c8c083f321821bdc18b4083813600a454680a114b21e04060400b80522a14083896b0156029c1c490bb017a002c261808303fe0332060c10712d902fe1c7839b07922a1a059c19f112102be54180a1151a2a2454289470e161d540578943152102be0508a89151a2a0c54289470e161cf48368f8b1515028e2be8168807300e48d9409f8072455a00cc03900310126105804880d3031c093403b81ae003e0348003001e00f42a1809f055604645b982910942127c01d409f8a8602ac01e843d007a01a404f8543208a12843ed409f80d20a7c0078dc5000600f40f1815902a204d4318836b010e027c051815f017e08c407640698006003c01e85430a0a142c0648dc500d2187431480b30be608dc304821101e101a605785430bf6000c01e8505001e142c06480ab00d2))) (q (q (ReplayFast.packedGroup 5 0x42c0108caf1b3a00ec0ca869b0ea6059c6558ca9190a119407d84f50025009600c80170076009400284b900560764001805d005e1b3464a8ca708aa059a017c03b007d00ae012803b048500a600c810d1d7d009601280050061009608680050032082c14a802500ba35e2012c03b0c4a39ac07b8009002600cc27a83e71b36395c24a826a803300140134017820e0004017801700320094028802b054e010a012c9ad054e27ca00cc03b004a000401780d3002e00a47064017802e000401780d3003202f401c40198076266c21f80510032022200bc025002e027a017c025194200ec65a81c719250096058802f004a0a5401d8cb5008a011c02080cb0096029a023c4f5164a459c021404581ae13d45b4402580fa000414a802501a63cfc01cc03900560024040816d1e66146c36c85330e8a00a44a68f8b00e500e602889ad22ce274a017c07d004a3cfa014c4f50052014402140258072048c03e8215005e08540028001007625ac05c802500a200fc8e5906e807301f410a802f0246000401d80b9004a014400f402f9b8a14b47f980151782140a012c0b901c625ac14a807d007626b400881711f1e0f9c8b38029004a17941568f2511221034128401b80763312000cf47021a040c002803b1caa043408180050076020c01c8495003632241cc869d0d12156c000401b892a01f40e8803b11561a5434e86a10ce2006c69180f7061a409200dc02f0036011402a8fd9033206cc0cd825b094e45cc58140398076020c64b8d5100ae347a01bc24b002100d611c82130005004600881a8806319ac0014027845608f40014017802e2b0a009c1011e8e004c060800901a205cc05880ab1f7e1d2436d86b5017d006614a829d1cb6000a009c013017e04040088f4703520064004811b01a2193c00782c50db21d147a98709016a006c11a80c680273d1c06880bf0c9e040403e8011035200240378f3b01aa024c7b480b1054e02aa008c0110026006605880aa80270024008801301a205cc0808071039a105427c816f0e7e0244049870701c2056c06a4013802204047c580ab09f20024038807d01fe02fc45182a70db21b4c33f86b11f92073c05980d480230044009802700323d1c00489a907ce27b2013c0b10022004c018807d09ae00d40048f47004d00d632284f7001226bc4ce81711f1245a429986d10c2a14643648144806300440188035016227b201ac01100623f0c0124031802200c47a389ea80633f0c00480110026009e1f389a8804b27cc7c589ea802700447a3894e802300240088071068a02c44aa882309e63e92008c07d0022004c27b80091572268c02c80b113a9) (ReplayFast.packedGroup 4 0x1e00480010022008c0034009800200440048007800e0cba004c00d10320022015c20b05fd00a610580fc804f14b403e400383f2000a012d0b30005001e0038d9c804307dc001401f800e360a00ec0071aa1006e0038c968033001c6cd4017800e367a009c0e300262502004cd93000f00a40088005004e001400480170032042c010820b032a1a743738ff5000d002618581070496002200cc00f114a00f200bc5e90005005600089408023004408382e3006d00461258005004e00d40838009852a000403e800901ea2f5c1c44009820225140049167129500362658dc5059e01347f94001800201f2005c0ed0021000600b800100760014005810f0b623d8a005c019000216ac10a800501de005c005803505022f5c0da800d002a00741048dc5066200ec24288ec802f006400085ab042a001400b906f050200d200bc005003e2244005801703c605640a8868f07bd005e44880190016077c1ef8c0100c614b2009c4f50221002e00085ab00c200b2000c0011f86005a000c10700fa005c00080050972174400980f50036002c1ef801f8cd601740014013800a006401d801f00522f5c009805d049612140084013804a00040098313000d00a60028034803f000c0148212802700ec00f8025000a0064000803b03b200d40018bd700ba)) (q (ReplayFast.packedGroup 2 0x1c0754009816200ac41240038006003401d8f8b001200440028015002601dc0054003800a00440068009128237140128003075100360078009000a02c40088015001a004a00ac01d0032006c00f8245002d00360088dc5004a000c42340098996001c0278015002208541ef8dc5028e3fcc01380211e45) (ReplayFast.packedGroup 0 0x8380030022001400084cb01d60124014801509ea0022000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22669 : (runProg 6 (evenMask 217) (s22669,get4 s22669 0) p22669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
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
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h28 h40 h74 h78 h82 h84 h86 h88 h92 h96 h104 h106 h108 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22669 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4306 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1282,(R Z5330 u86 86),Z1282,Z1282⟩,⟨Z2319,Z6298,Z2319,Z2319⟩,⟨Z3222,Z7697,Z3222,Z3222⟩⟩,⟨⟨(R u78 Z284 78),(R Z4530 u96 96),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1478,(R Z5532 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2535 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3399⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u92 92),Z4746,(R (R (R Z612 u68 68) u74 74) u92 92),(R (R (R Z612 u68 68) u74 74) u92 92)⟩,⟨Z1812,(R Z5712 u96 96),Z1812,Z1812⟩,⟨Z2778,Z7012,Z2778,Z2778⟩,Z3665⟩,⟨⟨Z811,(R Z4980 u96 96),Z811,Z811⟩,⟨(R Z2001 u40 40),(R Z5954 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3005 106),(R Z7253 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4366,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1301 28),(R Z5362 u86 86),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u78 Z2378 78),(R Z6432 u108 108),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3250 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4576,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1509,Z5555,Z1509,Z1509⟩,⟨(R u113 Z2573 113),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3498⟩,⟨⟨(R u79 Z659 79),Z4836,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1873,(R Z5750 u96 96),Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7061 u40 40) u74 74) u83 83) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩,⟨⟨Z1025,(R Z5003 u96 96),Z1025,Z1025⟩,⟨(R u106 Z2115 106),Z6050,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R Z7294 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4026⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z4417,(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨(R u28 Z1343 28),(R Z5388 u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u78 Z2394 78),(R Z6550 u108 108),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u63 Z3267 63),Z7806,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4630,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5583,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6902 u82 82),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,Z3581⟩,⟨⟨(R u15 Z728 15),(R Z4939 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1922,Z5786,Z1922,Z1922⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3760⟩,⟨⟨Z1085,Z5023,Z1085,Z1085⟩,⟨Z2191,(R Z6130 u74 74),Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R (R Z7437 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4472 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 Z1406 28),Z5441,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2504 u104 104),(R (R Z6639 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3320⟩,⟨⟨(R u79 Z539 79),Z4710,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1737 u42 42),Z5630,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2739 113),Z6962,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3633⟩,⟨⟨(R u79 Z752 79),Z4958,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1957,Z5816,Z1957,Z1957⟩,⟨(R u113 Z2958 113),(R Z7217 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩,⟨⟨Z1171,Z5047,Z1171,Z1171⟩,⟨Z2247,(R Z6184 u82 82),Z2247,Z2247⟩,⟨Z3196,(R (R Z7581 u40 40) u104 104),Z3196,Z3196⟩,(R Z4258 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1287,(R Z5336 u86 86),Z1287,Z1287⟩,⟨Z2345,Z6328,Z2345,Z2345⟩,⟨Z3226,(R (R (R Z7713 u40 40) u104 104) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R Z296 u86 86),(R Z4538 u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1491,(R Z5537 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R (R Z6746 u68 68) u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3418⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4750,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1817,(R Z5716 u96 96),Z1817,Z1817⟩,⟨Z2793,(R (R Z7020 u40 40) u104 104),Z2793,Z2793⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4985,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),(R Z5992 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3009,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3009,Z3009⟩,Z3971⟩⟩,⟨⟨⟨Z35,Z4384,Z35,Z35⟩,⟨Z1305,(R (R Z5370 u86 86) u96 96),Z1305,Z1305⟩,⟨Z2382,Z6448,Z2382,Z2382⟩,⟨(R u127 Z3254 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z353,Z4590,Z353,Z353⟩,⟨Z1518,Z5564,Z1518,Z1518⟩,⟨(R u49 Z2609 49),(R Z6846 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3517⟩,⟨⟨(R u78 Z707 78),Z4865,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1896,Z5758,Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R Z7098 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3729⟩,⟨⟨Z1063,(R Z5008 u96 96),Z1063,Z1063⟩,⟨Z2135,(R (R Z6076 u40 40) u104 104),Z2135,Z2135⟩,⟨Z3068,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3068,Z3068⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4426 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1356,(R Z5405 u86 86),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6575 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7821 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4644,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5598 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u84 Z2692 84) 116),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,Z3589⟩,⟨⟨(R u15 Z739 15),(R Z4943 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1930,Z5803,Z1930,Z1930⟩,⟨(R u49 Z2914 49),(R Z7168 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3764⟩,⟨⟨Z1095,Z5027,Z1095,Z1095⟩,⟨Z2212,(R Z6140 u74 74),Z2212,Z2212⟩,⟨(R u127 Z3154 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4482,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z5510 u96 96),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u49 Z2518 49),(R (R Z6648 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3327⟩,⟨⟨(R u79 Z550 79),Z4720,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1755 106),Z5652,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2750,(R Z6987 u108 108),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R u79 Z757 79),Z4965,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1968,Z5837,Z1968,Z1968⟩,⟨(R Z2989 u42 42),(R Z7221 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3854⟩,⟨⟨(R u88 Z1218 88),Z5051,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2251,(R Z6204 u82 82),Z2251,Z2251⟩,⟨Z3200,Z7591,Z3200,Z3200⟩,(R (R Z4270 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4330,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1291 28),(R (R Z5341 u86 86) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2351,Z6408,Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R Z7725 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4546 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1497,(R Z5541 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2548 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3465⟩,⟨⟨(R u15 Z632 15),(R Z4797 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1827,(R Z5723 u96 96),Z1827,Z1827⟩,⟨(R Z2802 u86 86),Z7032,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3686⟩,⟨⟨(R Z886 u20 20),Z4989,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2096,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4402,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,(R Z5376 u86 86),Z1321,Z1321⟩,⟨(R u106 Z2386 106),(R (R Z6508 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3258 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4608,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u78 Z1545 78),Z5575,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6858 u68 68) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3528⟩,⟨⟨(R u78 Z717 78),Z4890,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1901,Z5775,Z1901,Z1901⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z7128 u74 74),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3742⟩,⟨⟨(R Z1071 u86 86),Z5012,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2179 106),Z6098,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u28 Z3087 28),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩,Z4062⟩⟩,⟨⟨⟨Z159,Z4438,Z159,Z159⟩,⟨(R Z1390 u92 92),(R Z5414 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6603 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z480 u14 14),Z4680,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6916 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3614⟩,⟨⟨(R u79 Z744 79),(R Z4949 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1934,Z5808,Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R (R Z7186 u82 82) u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩,⟨⟨Z1129,Z5033,Z1129,Z1129⟩,⟨Z2230,(R Z6148 u74 74),Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z7459,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4106⟩⟩,⟨⟨⟨Z263,Z4508,Z263,Z263⟩,⟨Z1453,Z5519,Z1453,Z1453⟩,⟨(R u113 Z2527 113),Z6668,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨(R u79 Z557 79),(R Z4735 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1770,(R Z5662 u96 96),Z1770,Z1770⟩,⟨Z2766,(R (R Z6994 u40 40) u104 104),Z2766,Z2766⟩,Z3647⟩,⟨⟨(R u15 Z766 15),Z4970,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),Z5857,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u106 Z2994 106),(R (R Z7243 u82 82) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3868⟩,⟨⟨Z1236,Z5055,Z1236,Z1236⟩,⟨Z2261,(R Z6212 u82 82),Z2261,Z2261⟩,⟨Z3211,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3211,Z3211⟩,(R Z4278 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4350,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1297,(R (R Z5352 u86 86) u96 96),Z1297,Z1297⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z6423 u40 40) u104 104),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u63 Z3244 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4556,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1502,Z5549,Z1502,Z1502⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6763 u68 68) u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3491⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4822,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5741 u96 96),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2806,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z2806,Z2806⟩,Z3703⟩,⟨⟨(R Z938 u20 20),Z4998,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2108 u42 42),(R Z6028 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4410,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u92 92),(R Z5381 u86 86),(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,⟨(R u78 Z2390 78),(R (R Z6542 u40 40) u104 104),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3263 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4618,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5579,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R Z6876 u68 68) u108 108),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3538⟩,⟨⟨(R u78 Z721 78),Z4901,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1917,Z5780,Z1917,Z1917⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z7133 u74 74),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,Z3749⟩,⟨⟨Z1081,Z5018,Z1081,Z1081⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6118 u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R (R Z7381 u40 40) u83 83) u104 104),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4462,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1398 28),(R Z5420 u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2478 u40 40),(R (R Z6632 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4694,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨(R Z1733 u42 42),Z5615,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2731 113),(R Z6941 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨(R u79 Z748 79),Z4953,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,Z5812,Z1944,Z1944⟩,⟨(R u113 Z2952 113),(R (R Z7197 u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3829⟩,⟨⟨(R Z1154 u24 24),Z5043,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2237 u108 108),(R Z6166 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3182,(R (R Z7472 u40 40) u104 104),Z3182,Z3182⟩,Z4116⟩⟩,⟨⟨⟨(R Z272 u14 14),(R Z4518 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1465,Z5527,Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6712,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨Z580,(R Z4740 u96 96),Z580,Z580⟩,⟨Z1797,Z5679,Z1797,Z1797⟩,⟨Z2773,Z7001,Z2773,Z2773⟩,Z3656⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4975,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1976 u104 104),Z5869,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u106 Z3001 106),(R Z7249 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3878⟩,⟨⟨Z1264,(R Z5325 u86 86),Z1264,Z1264⟩,⟨Z2300,(R Z6256 u83 83),Z2300,Z2300⟩,⟨Z3217,(R (R Z7690 u40 40) u104 104),Z3217,Z3217⟩,(R Z4294 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4308 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1283,(R Z5331 u86 86),Z1283,Z1283⟩,⟨Z2342,Z6310,Z2342,Z2342⟩,⟨Z3223,(R (R Z7698 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨Z286,(R Z4532 u96 96),Z286,Z286⟩,⟨Z1479,(R Z5533 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2536 113),(R (R (R Z6731 u68 68) u74 74) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3412⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z4747,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨Z1813,(R Z5713 u96 96),Z1813,Z1813⟩,⟨Z2781,Z7014,Z2781,Z2781⟩,Z3666⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4981,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5960 u68 68) u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3006,(R Z7255 u82 82),Z3006,Z3006⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4374,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z1302 28),(R (R Z5363 u86 86) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u106 Z2379 106),Z6434,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3251 127),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4578,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1511,Z5556,Z1511,Z1511⟩,⟨(R u113 Z2575 113),(R Z6837 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3500⟩,⟨⟨(R u79 Z660 79),Z4847,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1892,(R Z5751 u96 96),Z1892,Z1892⟩,⟨(R u127 Z2846 127),(R (R Z7066 u74 74) u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3721⟩,⟨⟨Z1031,(R Z5004 u96 96),Z1031,Z1031⟩,⟨(R u106 Z2116 106),Z6062,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R Z7296 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4030⟩⟩,⟨⟨⟨Z88,Z4418,Z88,Z88⟩,⟨(R u28 Z1344 28),(R Z5389 u86 86),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6552 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z7813,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4634,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5584,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6904 u82 82),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,Z3582⟩,⟨⟨(R u15 Z730 15),(R Z4940 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,Z5787,Z1923,Z1923⟩,⟨(R u116 (R u88 Z2898 88) 116),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z3761⟩,⟨⟨Z1086,Z5024,Z1086,Z1086⟩,⟨Z2192,(R Z6132 u74 74),Z2192,Z2192⟩,⟨(R u127 Z3151 127),(R Z7439 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4474,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1407 28),(R Z5454 u96 96),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6640 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3324⟩,⟨⟨(R u79 Z543 79),Z4714,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u106 Z1749 106),Z5647,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2743 113),Z6983,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩,⟨⟨(R u79 Z753 79),Z4962,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1958,Z5829,Z1958,Z1958⟩,⟨Z2965,(R Z7218 u82 82),Z2965,Z2965⟩,Z3847⟩,⟨⟨(R Z1181 u83 83),Z5048,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2248,(R Z6192 u82 82),Z2248,Z2248⟩,⟨Z3197,Z7587,Z3197,Z3197⟩,(R Z4260 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1288,(R Z5337 u86 86),Z1288,Z1288⟩,⟨Z2347,Z6334,Z2347,Z2347⟩,⟨Z3227,(R (R Z7714 u40 40) u104 104),Z3227,Z3227⟩⟩,⟨⟨Z300,(R Z4540 u96 96),Z300,Z300⟩,⟨Z1494,(R Z5538 u96 96),Z1494,Z1494⟩,⟨Z2541,(R (R Z6749 u68 68) u82 82),Z2541,Z2541⟩,Z3420⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u92 92) u108 108),(R Z4785 u86 86),(R (R (R (R Z617 u68 68) u74 74) u92 92) u108 108),(R (R (R (R Z617 u68 68) u74 74) u92 92) u108 108)⟩,⟨Z1818,(R Z5720 u96 96),Z1818,Z1818⟩,⟨Z2796,(R (R Z7021 u40 40) u104 104),Z2796,Z2796⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4986,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5996 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3010 106),(R Z7266 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4386,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1306,(R (R Z5371 u86 86) u96 96),Z1306,Z1306⟩,⟨(R u78 Z2383 78),Z6494,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u127 Z3255 127),Z7757,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4592,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u78 Z1532 78),Z5565,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u49 Z2610 49),(R Z6847 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3519⟩,⟨⟨(R u78 Z711 78),Z4878,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1897,Z5759,Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3733⟩,⟨⟨Z1064,(R Z5009 u96 96),Z1064,Z1064⟩,⟨(R u106 Z2167 106),Z6078,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3071,(R Z7344 u83 83),Z3071,Z3071⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4428 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1361,(R Z5406 u86 86),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6576 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7822 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4646,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5599 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6911 u82 82),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,Z3591⟩,⟨⟨(R u15 Z741 15),(R Z4944 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1931,Z5805,Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R (R Z7173 u82 82) u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩,⟨⟨Z1096,Z5028,Z1096,Z1096⟩,⟨Z2214,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2214,Z2214⟩,⟨(R u127 Z3162 127),Z7447,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4494,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5511,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u49 Z2524 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R u79 Z551 79),Z4726,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1756 106),(R Z5653 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2753,Z6990,Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u15 Z763 15),Z4966,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1969,Z5853,Z1969,Z1969⟩,⟨(R Z2990 u42 42),(R Z7226 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3860⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),Z5052,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2252,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2252,Z2252⟩,⟨Z3201,Z7597,Z3201,Z3201⟩,(R (R Z4272 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4334,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1292 28),(R Z5342 u86 86),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2356,Z6410,Z2356,Z2356⟩,⟨(R u63 Z3235 63),Z7733,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4548 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1499,Z5545,Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3467⟩,⟨⟨(R u15 Z634 15),Z4813,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1833,(R Z5724 u96 96),Z1833,Z1833⟩,⟨(R Z2803 u86 86),(R (R Z7040 u74 74) u82 82),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3688⟩,⟨⟨(R Z887 u20 20),Z4990,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2104 u42 42),(R Z6006 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4404,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u92 92),(R Z5378 u86 86),(R (R (R Z1335 u74 74) u82 82) u92 92),(R (R (R Z1335 u74 74) u82 82) u92 92)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6512,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u127 Z3259 127),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4610,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5576,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3531⟩,⟨⟨(R u78 (R Z718 u74 74) 78),Z4892,(R u78 (R Z718 u74 74) 78),(R u78 (R Z718 u74 74) 78)⟩,⟨Z1905,Z5776,Z1905,Z1905⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7129 u74 74),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3745⟩,⟨⟨(R Z1072 u86 86),Z5013,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6104 u74 74) u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3092 u52 52),(R (R (R Z7363 u40 40) u83 83) u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩,Z4064⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4448,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5415 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2454,(R (R Z6604 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4682,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5605 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6935,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3615⟩,⟨⟨(R u79 Z745 79),(R Z4950 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1941,Z5809,Z1941,Z1941⟩,⟨(R u113 Z2943 113),(R Z7191 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩,⟨⟨Z1142,Z5034,Z1142,Z1142⟩,⟨Z2231,(R (R Z6152 u74 74) u108 108),Z2231,Z2231⟩,⟨(R u127 Z3166 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4108⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4510,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1454,(R Z5521 u96 96),Z1454,Z1454⟩,⟨(R u113 Z2528 113),Z6670,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3359⟩,⟨⟨Z565,Z4737,Z565,Z565⟩,⟨Z1787,Z5670,Z1787,Z1787⟩,⟨Z2767,Z6995,Z2767,Z2767⟩,Z3649⟩,⟨⟨(R u15 Z767 15),Z4971,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1973 u104 104),Z5858,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2995,(R Z7246 u82 82),Z2995,Z2995⟩,Z3873⟩,⟨⟨Z1257,Z5056,Z1257,Z1257⟩,⟨Z2262,(R (R Z6216 u82 82) u108 108),Z2262,Z2262⟩,⟨Z3212,(R (R Z7616 u40 40) u104 104),Z3212,Z3212⟩,(R Z4280 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4354,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1298,(R Z5353 u86 86),Z1298,Z1298⟩,⟨(R u106 Z2375 106),(R (R Z6424 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3247 63),Z7742,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4568,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1504,Z5550,Z1504,Z1504⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6782 u68 68),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3493⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4824,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u116 Z1847 116),(R Z5747 u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2814 63),(R (R Z7047 u74 74) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩,⟨⟨(R Z940 u20 20),Z5000,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2110 106),(R Z6030 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R (R Z7285 u82 82) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5385 u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u106 Z2391 106),(R (R Z6543 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3264,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z406,Z4620,Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5580,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6892 u74 74),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,Z3542⟩,⟨⟨(R u78 (R Z722 u74 74) 78),Z4903,(R u78 (R Z722 u74 74) 78),(R u78 (R Z722 u74 74) 78)⟩,⟨Z1918,Z5783,Z1918,Z1918⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z7135 u74 74),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,Z3756⟩,⟨⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6120 u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3124,Z7412,Z3124,Z3124⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4464,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1400 28),Z5429,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2479 u40 40),(R (R (R Z6634 u40 40) u104 104) u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R Z3316 u96 96)⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4698,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨(R Z1734 u42 42),Z5616,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2732 113),Z6944,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨(R u79 Z749 79),Z4954,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1948 u40 40),Z5813,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2953 113),(R Z7200 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩,⟨⟨(R u88 Z1158 88),Z5044,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2238 u108 108),(R Z6168 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3188,(R (R Z7473 u40 40) u104 104),Z3188,Z3188⟩,Z4118⟩⟩,⟨⟨⟨(R u78 Z275 78),(R Z4520 u96 96),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1468,Z5528,Z1468,Z1468⟩,⟨(R u113 Z2532 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3392⟩,⟨⟨(R u28 Z581 28),Z4741,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1798,(R Z5708 u96 96),Z1798,Z1798⟩,⟨Z2774,Z7007,Z2774,Z2774⟩,Z3658⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4976,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1977,Z5870,Z1977,Z1977⟩,⟨Z3002,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3002,Z3002⟩,Z3880⟩,⟨⟨Z1265,(R Z5327 u86 86),Z1265,Z1265⟩,⟨Z2303,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2303,Z2303⟩,⟨Z3218,Z7691,Z3218,Z3218⟩,(R Z4298 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4310 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1285,(R Z5334 u86 86),Z1285,Z1285⟩,⟨Z2343,Z6320,Z2343,Z2343⟩,⟨Z3224,(R (R Z7705 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u78 Z288 78),(R Z4534 u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1481,(R Z5534 u96 96),Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R (R Z6738 u68 68) u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3415⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z4748,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨Z1814,(R Z5714 u96 96),Z1814,Z1814⟩,⟨Z2787,(R (R (R Z7017 u40 40) u104 104) u108 108),Z2787,Z2787⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4982,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),(R (R Z5964 u68 68) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3007 106),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1303 28),(R (R Z5364 u86 86) u96 96),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u106 Z2380 106),Z6442,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3252 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4582,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1513,Z5557,Z1513,Z1513⟩,⟨Z2594,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2594,Z2594⟩,Z3505⟩,⟨⟨(R u78 Z705 78),(R Z4855 u96 96),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1893,(R Z5752 u96 96),Z1893,Z1893⟩,⟨(R u127 Z2847 127),(R (R Z7077 u74 74) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3725⟩,⟨⟨Z1046,(R Z5006 u96 96),Z1046,Z1046⟩,⟨(R u106 Z2119 106),Z6072,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3062 127),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4419,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1349 28),(R Z5395 u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6562,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4638,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),Z5585,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 Z2690 116),(R Z6906 u82 82),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3585⟩,⟨⟨(R u15 Z732 15),(R (R Z4941 u86 86) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1924,Z5788,Z1924,Z1924⟩,⟨(R u88 Z2900 88),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3762⟩,⟨⟨Z1093,Z5025,Z1093,Z1093⟩,⟨Z2197,(R Z6136 u74 74),Z2197,Z2197⟩,⟨(R u127 Z3152 127),Z7442,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4478,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1410 28),(R Z5462 u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u49 Z2511 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3325⟩,⟨⟨(R u79 Z544 79),Z4716,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1751,Z5648,Z1751,Z1751⟩,⟨(R u113 Z2744 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩,⟨⟨(R u79 Z754 79),Z4963,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1960,Z5832,Z1960,Z1960⟩,⟨Z2978,(R Z7219 u82 82),Z2978,Z2978⟩,Z3848⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z5049,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2249,(R Z6196 u82 82),Z2249,Z2249⟩,⟨Z3198,Z7588,Z3198,Z3198⟩,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4326 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1289 28),(R Z5338 u86 86),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2348,Z6344,Z2348,Z2348⟩,⟨Z3228,(R (R Z7716 u40 40) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z302 15),(R Z4542 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1495,(R Z5539 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2546 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3460⟩,⟨⟨(R u15 Z630 15),(R (R Z4788 u86 86) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1820,(R Z5721 u96 96),Z1820,Z1820⟩,⟨Z2800,Z7025,Z2800,Z2800⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4987,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2029,Z2029⟩,⟨Z3013,(R Z7268 u82 82),Z3013,Z3013⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,(R (R Z5372 u86 86) u96 96),Z1307,Z1307⟩,⟨(R u78 Z2384 78),Z6504,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3256 127),Z7764,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4604,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1533,Z5573,Z1533,Z1533⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3524⟩,⟨⟨(R u78 Z712 78),Z4879,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1899,Z5760,Z1899,Z1899⟩,⟨Z2855,(R Z7101 u74 74),Z2855,Z2855⟩,Z3735⟩,⟨⟨Z1065,(R Z5010 u96 96),Z1065,Z1065⟩,⟨(R u106 Z2168 106),Z6080,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u28 Z3075 28),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u28 Z3075 28),(R u28 Z3075 28)⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4432,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5412 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6584 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4674,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5600 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2694 116),(R (R Z6912 u82 82) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3595⟩,⟨⟨(R u79 Z742 79),(R Z4946 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1932,Z5806,Z1932,Z1932⟩,⟨(R u49 Z2921 49),(R (R Z7177 u82 82) u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩,⟨⟨(R Z1097 u24 24),Z5031,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2215,(R (R (R Z6143 u40 40) u74 74) u104 104),Z2215,Z2215⟩,⟨(R u127 Z3163 127),(R Z7448 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4498,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,Z5517,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3352⟩,⟨⟨(R u79 Z555 79),Z4730,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1761,(R Z5654 u96 96),Z1761,Z1761⟩,⟨Z2764,Z6992,Z2764,Z2764⟩,Z3644⟩,⟨⟨(R u15 Z764 15),(R Z4968 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1970,Z5855,Z1970,Z1970⟩,⟨(R Z2991 u42 42),(R Z7238 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3861⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5053,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2259,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2259,Z2259⟩,⟨Z3208,Z7599,Z3208,Z3208⟩,(R Z4274 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4336,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1293,(R Z5349 u86 86),Z1293,Z1293⟩,⟨Z2362,Z6416,Z2362,Z2362⟩,⟨(R u63 Z3238 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4550 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1500,Z5547,Z1500,Z1500⟩,⟨(R u49 Z2550 49),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3488⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4815 u96 96),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5730 u96 96),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2804 u86 86),(R (R Z7043 u74 74) u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3697⟩,⟨⟨(R Z888 u20 20),(R Z4991 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2105 u42 42),(R Z6008 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4406,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5379 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2388,Z6536,Z2388,Z2388⟩,⟨(R u127 Z3260 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4612,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1553,Z5577,Z1553,Z1553⟩,⟨(R u113 Z2634 113),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3534⟩,⟨⟨(R u78 (R Z719 u74 74) 78),Z4894,(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1906,Z5777,Z1906,Z1906⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z7130 u40 40) u74 74) u104 104),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,Z3746⟩,⟨⟨(R Z1074 u86 86),Z5015,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z6108 u74 74) u83 83),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u116 Z3099 116),(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩,Z4068⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4454,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u28 Z1395 28),(R Z5416 u86 86),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2475 u40 40),Z6624,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3293 127),(R (R Z7832 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4686,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨(R u79 Z746 79),(R Z4951 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1942,Z5810,Z1942,Z1942⟩,⟨(R u113 Z2946 113),(R Z7192 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3826⟩,⟨⟨(R Z1150 u24 24),Z5035,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2235,(R Z6154 u74 74),Z2235,Z2235⟩,⟨Z3175,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3175,Z3175⟩,Z4110⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4514 u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1456,Z5523,Z1456,Z1456⟩,⟨(R u113 Z2529 113),(R Z6684 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3375⟩,⟨⟨Z574,Z4738,Z574,Z574⟩,⟨Z1789,Z5671,Z1789,Z1789⟩,⟨Z2768,Z6997,Z2768,Z2768⟩,Z3651⟩,⟨⟨(R u15 Z768 15),Z4973,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1974 u104 104),Z5860,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u106 Z2997 106),(R Z7247 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3874⟩,⟨⟨Z1259,(R (R Z5316 u86 86) u96 96),Z1259,Z1259⟩,⟨(R Z2264 u42 42),(R Z6228 u82 82),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3214,(R (R Z7617 u40 40) u104 104),Z3214,Z3214⟩,(R Z4282 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4358,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1299 28),(R Z5354 u86 86),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2376,Z6428,Z2376,Z2376⟩,⟨(R u127 Z3248 127),Z7744,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4570,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1505,Z5551,Z1505,Z1505⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3495⟩,⟨⟨(R u79 Z657 79),Z4825,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5748 u96 96),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩,⟨⟨(R Z941 u20 20),Z5001,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2112 106),(R Z6036 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),(R Z7288 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4414,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u92 92),(R Z5386 u86 86),(R (R (R Z1340 u74 74) u82 82) u92 92),(R (R (R Z1340 u74 74) u82 82) u92 92)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z6544 u40 40) u104 104),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u63 Z3265 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4626,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5581,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u84 Z2686 84) 116),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,Z3543⟩,⟨⟨(R u78 (R Z723 u74 74) 78),(R Z4937 u86 86),(R u78 (R Z723 u74 74) 78),(R u78 (R Z723 u74 74) 78)⟩,⟨Z1919,Z5784,Z1919,Z1919⟩,⟨(R u116 Z2886 116),(R Z7148 u74 74),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3758⟩,⟨⟨Z1083,Z5020,Z1083,Z1083⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z6126 u74 74),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z7416 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4466,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1401 28),Z5430,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6635 u40 40) u104 104) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3317⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨Z1735,Z5621,Z1735,Z1735⟩,⟨(R u113 Z2733 113),Z6945,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R Z4955 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1955,Z5814,Z1955,Z1955⟩,⟨(R u113 Z2955 113),(R Z7201 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3831⟩,⟨⟨(R u88 Z1159 88),Z5045,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2240 u108 108),(R (R Z6172 u82 82) u83 83),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3194,Z7477,Z3194,Z3194⟩,Z4120⟩⟩,⟨⟨⟨Z277,(R Z4522 u96 96),Z277,Z277⟩,⟨Z1470,Z5530,Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R Z6721 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3395⟩,⟨⟨(R u28 Z582 28),Z4743,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1800,(R Z5709 u96 96),Z1800,Z1800⟩,⟨Z2775,(R (R Z7009 u40 40) u104 104),Z2775,Z2775⟩,Z3661⟩,⟨⟨(R u79 Z791 79),Z4977,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1998 u40 40),Z5872,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u106 Z3003 106),(R Z7251 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3881⟩,⟨⟨Z1273,(R Z5328 u86 86),Z1273,Z1273⟩,⟨Z2304,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2304,Z2304⟩,⟨Z3220,(R Z7692 u108 108),Z3220,Z3220⟩,(R Z4300 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4314,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1286,(R Z5335 u86 86),Z1286,Z1286⟩,⟨Z2344,(R (R Z6323 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3225,Z7706,Z3225,Z3225⟩⟩,⟨⟨(R u78 Z291 78),(R Z4536 u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1482,(R Z5536 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R (R (R (R Z6741 u40 40) u68 68) u74 74) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3417⟩,⟨⟨(R (R (R (R Z615 u68 68) u74 74) u92 92) u108 108),Z4749,(R (R (R (R Z615 u68 68) u74 74) u92 92) u108 108),(R (R (R (R Z615 u68 68) u74 74) u92 92) u108 108)⟩,⟨Z1815,(R Z5715 u96 96),Z1815,Z1815⟩,⟨Z2790,(R (R Z7018 u40 40) u104 104),Z2790,Z2790⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4983,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5980 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3008 106),(R (R Z7260 u82 82) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4378 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z1304 28),(R (R Z5369 u86 86) u96 96),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6446,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u127 Z3253 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4584,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1515,Z5558,Z1515,Z1515⟩,⟨(R u49 Z2607 49),(R (R Z6843 u68 68) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3506⟩,⟨⟨(R u78 Z706 78),(R Z4857 u96 96),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1894,Z5757,Z1894,Z1894⟩,⟨(R u127 Z2849 127),(R Z7097 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3726⟩,⟨⟨Z1048,(R Z5007 u96 96),Z1048,Z1048⟩,⟨Z2121,(R (R Z6075 u40 40) u104 104),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z7305 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4420,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1355,(R Z5404 u86 86),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6566,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4642,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5586,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z6907 u82 82),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3586⟩,⟨⟨(R u15 Z735 15),(R Z4942 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1929,Z5802,Z1929,Z1929⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z7165 u74 74) u108 108),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3763⟩,⟨⟨Z1094,Z5026,Z1094,Z1094⟩,⟨Z2211,(R Z6138 u74 74),Z2211,Z2211⟩,⟨(R u127 Z3153 127),Z7444,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4090⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4480,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1413 28),Z5471,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2515 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3326⟩,⟨⟨(R u79 Z545 79),Z4718,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u106 Z1753 106),Z5650,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2745 113),Z6986,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩,⟨⟨(R u79 Z755 79),Z4964,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1967,Z5835,Z1967,Z1967⟩,⟨(R Z2988 u42 42),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3849⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z5050,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2250,(R Z6200 u82 82),Z2250,Z2250⟩,⟨Z3199,(R (R Z7590 u40 40) u104 104),Z3199,Z3199⟩,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4328 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1290 28),(R Z5339 u86 86),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2350,Z6406,Z2350,Z2350⟩,⟨Z3229,(R (R Z7717 u40 40) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z305 15),(R Z4544 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1496,(R Z5540 u96 96),Z1496,Z1496⟩,⟨(R u49 Z2547 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3464⟩,⟨⟨(R u15 Z631 15),(R Z4790 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1822,(R Z5722 u96 96),Z1822,Z1822⟩,⟨(R Z2801 u86 86),(R Z7029 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3684⟩,⟨⟨(R Z885 u20 20),Z4988,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2083,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2083,Z2083⟩,⟨Z3018,(R Z7270 u82 82),Z3018,Z3018⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4400,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1308,(R Z5373 u86 86),Z1308,Z1308⟩,⟨(R u106 Z2385 106),(R (R Z6507 u40 40) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3257 127),Z7774,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4606,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u78 Z1536 78),Z5574,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3527⟩,⟨⟨(R u78 Z713 78),Z4881,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1900,Z5765,Z1900,Z1900⟩,⟨Z2859,(R (R (R Z7121 u40 40) u74 74) u104 104),Z2859,Z2859⟩,Z3739⟩,⟨⟨(R Z1070 u86 86),(R Z5011 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2170 106),Z6096,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u28 Z3084 28),(R Z7351 u83 83),(R u28 Z3084 28),(R u28 Z3084 28)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4436,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5413 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6602 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4678,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5603 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6915 u82 82),Z2700,Z2700⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R Z4948 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1933,Z5807,Z1933,Z1933⟩,⟨(R u49 Z2927 49),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3814⟩,⟨⟨(R Z1100 u24 24),Z5032,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2229,(R (R (R Z6144 u40 40) u74 74) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z7451,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4104⟩⟩,⟨⟨⟨Z247,Z4502,Z247,Z247⟩,⟨Z1452,Z5518,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6656 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3355⟩,⟨⟨(R u79 Z556 79),Z4732,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,(R Z5661 u96 96),Z1765,Z1765⟩,⟨Z2765,Z6993,Z2765,Z2765⟩,Z3645⟩,⟨⟨(R u15 Z765 15),Z4969,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1971 u104 104),Z5856,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2992,(R (R (R Z7241 u40 40) u82 82) u104 104),Z2992,Z2992⟩,Z3866⟩,⟨⟨Z1235,Z5054,Z1235,Z1235⟩,⟨Z2260,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2260,Z2260⟩,⟨Z3210,(R (R Z7605 u40 40) u104 104),Z3210,Z3210⟩,(R Z4276 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4338,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1296,(R Z5350 u86 86),Z1296,Z1296⟩,⟨(R Z2369 u42 42),Z6420,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3241 63),Z7739,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4552 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1501,Z5548,Z1501,Z1501⟩,⟨(R u49 Z2551 49),(R (R Z6762 u68 68) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3489⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4816,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5739 u96 96),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z2805 u86 86),(R (R Z7044 u74 74) u82 82),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3701⟩,⟨⟨Z889,Z4992,Z889,Z889⟩,⟨(R Z2107 u42 42),(R (R Z6012 u68 68) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4408,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5380 u86 86),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u78 Z2389 78),(R (R Z6541 u40 40) u104 104),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u127 Z3261 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4616,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5578,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3536⟩,⟨⟨(R u78 (R Z720 u74 74) 78),Z4899,(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,⟨Z1913,Z5778,Z1913,Z1913⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7132 u74 74) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3747⟩,⟨⟨Z1075,Z5017,Z1075,Z1075⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6110 u74 74),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u116 Z3108 116),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩,Z4070⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4456,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u28 Z1397 28),(R Z5417 u86 86),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2477,(R (R Z6631 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u127 Z3296 127),(R Z7848 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4688,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1712,(R Z5607 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z6940,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨(R u79 Z747 79),Z4952,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,Z5811,Z1943,Z1943⟩,⟨(R u113 Z2947 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3827⟩,⟨⟨(R Z1153 u24 24),Z5042,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2236 u108 108),(R Z6162 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R (R Z7470 u40 40) u104 104),Z3177,Z3177⟩,Z4114⟩⟩,⟨⟨⟨Z270,(R Z4516 u96 96),Z270,Z270⟩,⟨Z1464,Z5524,Z1464,Z1464⟩,⟨(R u113 Z2530 113),(R Z6688 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨(R u28 Z579 28),Z4739,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1796,Z5676,Z1796,Z1796⟩,⟨Z2769,Z6999,Z2769,Z2769⟩,Z3652⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4974,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1975,Z5863,Z1975,Z1975⟩,⟨Z2998,(R Z7248 u82 82),Z2998,Z2998⟩,Z3875⟩,⟨⟨Z1262,(R Z5318 u86 86),Z1262,Z1262⟩,⟨(R Z2266 u42 42),(R Z6232 u82 82),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3216,Z7688,Z3216,Z3216⟩,(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4362,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1300 28),(R Z5360 u86 86),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2377,(R Z6430 u108 108),Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z7746,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4574,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1507,Z5554,Z1507,Z1507⟩,⟨(R u113 Z2572 113),(R Z6791 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3496⟩,⟨⟨(R u79 Z658 79),(R Z4827 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,(R Z5749 u96 96),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z7051 u74 74) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩,⟨⟨Z1023,(R Z5002 u96 96),Z1023,Z1023⟩,⟨(R u106 Z2113 106),Z6044,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),(R Z7292 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4416,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z5387 u86 86),Z1341,Z1341⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6548,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u63 Z3266 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4628,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5582,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 Z2687 116),(R (R Z6896 u74 74) u108 108),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3553⟩,⟨⟨(R u15 Z726 15),(R Z4938 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,Z5785,Z1920,Z1920⟩,⟨(R u88 Z2889 88),(R Z7150 u74 74),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3759⟩,⟨⟨Z1084,Z5021,Z1084,Z1084⟩,⟨Z2189,(R Z6128 u74 74),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7434,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4470 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1404 28),(R Z5432 u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3318⟩,⟨⟨(R u15 Z519 15),Z4706,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1736 u42 42),Z5623,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2738 113),Z6961,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨(R u79 Z751 79),Z4956,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1956,Z5815,Z1956,Z1956⟩,⟨(R u113 Z2956 113),(R Z7216 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩,⟨⟨(R u88 Z1165 88),Z5046,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2241,(R Z6176 u82 82),Z2241,Z2241⟩,⟨Z3195,(R Z7481 u108 108),Z3195,Z3195⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R Z4524 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1471,Z5531,Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3397⟩,⟨⟨(R u28 Z585 28),Z4745,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1808,(R Z5711 u96 96),Z1808,Z1808⟩,⟨Z2776,Z7010,Z2776,Z2776⟩,Z3663⟩,⟨⟨(R u79 Z793 79),Z4978,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1999 u40 40),(R (R Z5927 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3004,(R (R Z7252 u82 82) u108 108),Z3004,Z3004⟩,Z3882⟩,⟨⟨Z1274,(R (R Z5329 u86 86) u96 96),Z1274,Z1274⟩,⟨Z2318,(R (R Z6276 u83 83) u108 108),Z2318,Z2318⟩,⟨Z3221,Z7695,Z3221,Z3221⟩,(R Z4302 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22669 ok22669)
