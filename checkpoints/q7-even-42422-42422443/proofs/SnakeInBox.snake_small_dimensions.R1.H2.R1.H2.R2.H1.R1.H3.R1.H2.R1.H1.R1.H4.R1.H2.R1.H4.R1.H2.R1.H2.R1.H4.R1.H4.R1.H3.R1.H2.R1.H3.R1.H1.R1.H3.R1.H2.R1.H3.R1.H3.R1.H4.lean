import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s38409 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 9002920916466635718676) (lf 90117)) (node (lf 10994736874783047434250) (lf 8264979093723850162192) (lf 8560235113882099269700) (lf 10994736874783047434250)) (node (lf 1089990970954113218) (lf 1080976073640771648) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662517) (lf 12819300460) (lf 16443662517) (lf 16443662517))) (node (node (lf 15944059559941) (lf 89620666974236) (lf 945863679390810148) (lf 15944059559941)) (node (lf 135802102669491) (lf 7379562406379015110684) (lf 1099005866923688040) (lf 135802102669491)) (node (lf 53332555816989) (lf 9298140915524447191126) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 127550328922192) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 112162266964020) (lf 9002893904764476096550) (lf 810733704834072708)) (node (lf 17248559265) (lf 981886979388424232) (lf 17248559265) (lf 17248559265)) (node (lf 1925283) (lf 882810540257738772) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 115454224138252) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 1008919579315667022) (lf 972885283597484082) (lf 1564833)) (node (lf 12175328513094792527882) (lf 7600959377255090946100) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 122607895887910) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 882786895388770324) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3449251) (lf 8560280123490093989908) (lf 1335435)) (node (lf 1581201) (lf 9298059812248247402512) (lf 990900775847329862) (lf 1581201)) (node (lf 1531287651155066900) (lf 927853686846767176) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16577880279) (lf 122610043617348) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 1008913529384468508) (lf 111057922768932) (lf 13892722831)) (node (lf 1531963) (lf 981896879422521372) (lf 1531963) (lf 1531963)) (node (lf 123709890863261) (lf 105013292728332) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056863) (lf 115455969452114) (lf 1056863) (lf 1056863))) (node (node (lf 1946378259) (lf 900827140072210486) (lf 9003056034351061729318) (lf 1946378259)) (node (lf 918844288368394372) (lf 1080973869248479272) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580645) (lf 1004423673115541524) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 101167015542796) (lf 3424537) (lf 3424537))) (node (node (lf 6509830173) (lf 1135039060579942512) (lf 1098976173398786098) (lf 6509830173)) (node (lf 121509793849541) (lf 9298086853637220974644) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 122606687453222) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 972868788909555732) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13154549893) (lf 100066497421366) (lf 91266713174052) (lf 13154549893)) (node (lf 133603213631667) (lf 8855419019271705673744) (lf 1044946171204337738) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 8855419050058031251528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443449529) (lf 118760544133190) (lf 16443449529) (lf 16443449529))) (node (node (lf 3422724115) (lf 13690535971) (lf 134154915053604) (lf 3422724115)) (node (lf 12550840477) (lf 9298167905236374257692) (lf 12550840477) (lf 12550840477)) (node (lf 1827031) (lf 122608834625548) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 1044956066809110620) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 981890282822516800) (lf 909834881834975274) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 1080983764853276712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 107764957872164) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 118760409694220) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 837748699420753936) (lf 1044946176573243466) (lf 352291)) (node (lf 131405532684431) (lf 963882482657837110) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132188991568) (lf 134148203995178) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3162451) (lf 7305712375291212873748) (lf 3162451) (lf 3162451)))) (node (node (node (lf 598021) (lf 864780748316999696) (lf 118759201587236) (lf 598021)) (node (lf 134702591025331) (lf 1134992876326158364) (lf 1098999263142838352) (lf 134702591025331)) (node (lf 121510733439179) (lf 1135026966556016730) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 1044946171204460618) (lf 8255332443) (lf 8255332443))) (node (node (lf 172051) (lf 138546787147816) (lf 8117369124431514189862) (lf 172051)) (node (lf 516155) (lf 963869282075574312) (lf 516155) (lf 516155)) (node (lf 876645) (lf 12818677772) (lf 876645) (lf 876645)) (node (lf 2105569) (lf 101165002031116) (lf 2105569) (lf 2105569))) (node (node (lf 121506840682645) (lf 1080973874818842696) (lf 115455969345578) (lf 121506840682645)) (node (lf 119310502125765) (lf 8265105211006091182126) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 14496292900) (lf 15638257865) (lf 15638257865)) (node (lf 3277107) (lf 1044950569250865164) (lf 3277107) (lf 3277107))) (node (node (lf 88859811084653856798556166) (lf 6862999522521609830416) (lf 120958627971164) (lf 88859811084653856798556166)) (node (lf 12396716473473078771784) (lf 1008918479200059450) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577880275) (lf 107764958822468) (lf 16577880275) (lf 16577880275)) (node (lf 3342685) (lf 972885281584218132) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 1044916484390387732) (lf 155659)) (node (lf 11142328850567594852390) (lf 7600923328666862616592) (lf 1044953873959944260) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 8265069192104676802624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547829) (lf 134152767570015) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206980094170578948) (lf 810737553593761820) (lf 107759387836452) (lf 1206980094170578948)) (node (lf 135801968418983) (lf 8265006121918684200988) (lf 1099005860212736104) (lf 135801968418983)) (node (lf 8389402717) (lf 8855446081551400173658) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025498824900700) (lf 7248535632) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 188423) (lf 981883680853614644) (lf 945847186716491814) (lf 188423)) (node (lf 680003) (lf 112163071459368) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1004411578487455764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 7248052236) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 1008923975214694486) (lf 8117459203021131530290) (lf 1564827)) (node (lf 129206509478091) (lf 8855337974269622157364) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639378441600868452) (lf 1004411579695415334) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178821) (lf 945837291111481364) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3416479) (lf 9003056024455457079316) (lf 1089541)) (node (lf 1466419) (lf 1008918476381487120) (lf 972892981521170502) (lf 1466419)) (node (lf 12617996332616565440534) (lf 1080976074177642568) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577650871) (lf 1044957722250641476) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 95668450738216) (lf 120952453726244) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 7896134290838605381660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008927827197264028) (lf 6375637004) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 974959) (lf 120960776134748) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 1008913531129298998) (lf 97861903990826) (lf 3959644179)) (node (lf 1630279) (lf 119860458373160) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 81371108990996) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 108863999754252) (lf 3473693) (lf 3473693))) (node (node (lf 4362346513) (lf 6715317483540607893520) (lf 118760410644548) (lf 4362346513)) (node (lf 14765629642) (lf 8265123228703135580212) (lf 14765629642) (lf 14765629642)) (node (lf 16040714415) (lf 14966784042) (lf 16040714415) (lf 16040714415)) (node (lf 3359055) (lf 9002758786880050085908) (lf 3359055) (lf 3359055)))) (node (node (node (lf 581639) (lf 123156241842243) (lf 107756703268900) (lf 581639)) (node (lf 8929061900174174208146) (lf 9298239956233342550032) (lf 1044946171472969802) (lf 8929061900174174208146)) (node (lf 15101272279) (lf 9298239987019668127816) (lf 15101272279) (lf 15101272279)) (node (lf 15638143161) (lf 1044943972181205062) (lf 15638143161) (lf 15638143161))) (node (node (lf 10403094675) (lf 117658683621416) (lf 127550597431332) (lf 10403094675)) (node (lf 16980074653) (lf 864786790262095912) (lf 16980074653) (lf 16980074653)) (node (lf 12986944728738600452128) (lf 115461539381260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958079) (lf 1098999263142862940) (lf 1958079) (lf 1958079))) (node (node (lf 18143888187405) (lf 112163608395811) (lf 909835981346619434) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 1135039055815114792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 108858027065380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 108857020432396) (lf 3424553) (lf 3424553))) (node (node (lf 29139809902597) (lf 927820693310341136) (lf 120958627840080) (lf 29139809902597)) (node (lf 1071978770998018190) (lf 8855401025763917086774) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 882803389875388466) (lf 1990771) (lf 1990771)) (node (lf 3424597) (lf 801722104780570644) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598057) (lf 900827137522073616) (lf 107764488110116) (lf 598057)) (node (lf 12416622741) (lf 8855220867485170778140) (lf 990910679370924114) (lf 12416622741)) (node (lf 121510733373595) (lf 8043744299713359953998) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 122609103372362) (lf 16980599003) (lf 16980599003))) (node (node (lf 3557007381) (lf 837765199141748782) (lf 101166210482214) (lf 3557007381)) (node (lf 1564859) (lf 1135006070465789992) (lf 1564859) (lf 1564859)) (node (lf 876579) (lf 134155384815628) (lf 876579) (lf 876579)) (node (lf 17248821441) (lf 81369229328396) (lf 17248821441) (lf 17248821441))) (node (node (lf 270363) (lf 113263389466702) (lf 134154915053610) (lf 270363)) (node (lf 1044953874296258756) (lf 7379535397975390371892) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145161) (lf 122610311200804) (lf 16175145161) (lf 16175145161)) (node (lf 3424567) (lf 127557845188620) (lf 3424567) (lf 3424567))) (node (node (lf 127005875364007) (lf 7600869285471334072336) (lf 134152767570028) (lf 127005875364007)) (node (lf 1728595) (lf 8265123232001670463546) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 122608835559494) (lf 16309182643) (lf 16309182643)) (node (lf 3440993) (lf 9002893894868871446548) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 8117513229723985657876) (lf 1204357)) (node (lf 16040452263) (lf 8855301925681393827856) (lf 9003002007648207601732) (lf 16040452263)) (node (lf 7852417093) (lf 8265105220901695832128) (lf 7852417093) (lf 7852417093)) (node (lf 7986896983) (lf 909834883244310596) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140973575) (lf 864780749122306076) (lf 990900775847247908) (lf 1140973575)) (node (lf 9076653869361651925142) (lf 7600959364060951412764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861148) (lf 105013293342740) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 134155384815696) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 1008913530995081268) (lf 91266713518118) (lf 12282159251)) (node (lf 1728707) (lf 1008911876090232872) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 81370236452884) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 882796790993436684) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 1008926176385433690) (lf 118759201833010) (lf 1826967)) (node (lf 129206375243915) (lf 981896881033134132) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584211023) (lf 118760074952742) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 81371108507668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 565253) (lf 3383707) (lf 101166210138148) (lf 565253)) (node (lf 32439284424723) (lf 8043708236831480463376) (lf 118760544239686) (lf 32439284424723)) (node (lf 135804250415315) (lf 8265069196502723313736) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577798361) (lf 1098986074036666436) (lf 16577798361) (lf 16577798361))) (node (node (lf 1140973581) (lf 105557411561507) (lf 118761349333028) (lf 1140973581)) (node (lf 16845856923) (lf 9298086840443081441308) (lf 16845856923) (lf 16845856923)) (node (lf 1135030266232406172) (lf 105015306240012) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105591) (lf 127557845188703) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 112162669617210) (lf 111063023042602) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 963883575726948392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 105014500835364) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 120958627840012) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 918820095554453520) (lf 1098986073566904388) (lf 15100813469)) (node (lf 44535523139655) (lf 9298167918430513791028) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 12818448426) (lf 62129856946257) (lf 62129856946257)) (node (lf 3490127) (lf 909808493555695636) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 89619861667856) (lf 14495858724) (lf 11208417415)) (node (lf 64324987412517) (lf 864776894657396764) (lf 115455969345616) (lf 64324987412517)) (node (lf 1794139) (lf 1080977173957705806) (lf 1794139) (lf 1794139)) (node (lf 1108019664322756792) (lf 1098987168514957382) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14161207443) (lf 123151745089571) (lf 101166210170918) (lf 14161207443)) (node (lf 1581213) (lf 1008901980485435432) (lf 1581213) (lf 1581213)) (node (lf 141302345474265) (lf 14496292876) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067521) (lf 1099005860212703327) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875818004) (lf 927851485340483656) (lf 1044946171204288554) (lf 10478164982626875818004)) (node (lf 4899528773) (lf 8265006131814288850990) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 5369225252) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309867) (lf 115454224498700) (lf 3309867) (lf 3309867))) (node (node (lf 10773348921001831055364) (lf 1134986279256391696) (lf 118761350168658) (lf 10773348921001831055364)) (node (lf 44535523123217) (lf 8265006138411358617658) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986896979) (lf 118759201955890) (lf 7986896979) (lf 7986896979)) (node (lf 3490135) (lf 945857086750343188) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885787659) (lf 963877532305375248) (lf 115461069619236) (lf 2885787659)) (node (lf 1098979476296319124) (lf 7600869292068403839004) (lf 9003002015344788996178) (lf 1098979476296319124)) (node (lf 9224371956933029675210) (lf 8265123242996786741326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 115455096930384) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465157) (lf 981880387217866798) (lf 1044936279760633894) (lf 29139004465157)) (node (lf 175926223028256) (lf 963870381587218472) (lf 175926223028256) (lf 175926223028256)) (node (lf 1990885) (lf 860278798225293332) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 1044916484389896204) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 123158993854560) (lf 891813893235064882) (lf 221199)) (node (lf 127557845983430) (lf 918839889179967540) (lf 127557845983430) (lf 127557845983430)) (node (lf 7315742795) (lf 14966161444) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 1098999263142838284) (lf 3440955) (lf 3440955))) (node (node (lf 1035927981061849222) (lf 8855247882485865283600) (lf 9002902928456405270596) (lf 1035927981061849222)) (node (lf 7718264915) (lf 7896107289032050409536) (lf 7718264915) (lf 7718264915)) (node (lf 68727329415221) (lf 14966784080) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539297) (lf 8117459186528457113620) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 990910675210174484) (lf 1204359)) (node (lf 1581231) (lf 7896107262643771342864) (lf 909835983628353606) (lf 1581231)) (node (lf 6241689621) (lf 9298140903429819285568) (lf 6241689621) (lf 6241689621)) (node (lf 2023667) (lf 945863686705791044) (lf 2023667) (lf 2023667))) (node (node (lf 5301985295) (lf 927848736091652124) (lf 111056043720740) (lf 5301985295)) (node (lf 12416639157) (lf 8855337961075482624028) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766861) (lf 122610311200831) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606975708) (lf 1004423677276291154) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429905047) (lf 1080971125033140276) (lf 118758396756006) (lf 14429905047)) (node (lf 112713432342661) (lf 927851479636181032) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 118760074805268) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 1098969576328445964) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 1080987068958376032) (lf 1098976173398556722) (lf 1318945)) (node (lf 8043708269824413548682) (lf 7896134304032744914996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 1044940128051331110) (lf 16175194347) (lf 16175194347)) (node (lf 3293511) (lf 828753600833699860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 945847186716147748) (lf 2483200005)) (node (lf 100617462112403) (lf 8043744265628499492880) (lf 1044943972449714246) (lf 100617462112403)) (node (lf 118211661586583) (lf 8265105225299742343240) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985305) (lf 1004413780866187334) (lf 17248985305) (lf 17248985305))) (node (node (lf 10035389081661512728588) (lf 109955994943523) (lf 1098993765584617508) (lf 10035389081661512728588)) (node (lf 1581243) (lf 8265123215508996046876) (lf 1581243) (lf 1581243)) (node (lf 778327) (lf 107764957872140) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 14967046252) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 900825489529700416) (lf 120958627840042) (lf 14698127515)) (node (lf 127007486189767) (lf 1135020364117164072) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577798375) (lf 105015306240036) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 891820483057057804) (lf 3227941) (lf 3227941))) (node (node (lf 1008911880453062800) (lf 8264843985735028801552) (lf 108864000065606) (lf 1008911880453062800)) (node (lf 100949364644900102929432590) (lf 7600923349557583544374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242088) (lf 120959097602090) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244369) (lf 81371108556820) (lf 3244369) (lf 3244369)))) (node (node (node (lf 139271) (lf 878300893047848976) (lf 882803388063301668) (lf 139271)) (node (lf 1387172460461703188) (lf 963856087935942684) (lf 14496399440) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 1080981572004216918) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615731) (lf 1004418179181199434) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 131952334995496) (lf 118758396215334) (lf 7748434236364146507923)) (node (lf 16980025501) (lf 864790088797028392) (lf 16980025501) (lf 16980025501)) (node (lf 9445746397716005191840) (lf 122610311200780) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105597) (lf 81366276538380) (lf 2105597) (lf 2105597))) (node (node (lf 10537361557) (lf 981894683016511560) (lf 127550328799274) (lf 10537361557)) (node (lf 57729796874309) (lf 1008918478394753070) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 115461539381284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 7248412684) (lf 3457327) (lf 3457327))) (node (node (lf 30239724216359) (lf 7379481334988652527632) (lf 127557845844072) (lf 30239724216359)) (node (lf 62128917192777) (lf 8265042167208377647162) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 1044957721042681906) (lf 16577896691) (lf 16577896691)) (node (lf 3473755) (lf 101165002752020) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13624270987) (lf 1008913528579162128) (lf 12348915748) (lf 13624270987)) (node (lf 11437512784544503578646) (lf 8855247889082935050268) (lf 1044956074325377116) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 9298167932724164952142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 120959097602128) (lf 2072701) (lf 2072701))) (node (node (lf 810733704834072708) (lf 819754099167117364) (lf 7748515307749944885286) (lf 810733704834072708)) (node (lf 1581241) (lf 900822184887795752) (lf 1581241) (lf 1581241)) (node (lf 1990887) (lf 101165002383380) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 97859890610188) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 963883580894396494) (lf 1044936280565940274) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 8265006135112823734324) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 105014500868134) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 747678904554389524) (lf 3350935) (lf 3350935))) (node (node (lf 7046766631) (lf 7084387473004291375120) (lf 107759387934788) (lf 7046766631)) (node (lf 102158438020456222074355730) (lf 9298059838636526469184) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566517) (lf 14967046328) (lf 8389566517) (lf 8389566517)) (node (lf 3342691) (lf 909808493958610964) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 945837291111841812) (lf 155653)) (node (lf 10994736881380117200906) (lf 9297996761853464100880) (lf 945863681135755332) (lf 10994736881380117200906)) (node (lf 981902380672499858) (lf 1135019269169315904) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664576181) (lf 14966784108) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887580933094851559428) (lf 85766403588124) (lf 118760409694244) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 918839887569354780) (lf 134154915053676) (lf 101717107859607)) (node (lf 8389369947) (lf 8855446079352376918102) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619420) (lf 127558314950736) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 98966516703364) (lf 927840490224205876) (lf 891803991053746214) (lf 98966516703364)) (node (lf 565315) (lf 1008908577555300392) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 882786897200971796) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 14495809548) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 1080977171206242382) (lf 9002893911361545863218) (lf 1826977)) (node (lf 12175328519691862294538) (lf 7896107282434980642868) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329750628) (lf 882810541465698342) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506497) (lf 891794094777729044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3187075) (lf 990873289130475540) (lf 1335443)) (node (lf 1974465) (lf 927853683088670736) (lf 1044943972181082182) (lf 1974465)) (node (lf 1531287650483863572) (lf 963882483865796680) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16577880247) (lf 990899676537126980) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 1080953531236483100) (lf 1098989367538040868) (lf 11745222795)) (node (lf 32439015923739) (lf 1008918477186793500) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218653) (lf 81370235961356) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 122609640243282) (lf 1007735) (lf 1007735))) (node (node (lf 1946378251) (lf 927841589735833654) (lf 1098969576329019430) (lf 1946378251)) (node (lf 8412634141899923931268) (lf 1135017065582231592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1044916484390510612) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 97861903990796) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 702640709391581200) (lf 891820490707484740) (lf 270353)) (node (lf 120960038027460) (lf 8043744285419708792884) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943791) (lf 1098983323579875366) (lf 16040943791) (lf 16040943791)) (node (lf 3260747) (lf 8117315071340380995604) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 105564055560256) (lf 1098969576328445988) (lf 1105927)) (node (lf 6863008549520194945170) (lf 9298140877041540218896) (lf 111057922818122) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 9298140907827865796680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248887001) (lf 122610043633734) (lf 17248887001) (lf 17248887001))) (node (node (lf 5570207763) (lf 13691543592) (lf 1044956066809085988) (lf 5570207763)) (node (lf 16980074677) (lf 9298239962830412316700) (lf 16980074677) (lf 16980074677)) (node (lf 1827023) (lf 111063492804620) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 1044957723861254236) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 1008911880586788928) (lf 107757508788266) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 1135026961187029032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 107758515421220) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 1044942872669356044) (lf 3211559) (lf 3211559))) (node (node (lf 417827) (lf 864770297587630096) (lf 111063023321162) (lf 417827)) (node (lf 1071978770998051014) (lf 1008918478931623990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194345) (lf 134155384815658) (lf 16175194345) (lf 16175194345)) (node (lf 3227987) (lf 801722102901522452) (lf 3227987) (lf 3227987)))) (node (node (node (lf 335889) (lf 864770297789153296) (lf 1044932977064558628) (lf 335889)) (node (lf 12148170901) (lf 6641611578635998052380) (lf 127550597431376) (lf 12148170901)) (node (lf 138003542139091) (lf 1080987069562355808) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 1044957722653294666) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004465171) (lf 810743601377476654) (lf 801732000385220646) (lf 29139004465171)) (node (lf 516151) (lf 981883680853491752) (lf 516151) (lf 516151)) (node (lf 876647) (lf 7248535564) (lf 876647) (lf 876647)) (node (lf 2105537) (lf 882786895388639244) (lf 2105537) (lf 2105537))) (node (node (lf 14832378013) (lf 1135017068199903304) (lf 1098993765584617514) (lf 14832378013)) (node (lf 128106595147973) (lf 8265123225404600696878) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 14967046180) (lf 16175145189) (lf 16175145189)) (node (lf 3309875) (lf 115455969345548) (lf 3309875) (lf 3309875))) (node (node (lf 88859811120682653817520134) (lf 7084360451406527102992) (lf 1098999267706437724) (lf 88859811120682653817520134)) (node (lf 12396644407632502259728) (lf 8265069188806141919290) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880243) (lf 107764488331332) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 8117450179329202356244) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 81371108868116) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 7896071233846752313360) (lf 118760410021956) (lf 11142328850567594852366)) (node (lf 6241804357) (lf 8855365002464456196160) (lf 6241804357) (lf 6241804357)) (node (lf 139104664461493) (lf 134155385372788) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1206980094371930116) (lf 810733699330375708) (lf 1098986069003108388) (lf 1206980094371930116)) (node (lf 135801968320663) (lf 8855301932278463594524) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 9298167939321234718810) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245789) (lf 14966161488) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 450583) (lf 1008905279020367907) (lf 118758396526630) (lf 450583)) (node (lf 1614019) (lf 927847081589604392) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 909808494965243924) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 134148203511820) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 1008923977362178134) (lf 9002902918560800620594) (lf 1826971)) (node (lf 113813212455051) (lf 9298059832039456702516) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 909832139229970470) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 118757188206612) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 3506557) (lf 1098959680724369428) (lf 106501)) (node (lf 32439284441139) (lf 1080976070419546128) (lf 8117513257211776352326) (lf 32439284441139)) (node (lf 12618104422856248672278) (lf 1135019269706186824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577896681) (lf 107764958199876) (lf 16577896681) (lf 16577896681))) (node (node (lf 13892968591) (lf 98966985670696) (lf 127550328799268) (lf 13892968591)) (node (lf 11585104751532957843482) (lf 8043708243428550230044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1135030266232520860) (lf 14965571596) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 120960775348316) (lf 974943) (lf 974943))) (node (node (lf 6107127827) (lf 1080963977066709046) (lf 1044932977064558634) (lf 6107127827)) (node (lf 47834058006599) (lf 123158993305640) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 122605479493652) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 12348686348) (lf 3490077) (lf 3490077))) (node (node (lf 6509830161) (lf 6862891436130552741904) (lf 990899682509815876) (lf 6509830161)) (node (lf 120960038027460) (lf 8855419039062914973748) (lf 120960038027460) (lf 120960038027460)) (node (lf 8855513644349823500462) (lf 107764957872170) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408207) (lf 801722100888190996) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 734172510832263184) (lf 108856349114404) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 783712100156768284) (lf 118761349333072) (lf 8929061901273685835922)) (node (lf 14564384969) (lf 963883583645859918) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913527000) (lf 1044957722384859206) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12013707411) (lf 119852807553059) (lf 1099005860212703268) (lf 12013707411)) (node (lf 1581237) (lf 112161863352360) (lf 1581237) (lf 1581237)) (node (lf 12987084341976450695200) (lf 115455096930316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 1099000919389798492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237020685) (lf 112163609141320) (lf 108857020432426) (lf 51129237020685)) (node (lf 1646665) (lf 8264952088618760306734) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 122608834625572) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 1098987168514752524) (lf 3162411) (lf 3162411))) (node (node (lf 55528894308389) (lf 963849490866176016) (lf 127555697705040) (lf 55528894308389)) (node (lf 8781650092016033906830) (lf 8265123229802647207990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986913395) (lf 1004411580500721714) (lf 7986913395) (lf 7986913395)) (node (lf 3359063) (lf 882806691967041556) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152083120275460) (lf 112161125957648) (lf 108863999754276) (lf 9740205152083120275460)) (node (lf 16443187381) (lf 7084360458003596869660) (lf 1098997070428012626) (lf 16443187381)) (node (lf 138003407855819) (lf 8265105228598277226574) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 1098989367538212938) (lf 16980598971) (lf 16980598971))) (node (node (lf 237589) (lf 864786796906020910) (lf 945857087958302758) (lf 237589)) (node (lf 1564855) (lf 864791188308672552) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 105013292859412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 945837291111350284) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 117661435715670) (lf 1044956066809085994) (lf 270359)) (node (lf 118760746303684) (lf 8264979113515059462196) (lf 118760746303684) (lf 118760746303684)) (node (lf 1080992019110461640) (lf 127556167467044) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522871) (lf 14496399372) (lf 3522871) (lf 3522871))) (node (node (lf 819750800901554310) (lf 7896017190651223769104) (lf 891820483728162884) (lf 819750800901554310)) (node (lf 6107619411) (lf 8855446063959214129210) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056519836713138) (lf 122609103994954) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473761) (lf 891794095449096212) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 8560235087493820203028) (lf 1335429)) (node (lf 16040452239) (lf 9298023783451228373008) (lf 1044942872938086468) (lf 16040452239)) (node (lf 5570600981) (lf 8855401031261475225664) (lf 5570600981) (lf 5570600981)) (node (lf 7986896951) (lf 1004413780731969604) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 900827138327379996) (lf 1044943972181000228) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 7896107269240841109532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977997) (lf 12819300447) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050869) (lf 118761349439570) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642899) (lf 1080962874132037667) (lf 1098969576328790054) (lf 14429642899)) (node (lf 1613893) (lf 1080969471201902632) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 122605479264276) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 91264834125836) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 1080983770423492698) (lf 990889780731052082) (lf 1564815)) (node (lf 129207314800843) (lf 1008918478797406260) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 122610043371558) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 1098959680723779604) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 882796790993436708) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 8265069165716397735952) (lf 1098997069622706246) (lf 92487031301390908245950482)) (node (lf 135804250415303) (lf 8855365006862502707272) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798329) (lf 1098986069003329604) (lf 16577798329) (lf 16577798329))) (node (node (lf 44531361898509) (lf 105564055535656) (lf 990907372917112868) (lf 44531361898509)) (node (lf 138001260109979) (lf 8043744272225569259548) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 97862910623756) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 127558315868264) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 927843788759089210) (lf 12348686378) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 981897974504865832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 122606686879780) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 127555697704972) (lf 3522847) (lf 3522847))) (node (node (lf 12953329809) (lf 7600761199080276983824) (lf 108863999836230) (lf 12953329809)) (node (lf 44535523139599) (lf 9298239976024551850036) (lf 44535523139599) (lf 44535523139599)) (node (lf 70926084186217) (lf 14965932074) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539279) (lf 81369229508628) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355901063) (lf 107212047712272) (lf 127550328487972) (lf 13355901063)) (node (lf 64324987412501) (lf 900805692213231644) (lf 1098993765584617552) (lf 64324987412501)) (node (lf 51133398278219) (lf 1135020369486250062) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153056760108089528) (lf 1099000917913403462) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12013756563) (lf 123156241842216) (lf 882796790993469478) (lf 12013756563)) (node (lf 2072769) (lf 1135002771930857512) (lf 2072769) (lf 2072769)) (node (lf 123709890961569) (lf 14967046156) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969249) (lf 1099005867393450088) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875817996) (lf 927851487487967304) (lf 1098989367538040874) (lf 10478164982626875817996)) (node (lf 57729796874311) (lf 918844286823890990) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 12818448420) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326251) (lf 14496169996) (lf 3326251) (lf 3326251))) (node (node (lf 88255274414891845003001860) (lf 6641611572038928285712) (lf 990907379091210322) (lf 88255274414891845003001860)) (node (lf 62128917192783) (lf 8855301948771138011194) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 122610043469874) (lf 7986896947) (lf 7986896947)) (node (lf 3359067) (lf 118759605043220) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033271307) (lf 981874338628845584) (lf 14497021988) (lf 5033271307)) (node (lf 1499191) (lf 7896017197248293535772) (lf 1044950569519480914) (lf 1499191)) (node (lf 8191345281055680184474) (lf 8855419053356566134862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 122609640030288) (lf 16846250171) (lf 16846250171))) (node (node (lf 3557007381) (lf 1008901984982138926) (lf 101166210711590) (lf 3557007381)) (node (lf 175930450911294) (lf 1008906378532012072) (lf 175930450911294) (lf 175930450911294)) (node (lf 1876163) (lf 1004393986301149204) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 81371108376588) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 131955086876784) (lf 101167015788594) (lf 778267)) (node (lf 127557845983428) (lf 7600923348458071916596) (lf 127557845983428) (lf 127557845983428)) (node (lf 7315742763) (lf 134153237332004) (lf 7315742763) (lf 7315742763)) (node (lf 3473723) (lf 127550597431308) (lf 3473723) (lf 3473723))) (node (node (lf 8486322024707295297670) (lf 9297969740255699828752) (lf 118760409792580) (lf 8486322024707295297670)) (node (lf 6107586579) (lf 8043681241621995257920) (lf 6107586579) (lf 6107586579)) (node (lf 7852679221) (lf 122609640865874) (lf 7852679221) (lf 7852679221)) (node (lf 3162467) (lf 8560181044298291658772) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1044953870738718740) (lf 1335431)) (node (lf 1433745) (lf 8043681215233716191248) (lf 9002920943954426413126) (lf 1433745)) (node (lf 7852498965) (lf 8855446067257749012544) (lf 7852498965) (lf 7852498965)) (node (lf 2023655) (lf 945863680263340100) (lf 2023655) (lf 2023655))) (node (node (lf 9731956875) (lf 963859940924637212) (lf 945866977925742628) (lf 9731956875)) (node (lf 12953526455) (lf 9298059818845317169180) (lf 12953526455) (lf 12953526455)) (node (lf 121510733389981) (lf 120959097626716) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056891) (lf 1044950569250971730) (lf 1056891) (lf 1056891))) (node (node (lf 188437) (lf 1135006073083625524) (lf 1098997067475222566) (lf 188437)) (node (lf 125907571875973) (lf 963880277192015912) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 118757188689940) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 107756703268876) (lf 3490065) (lf 3490065))) (node (node (lf 270365) (lf 1135030262339436640) (lf 1098997068280528946) (lf 270365)) (node (lf 8634004080183119200394) (lf 8043708256622689763380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 1044926379995160614) (lf 16175194343) (lf 16175194343)) (node (lf 3342663) (lf 7231871355800711905300) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 89619861889040) (lf 118758396182564) (lf 4630683653)) (node (lf 133602945179827) (lf 8265105194513416765456) (lf 9003056051943247773766) (lf 133602945179827)) (node (lf 135804116066455) (lf 8855401035659521736776) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985273) (lf 108858027147334) (lf 17248985273) (lf 17248985273))) (node (node (lf 10738606222) (lf 109962102112296) (lf 120960775323684) (lf 10738606222)) (node (lf 12953542813) (lf 8855419025868775440412) (lf 12953542813) (lf 12953542813)) (node (lf 778319) (lf 107758515421196) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 134154915668084) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 112163072270400) (lf 127555697705002) (lf 12550627475)) (node (lf 113812943986823) (lf 981902372551442472) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 122607492284452) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 909834881834975244) (lf 3260709) (lf 3260709))) (node (node (lf 1335331) (lf 8855139796094808195088) (lf 1098987173078532166) (lf 1335331)) (node (lf 100949364644899552838074382) (lf 7896107283534492270646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992464) (lf 122610311200810) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3260753) (lf 1098959680723828756) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4899086343) (lf 819744752043212816) (lf 891810587452260388) (lf 4899086343)) (node (lf 1387172460461588500) (lf 981870486713860124) (lf 134154915053648) (lf 1387172460461588500)) (node (lf 104575551798932480008470554) (lf 1135024767532761174) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615723) (lf 118760812568650) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 131954482479144) (lf 1044926379994726438) (lf 1220629)) (node (lf 2072733) (lf 900818886352863272) (lf 2072733) (lf 2072733)) (node (lf 1153045214564941984) (lf 127556167467020) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 747678904554258444) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 1008916278633300040) (lf 7248412714) (lf 121506572230805)) (node (lf 5436416069) (lf 1135019267961356334) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 115455096930340) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506479) (lf 134148203872268) (lf 3506479) (lf 3506479))) (node (node (lf 30239321546759) (lf 918829991159250960) (lf 14497022060) (lf 30239321546759)) (node (lf 53331750363153) (lf 8855337977568157040698) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 97863783407666) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 1098979474081218580) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624369291) (lf 1080953530431176720) (lf 134152767569956) (lf 13624369291)) (node (lf 11437512784544503480342) (lf 9297969746852769595420) (lf 120960775454812) (lf 11437512784544503480342)) (node (lf 1810525) (lf 9298239990318203011150) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 120952655151184) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85771907383428) (lf 864790095440904244) (lf 972885282792177702) (lf 85771907383428)) (node (lf 1581217) (lf 112162668757032) (lf 1581217) (lf 1581217)) (node (lf 1892547) (lf 105015709696020) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 12348325900) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 963883583041880142) (lf 101167016017970) (lf 1319067)) (node (lf 58829174300683) (lf 8855301945472603127860) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250187) (lf 860285396503117862) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 81366679322644) (lf 3375425) (lf 3375425))) (node (node (lf 7046766629) (lf 7379535378184181071888) (lf 1098986069003206724) (lf 7046766629)) (node (lf 133605361377491) (lf 927853686309896256) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852564533) (lf 122610311954524) (lf 7852564533) (lf 7852564533)) (node (lf 3178857) (lf 972888580119150612) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 118757188567060) (lf 90119)) (node (lf 1433647) (lf 7379562399781945344016) (lf 9002956971651933814852) (lf 1433647)) (node (lf 1089988771729391762) (lf 7896134310629814681664) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549861) (lf 134152767569983) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206973497100812292) (lf 783715955829489692) (lf 990899676335603748) (lf 1206973497100812292)) (node (lf 135802102669479) (lf 7600923335263932383260) (lf 1044956067077619804) (lf 135802102669479)) (node (lf 6241869853) (lf 9298167937122211463254) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227553884) (lf 7248412735) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1237015) (lf 963877534721294388) (lf 8560199068592405823526) (lf 1237015)) (node (lf 581699) (lf 1080966172666970152) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1004410478975811604) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 120952453365772) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 1135020366734786638) (lf 891810588123512882) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 8043681235024925491252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441600868458) (lf 882796792805621798) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522881) (lf 909808493555646484) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3219847) (lf 9003001981259928535060) (lf 1597587)) (node (lf 1974417) (lf 963882480107700240) (lf 108858899562566) (lf 1974417)) (node (lf 1761367) (lf 981896882375311432) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1004423676336767044) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 115454224498724) (lf 13892706443)) (node (lf 11584834533905444192282) (lf 1080976071224852508) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103053652125) (lf 122605478772748) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007727) (lf 1098993765584724050) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 963870386754863158) (lf 101167015542826) (lf 3959660571)) (node (lf 1026930679425286276) (lf 113263388508200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 1044957719029415956) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 1098976173398310924) (lf 3375389) (lf 3375389))) (node (node (lf 532513) (lf 6420169578360718196752) (lf 107764488208452) (lf 532513)) (node (lf 120960038027460) (lf 8265105214304626065460) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 1099000915765919782) (lf 16040911055) (lf 16040911055)) (node (lf 3293515) (lf 8560036929110215540756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 13691543619) (lf 97859890659364) (lf 188423)) (node (lf 8929061901273753084066) (lf 8855446040869469945872) (lf 1098989367538090058) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 8855446071655795523656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248886969) (lf 990900776048754758) (lf 17248886969) (lf 17248886969))) (node (node (lf 5570453523) (lf 13690757160) (lf 120953527566372) (lf 5570453523)) (node (lf 1532061) (lf 810743593928343592) (lf 1532061) (lf 1532061)) (node (lf 1843297) (lf 12818448396) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 120953527591004) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 1080969474624847936) (lf 1044942872669356074) (lf 1286173)) (node (lf 8486430125394151096454) (lf 1080987063388209192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 122608700391460) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 107759387836428) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 900799095143464976) (lf 115461069619280) (lf 1368227)) (node (lf 999912930287337614) (lf 8265069186607118663734) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952553) (lf 122607895986226) (lf 17248952553) (lf 17248952553)) (node (lf 3277139) (lf 972875385979420692) (lf 3277139) (lf 3277139)))) (node (node (node (lf 598033) (lf 878307490117713936) (lf 97863783039012) (lf 598033)) (node (lf 16443154611) (lf 7379481341585722294300) (lf 1099005860212703312) (lf 16443154611)) (node (lf 121510733439131) (lf 1135030265090900064) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 111063493083210) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946329107) (lf 878300895061114926) (lf 9002812839971183280166) (lf 1946329107)) (node (lf 516143) (lf 1008905279020367912) (lf 516143) (lf 516143)) (node (lf 942183) (lf 134153237331980) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 891794094777597964) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832345237) (lf 1135017070347386952) (lf 120960775323690) (lf 14832345237)) (node (lf 128107668906183) (lf 8264961099116549947444) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388489) (lf 120959097602084) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326259) (lf 1098993765584617484) (lf 3326259) (lf 3326259))) (node (node (lf 88859811120685952352403462) (lf 7379508356586416799760) (lf 127555697737832) (lf 88859811120685952352403462)) (node (lf 12396716465226540187664) (lf 8855364999165921312826) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16846315731) (lf 122608701341764) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 8560172037099036901396) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1098959680724140052) (lf 1106053)) (node (lf 11142328850567594819598) (lf 8043645186436697161744) (lf 1098997069488488516) (lf 11142328850567594819598)) (node (lf 7852499027) (lf 9298086860234290741312) (lf 7852499027) (lf 7852499027)) (node (lf 1135041812513980596) (lf 891820484734795844) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 878300893853155356) (lf 108857020432420) (lf 1171471)) (node (lf 7010591510958326464662) (lf 9298023790048298139676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 9298239996915272777818) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599029) (lf 134153237332048) (lf 16980599029) (lf 16980599029))) (node (node (lf 712727) (lf 1008905283517022260) (lf 990883183661285414) (lf 712727)) (node (lf 1630403) (lf 963875879145439272) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1004413777510744084) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 801731996492808204) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 1080981571400237142) (lf 9002920932959310135346) (lf 1237135)) (node (lf 129207314784459) (lf 927853685504589876) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211051) (lf 105014501179430) (lf 7584211051) (lf 7584211051)) (node (lf 3227973) (lf 990873288056274964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 172037) (lf 3539325) (lf 91262283989028) (lf 172037)) (node (lf 32439150206995) (lf 1135019265948090384) (lf 8560235114981610897478) (lf 32439150206995)) (node (lf 12618104422856248573974) (lf 7896134315027861192776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896665) (lf 107759388057668) (lf 16577896665) (lf 16577896665))) (node (node (lf 7600842263877932630150) (lf 100066497314856) (lf 7248412708) (lf 7600842263877932630150)) (node (lf 12550824091) (lf 8265069172313467502620) (lf 12550824091) (lf 12550824091)) (node (lf 9298167940976811278492) (lf 105014500835340) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138689183988937637950) (lf 122610312216668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 1135007172595253302) (lf 1098976173398310954) (lf 3959644171)) (node (lf 98531217821735768226848834) (lf 131955086458920) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 1098959680724262932) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 115461069619212) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 7084252365015470014480) (lf 1044942878038360132) (lf 6510092321)) (node (lf 14765629636) (lf 9298140896832749518900) (lf 14765629636) (lf 14765629636)) (node (lf 1974385) (lf 107758515421226) (lf 1974385) (lf 1974385)) (node (lf 3440975) (lf 101165002211348) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208351879) (lf 702640711203520528) (lf 111055640805412) (lf 11208351879)) (node (lf 1482805) (lf 810733698323644444) (lf 990907372917112912) (lf 1482805)) (node (lf 15101272265) (lf 981897982155374670) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913526968) (lf 108858899685446) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14161191059) (lf 119857706909736) (lf 134148204101668) (lf 14161191059)) (node (lf 12953493661) (lf 927837185984806952) (lf 12953493661) (lf 12953493661)) (node (lf 106390194929471084095471648) (lf 122609640030220) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 127550597431391) (lf 8658067569) (lf 8658067569))) (node (node (lf 10477894764999764770828) (lf 112163608395843) (lf 111056043720746) (lf 10477894764999764770828)) (node (lf 44535120453701) (lf 918836590242381870) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 111057050353700) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195179) (lf 111056043720716) (lf 3195179) (lf 3195179))) (node (node (lf 10773132748219717271556) (lf 1008885487810969616) (lf 12348915792) (lf 10773132748219717271556)) (node (lf 53331750412361) (lf 7379562422871689527354) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679251) (lf 97862910869554) (lf 7852679251) (lf 7852679251)) (node (lf 3408215) (lf 891813891221798932) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 927831143100301328) (lf 111063023042596) (lf 1138699)) (node (lf 134702591025301) (lf 7379508363183486566428) (lf 8560280157574954451026) (lf 134702591025301)) (node (lf 120410684874907) (lf 8855401038958056620110) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 1099000918181838922) (lf 16846315739) (lf 16846315739))) (node (node (lf 172037) (lf 112161864310830) (lf 118759605190694) (lf 172037)) (node (lf 1564847) (lf 900819985864507432) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 81370236092436) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 118757188075532) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 119860458373155) (lf 1099005860212703274) (lf 778273)) (node (lf 127556839325892) (lf 8855274923874838855732) (lf 127556839325892) (lf 127556839325892)) (node (lf 1925227) (lf 127550328922148) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 134154915053580) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981531652258) (lf 8043591143241168617488) (lf 972886384317087812) (lf 1035927981531652258)) (node (lf 7718232147) (lf 918844288031850560) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 12819300432) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 7748524305053594992660) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 945837292856688660) (lf 1597573)) (node (lf 131403384938639) (lf 918844284810625040) (lf 9003056050843736145988) (lf 131403384938639)) (node (lf 7852417045) (lf 8265123235300205346880) (lf 7852417045) (lf 7852417045)) (node (lf 7986798647) (lf 107758515519556) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301739535) (lf 112161126055964) (lf 108858899480612) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 8043681221830785957916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 107764958093380) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050845) (lf 122610043732050) (lf 17249050845) (lf 17249050845))) (node (node (lf 12282159239) (lf 1080962877555081268) (lf 9002956955159259398182) (lf 12282159239)) (node (lf 11953940559313576148996) (lf 1135012667535654952) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 945837291984273428) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 118758396182540) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 1135026963804553306) (lf 1044932977064804402) (lf 1826959)) (node (lf 129207314768011) (lf 1080976072835465268) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449927727) (lf 990896932522786854) (lf 7449927727) (lf 7449927727)) (node (lf 3211591) (lf 747678904822841364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 909818389160312868) (lf 2483134469)) (node (lf 92487031319406406267060242) (lf 8855364976076177129488) (lf 990900776921169990) (lf 92487031319406406267060242)) (node (lf 119311441649815) (lf 9298086864632337252424) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577667257) (lf 1099000917779185732) (lf 16577667257) (lf 16577667257))) (node (node (lf 2214731789) (lf 105557613084712) (lf 1044950569250865188) (lf 2214731789)) (node (lf 1126004372998078618) (lf 8265105201110486532124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 12819300364) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 14497079404) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 1008908582051905594) (lf 115461069619242) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 1008919572671741992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 12818137124) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 12348915724) (lf 3178789) (lf 3178789))) (node (node (lf 15100813457) (lf 7895909104260166680592) (lf 118760544862278) (lf 15100813457)) (node (lf 100949364644900102929465414) (lf 7084387493895012302902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 14497079338) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178833) (lf 990873288056324116) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13356032135) (lf 783715955024183312) (lf 134148203560996) (lf 13356032135)) (node (lf 64324987297813) (lf 112160655343644) (lf 120960775323728) (lf 64324987297813)) (node (lf 67626206978123) (lf 981902380201885782) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153055660596461752) (lf 111063492853834) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 14161240211) (lf 123151745310760) (lf 909818389160345638) (lf 14161240211)) (node (lf 1482909) (lf 819754091852234792) (lf 1482909) (lf 1482909)) (node (lf 1153045214564942040) (lf 120959097602060) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657969217) (lf 134153237332076) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164980977407000588) (lf 963880284506996808) (lf 14496170026) (lf 10478164980977407000588)) (node (lf 5436416071) (lf 7600959373956556062766) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960349040712) (lf 6375997476) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359023) (lf 120952453726220) (lf 3359023) (lf 3359023))) (node (node (lf 10773348927598900822020) (lf 6862972500923845558288) (lf 1098993770148298834) (lf 10773348927598900822020)) (node (lf 53331750412305) (lf 918844287629197370) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 1004423675128807474) (lf 8255332403) (lf 8255332403)) (node (lf 3391835) (lf 990893083024130068) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2885902347) (lf 981891930814890000) (lf 120958627840036) (lf 2885902347)) (node (lf 65424633258023) (lf 8043591149838238384156) (lf 9003056058540317540434) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 9298140911126400680014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 14496292944) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516339626131) (lf 1080959579020197934) (lf 1098979475289178150) (lf 99516339626131)) (node (lf 1441222253865320480) (lf 1080963973643681832) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876131) (lf 122605478952980) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 1098959680723648524) (lf 3252619) (lf 3252619))) (node (node (lf 188431) (lf 131955087138928) (lf 118759605289010) (lf 188431)) (node (lf 1663051) (lf 7896071253637961613364) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 134148203995172) (lf 8255266859) (lf 8255266859)) (node (lf 3506491) (lf 1099005860212703244) (lf 3506491) (lf 3506491))) (node (node (lf 2751782949) (lf 7379517363785671557136) (lf 990899676335702084) (lf 2751782949)) (node (lf 63227757748243) (lf 8265042170506912530496) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389566565) (lf 14497079480) (lf 8389566565) (lf 8389566565)) (node (lf 3195235) (lf 891794097328144404) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 118757188796436) (lf 1597575)) (node (lf 1974447) (lf 8265042144118633463824) (lf 945864778902536262) (lf 1974447)) (node (lf 7852302357) (lf 9298167925027583557696) (lf 7852302357) (lf 7852302357)) (node (lf 2023639) (lf 1004418178778546244) (lf 2023639) (lf 2023639))) (node (node (lf 9731956871) (lf 981874339434151964) (lf 118760812396580) (lf 9731956871)) (node (lf 12953526453) (lf 927853683893977116) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 127556167467103) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 1044957723190165586) (lf 1056887) (lf 1056887))) (node (node (lf 153933775552532) (lf 837769597188259894) (lf 8560280133385698639910) (lf 153933775552532)) (node (lf 125907840311429) (lf 981894675969933352) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 122610043224084) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 111055640805388) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 1135030264486920288) (lf 8560280139982768406578) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 8265069185507607035956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 105014501408806) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 747678907372978196) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 10939293736) (lf 990883183660941348) (lf 4630814725)) (node (lf 133603213615283) (lf 9298122862643030704144) (lf 945866977925791818) (lf 133603213615283)) (node (lf 9076798002144061571270) (lf 9298122893429356281928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443580633) (lf 945864779774967878) (lf 16443580633) (lf 16443580633))) (node (node (lf 1204243) (lf 109955995164712) (lf 127557845188644) (lf 1204243)) (node (lf 16980123835) (lf 9298140883638609985564) (lf 16980123835) (lf 16980123835)) (node (lf 1843423) (lf 108864469516300) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 134154915053663) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 112163273834560) (lf 12348915754) (lf 14698111123)) (node (lf 127008023060679) (lf 1008923970718318632) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 12819300388) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 107757508788236) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 783705503087001616) (lf 111063023091786) (lf 303139)) (node (lf 131405532717255) (lf 8265042165009354391606) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 127550328922154) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3293521) (lf 828760197903564820) (lf 3293521) (lf 3293521)))) (node (node (node (lf 335879) (lf 837759150552727568) (lf 97861903990820) (lf 335879)) (node (lf 12416622771) (lf 1008892084880736284) (lf 1044956066809086032) (lf 12416622771)) (node (lf 104576584825608357357961242) (lf 1008926176989413466) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 122610043666506) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329107) (lf 138546786926627) (lf 1098969576328478758) (lf 1946329107)) (node (lf 1135012671697354908) (lf 112162266054696) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1153045214564909216) (lf 127550328922124) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050849) (lf 81366679191564) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832345243) (lf 1008916280780783688) (lf 134148203872298) (lf 14832345243)) (node (lf 7047028805) (lf 8265069182209072152622) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960214593576) (lf 122609640030244) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522863) (lf 118761349333004) (lf 3522863) (lf 3522863))) (node (node (lf 56628540153895) (lf 8264925050528321617936) (lf 134154915610740) (lf 56628540153895)) (node (lf 62127843385361) (lf 9298059835337991585850) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662547) (lf 122607492759602) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 882786896194338836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 111061010333835) (lf 1134996725959720976) (lf 891820483057057828) (lf 111061010333835)) (node (lf 101717107957927) (lf 918834390011133980) (lf 1098999269853921372) (lf 101717107957927)) (node (lf 6510321755) (lf 8265123247394833252438) (lf 6510321755) (lf 6510321755)) (node (lf 68727732019293) (lf 122610311200848) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 98966516703378) (lf 900818892459933748) (lf 8560172046994641551398) (lf 98966516703378)) (node (lf 2105537) (lf 927843783054671912) (lf 2105537) (lf 2105537)) (node (lf 1892515) (lf 101165002645524) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 107756703219724) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 981897979403911246) (lf 1098979476094484530) (lf 1319063)) (node (lf 12175328519692063694914) (lf 9298023803242437673012) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 137454927306954) (lf 1004400584578973734) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408193) (lf 801722100888141844) (lf 3408193) (lf 3408193))) (node (node (lf 1333122667058085924) (lf 918836588229115920) (lf 972892981386952772) (lf 1333122667058085924)) (node (lf 120410953375891) (lf 963882483328925760) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798452) (lf 127555697705055) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3211625) (lf 8560199058696801173524) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 990873288056635412) (lf 155655)) (node (lf 61026049810471) (lf 918839886764048400) (lf 990910678431400004) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 8043708263219759530048) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549813) (lf 134153237889140) (lf 16980549813) (lf 16980549813))) (node (node (lf 1206980094371930122) (lf 810733698323603484) (lf 1044942872669356068) (lf 1206980094371930122)) (node (lf 100617327796375) (lf 8043645193033766928412) (lf 9003056064037875679324) (lf 100617327796375)) (node (lf 68725718605853) (lf 9298239994716249522262) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020088513050675347548) (lf 12818677840) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 188435) (lf 981883685752750132) (lf 9002920926362240368678) (lf 188435)) (node (lf 614467) (lf 900825483422728232) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 891794096455729172) (lf 1597603) (lf 1597603)) (node (lf 3227913) (lf 127550328438796) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 1135020368882270286) (lf 972886383109128242) (lf 1269903)) (node (lf 120410416455883) (lf 8265042163909842763828) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441399517284) (lf 1004410480183771174) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3547567) (lf 81369229459476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 1044916484659019796) (lf 7158066364012550996100)) (node (lf 131954281660560) (lf 981896878617214992) (lf 1098987168514834502) (lf 131954281660560)) (node (lf 65426781003847) (lf 1008918480139583560) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 1044942872669577284) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 1134996726765027356) (lf 14496170020) (lf 11745222791)) (node (lf 11585104751532957909034) (lf 1135019266753396764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1135030266232520908) (lf 12818087948) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007711) (lf 1099000918718709842) (lf 1007711) (lf 1007711))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 909824986230177834) (lf 6107144219)) (node (lf 1026932878448541828) (lf 117661435084840) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134155989721284) (lf 105013293449236) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391773) (lf 107764488110092) (lf 3391773) (lf 3391773))) (node (node (lf 794657) (lf 6641530507245635469328) (lf 945863686236028996) (lf 794657)) (node (lf 13758972100) (lf 9298122882434240004148) (lf 13758972100) (lf 13758972100)) (node (lf 16040911023) (lf 12819300394) (lf 16040911023) (lf 16040911023)) (node (lf 3342667) (lf 747678909252026388) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 113260637044803) (lf 12348375076) (lf 319495)) (node (lf 8929043885775664726162) (lf 9298167898639304491024) (lf 8560235117180634153034) (lf 8929043885775664726162)) (node (lf 123709622509769) (lf 9298167929425630068808) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248755897) (lf 1004423676470984774) (lf 17248755897) (lf 17248755897))) (node (node (lf 10134659219) (lf 113260637044776) (lf 1098999263142838308) (lf 10134659219)) (node (lf 2072763) (lf 837765192095219752) (lf 2072763) (lf 2072763)) (node (lf 12987084341976450695248) (lf 6375997452) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958111) (lf 122610311331932) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 1135012670153392192) (lf 107759387836458) (lf 15944730714125)) (node (lf 8486466154191170060422) (lf 1135030259721961512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 108864469516324) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 1098986069003108364) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 112159850037264) (lf 14497022032) (lf 1466531)) (node (lf 1071978770998050958) (lf 8265105215404137693238) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 882810542271004722) (lf 140753663541480) (lf 140753663541480)) (node (lf 3391829) (lf 8560090972305744085012) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899282961) (lf 900809545336029200) (lf 1098976173398310948) (lf 4899282961)) (node (lf 134702322573461) (lf 918829991964557340) (lf 134148204101712) (lf 134702322573461)) (node (lf 138003542139083) (lf 1135039061183922288) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 111057922941002) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946329093) (lf 819750800632234030) (lf 882806693175001126) (lf 1946329093)) (node (lf 1581247) (lf 1080962874132037672) (lf 1581247) (lf 1581247)) (node (lf 876611) (lf 134148203995148) (lf 876611) (lf 876611)) (node (lf 17248952513) (lf 909808493555515404) (lf 17248952513) (lf 17248952513))) (node (node (lf 990879889489084564) (lf 113263389204558) (lf 127557845188650) (lf 990879889489084564)) (node (lf 128107668906181) (lf 7084387492795500675124) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 120952655151140) (lf 15638241481) (lf 15638241481)) (node (lf 3424565) (lf 120960775323660) (lf 3424565) (lf 3424565))) (node (node (lf 100617059360903) (lf 918833289694183440) (lf 1099005864776204392) (lf 100617059360903)) (node (lf 12396716473473078722576) (lf 8265105217603160948794) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16846315699) (lf 108863999959110) (lf 16846315699) (lf 16846315699)) (node (lf 3408225) (lf 882786898073387028) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 972892978165727252) (lf 1138821)) (node (lf 11745419407) (lf 8265006115321614434320) (lf 8560280149878373056580) (lf 11745419407)) (node (lf 6241804309) (lf 8043744292016778559552) (lf 6241804309) (lf 6241804309)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 819744752848519196) (lf 118760543928356) (lf 1140973579)) (node (lf 9076653869361651925158) (lf 918844285615931420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 9298240000213807661152) (lf 8389369885) (lf 8389369885)) (node (lf 16980599005) (lf 134148203995216) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838921751) (lf 1008905279020490804) (lf 1044926379995037734) (lf 5838921751)) (node (lf 1663171) (lf 981890277923356712) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 105013293219860) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 101166210138124) (lf 3195149) (lf 3195149))) (node (node (lf 1564823) (lf 1008926174237950042) (lf 945853783786258482) (lf 1564823)) (node (lf 120410282221707) (lf 963882482523619380) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211047) (lf 1004418176765280294) (lf 7584211047) (lf 7584211047)) (node (lf 3293509) (lf 1044916484390027284) (lf 3293509) (lf 3293509)))) (node (node (node (lf 303109) (lf 3359103) (lf 801731996492808228) (lf 303109)) (node (lf 63225878454323) (lf 7896134284241535614992) (lf 1044953874094161990) (lf 63225878454323)) (node (lf 119311441748167) (lf 8043708267617806041160) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896633) (lf 122608700719172) (lf 16577896633) (lf 16577896633))) (node (node (lf 1187857) (lf 102265520603176) (lf 134148203872292) (lf 1187857)) (node (lf 16845856947) (lf 8855364982673246896156) (lf 16845856947) (lf 16845856947)) (node (lf 1135028616763637916) (lf 122606686879756) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 127557845901416) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 864793393975787578) (lf 107764488110122) (lf 6107127819)) (node (lf 98530627489893313900199942) (lf 138552156323880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 1099000914557960212) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 14497021964) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 7379400270195359711248) (lf 107764488437828) (lf 10805813393)) (node (lf 1695823) (lf 8855446060660679245876) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 122608834625578) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 882786895388819476) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 5369053220) (lf 13355835527)) (node (lf 29140480991253) (lf 819740897712603164) (lf 1044950569250865232) (lf 29140480991253)) (node (lf 123159866687688) (lf 1008919579919646798) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153056760913395896) (lf 122608834936902) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12013723795) (lf 119852807774248) (lf 801731996492840998) (lf 12013723795)) (node (lf 16980123829) (lf 981880382318559272) (lf 16980123829) (lf 16980123829)) (node (lf 12987084341976450596896) (lf 14497079308) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067553) (lf 127558314983528) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 112163609403464) (lf 118760812396586) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 7379562416274619760686) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243881) (lf 122609103093796) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260715) (lf 1098989367538040844) (lf 3260715) (lf 3260715))) (node (node (lf 10773348927599102173218) (lf 1080943082922639376) (lf 134152767570000) (lf 10773348927599102173218)) (node (lf 62127843434569) (lf 7600923351756606799930) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679219) (lf 118760075051058) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 101165002522644) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1812045835) (lf 963859940119330832) (lf 12348686372) (lf 1812045835)) (node (lf 16443154581) (lf 918833290499489820) (lf 990907373990936658) (lf 16443154581)) (node (lf 138003407855771) (lf 9298122896727891165262) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 115454224498751) (lf 16846315707) (lf 16846315707))) (node (node (lf 434197) (lf 963865988708352046) (lf 990893084232089638) (lf 434197)) (node (lf 1581121) (lf 927841584031383592) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 122605478903828) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 990873288056143884) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 119860458971226) (lf 882806693980307506) (lf 221207)) (node (lf 1044953874296258756) (lf 7379562419573154644020) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8255283307) (lf 7248535588) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 1044956066809085964) (lf 3391803) (lf 3391803))) (node (node (lf 1035923583015338118) (lf 8264952072126085890064) (lf 8560181070686570725444) (lf 1035923583015338118)) (node (lf 5839151123) (lf 7600959383852160712768) (lf 5839151123) (lf 5839151123)) (node (lf 8389566579) (lf 12348809296) (lf 8389566579) (lf 8389566579)) (node (lf 3514795) (lf 972886381095862292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9002956945263654748180) (lf 1138823)) (node (lf 1071961176664227982) (lf 7600959357463881646096) (lf 1098986069003436100) (lf 1071961176664227982)) (node (lf 7852499013) (lf 8855419045659984740416) (lf 7852499013) (lf 7852499013)) (node (lf 7986667575) (lf 122608700489796) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239495) (lf 927831143905607708) (lf 1098987168514752548) (lf 3154239495)) (node (lf 106115288719541) (lf 8265042150715703230492) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890977949) (lf 115461539487826) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549853) (lf 990907373118521426) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429642887) (lf 1080962874132160564) (lf 1044953871946678310) (lf 14429642887)) (node (lf 125907840344261) (lf 112163608395816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1004418175557320724) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 1044926379994693644) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 1080987066810892384) (lf 97863783284786) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 1135019268364009524) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 1004423674323501094) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 6567788569145960087572) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 91264834125860) (lf 4630618117)) (node (lf 102816619602099) (lf 9298086833846011674640) (lf 9003002008747719229510) (lf 102816619602099)) (node (lf 135804116164807) (lf 8043744296414825070664) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985321) (lf 909835989198389318) (lf 17248985321) (lf 17248985321))) (node (node (lf 5435957261) (lf 107215269134376) (lf 115455969345572) (lf 5435957261)) (node (lf 12953542837) (lf 8855401011470265925660) (lf 12953542837) (lf 12953542837)) (node (lf 778331) (lf 14966784012) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 14496399455) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 1080966176089964602) (lf 14497021994) (lf 12550643867)) (node (lf 118211393167559) (lf 1080977167783411752) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 14965620772) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 134152767569932) (lf 3195173) (lf 3195173))) (node (node (lf 15101075617) (lf 8043483056850111528976) (lf 1044943977549987910) (lf 15101075617)) (node (lf 100949364644900102929465358) (lf 7379562420672666271798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186193) (lf 14496292906) (lf 70926084186193) (lf 70926084186193)) (node (lf 3211601) (lf 1044916484390076436) (lf 3211601) (lf 3211601)))) (node (node (node (lf 891803995751956615) (lf 810737552788455440) (lf 101167015542820) (lf 891803995751956615)) (node (lf 1387137825643986964) (lf 927827290380107804) (lf 127557845188688) (lf 1387137825643986964)) (node (lf 51133398212635) (lf 1008923977966157910) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 111057050402890) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 123158389325864) (lf 91264834158630) (lf 14161436819)) (node (lf 2072757) (lf 837768490630152232) (lf 2072757) (lf 2072757)) (node (lf 1013431976714764448) (lf 120952655151116) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657838145) (lf 134148204101727) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875768844) (lf 981894680869027912) (lf 120952453726250) (lf 10478164982626875768844)) (node (lf 7047028807) (lf 8265042160611307880494) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040680) (lf 14965932068) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440943) (lf 127550328799244) (lf 3440943) (lf 3440943))) (node (node (lf 1368103) (lf 7084333429808762830864) (lf 120960776077404) (lf 1368103)) (node (lf 62127843434513) (lf 7600959380553625829434) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 1044932977064927282) (lf 7718199347) (lf 7718199347)) (node (lf 3440987) (lf 1044936278552674324) (lf 3440987) (lf 3440987)))) (node (node (node (lf 5033517067) (lf 1008895936393117712) (lf 127555697704996) (lf 5033517067)) (node (lf 65424633159703) (lf 8264952078723155656732) (lf 1098993765584830546) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 8855446074954330406990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 14967046224) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626117) (lf 1135002774548742190) (lf 882796791798988838) (lf 99516339626117)) (node (lf 1441222253865320480) (lf 864793387331960872) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 1004400583371014164) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 91262015537164) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 138552156643452) (lf 990893085037396018) (lf 778263)) (node (lf 58829979639883) (lf 8043645206227906461748) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 134155384815652) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 134148204101644) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241189) (lf 9297978747454954586128) (lf 1044942872669454404) (lf 57727112241189)) (node (lf 63228026183699) (lf 8855337980866691924032) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329300533) (lf 14497022047) (lf 68727329300533) (lf 68727329300533)) (node (lf 3309923) (lf 9002902902068126203924) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1098997066267262996) (lf 1204363)) (node (lf 16174669969) (lf 8855337954478412857360) (lf 118760544010310) (lf 16174669969)) (node (lf 1531274456344330260) (lf 9298239982621621616704) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 2023607) (lf 118760409915460) (lf 2023607) (lf 2023607))) (node (node (lf 11745239183) (lf 1008895937198424092) (lf 1044946171204288548) (lf 11745239183)) (node (lf 105565532897460) (lf 963882480913006620) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103322218701) (lf 134153237332063) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056879) (lf 115461539594322) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 864791194952532022) (lf 1044926380263669798) (lf 1269787)) (node (lf 1026932878649893058) (lf 1008916274136809512) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 990873288258060308) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 14495858700) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 1135039058432458864) (lf 9003056040948131495986) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 8855364995867386429492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 91266713640998) (lf 16175194287) (lf 16175194287)) (node (lf 3195211) (lf 7748380189865518874644) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 98966985793588) (lf 1044926379994693668) (lf 13221666949)) (node (lf 102816619585683) (lf 8265123208911926280208) (lf 990902974870585418) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 8265123239698251857992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580601) (lf 1004418178912763974) (lf 16443580601) (lf 16443580601))) (node (node (lf 1543675923) (lf 109964249595944) (lf 14496399396) (lf 1543675923)) (node (lf 1532085) (lf 8855446047466539712540) (lf 1532085) (lf 1532085)) (node (lf 1827035) (lf 108858027065356) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 134155385634932) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 927847087293972544) (lf 134152767569962) (lf 14698111115)) (node (lf 127008023109831) (lf 1008926169741606952) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 14966784036) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 945863679390810124) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 810727101253877776) (lf 118760813297738) (lf 319523)) (node (lf 113813078204559) (lf 8855337975369133785142) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209296) (lf 14966161450) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3342673) (lf 7231925398996240449556) (lf 3342673) (lf 3342673)))) (node (node (node (lf 139269) (lf 864770297587589136) (lf 945853783786012708) (lf 139269)) (node (lf 101716973740181) (lf 1080949679992406044) (lf 120953527566416) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 1080983771027472474) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1004423676739420234) (lf 8389615675) (lf 8389615675))) (node (node (lf 3556941843) (lf 138549404860456) (lf 828760199111524390) (lf 3556941843)) (node (lf 532543) (lf 927840484519739432) (lf 532543) (lf 532543)) (node (lf 843877) (lf 127558314950668) (lf 843877) (lf 843877)) (node (lf 2105585) (lf 801722100888010764) (lf 2105585) (lf 2105585))) (node (node (lf 10805813397) (lf 1080973872671359048) (lf 1044950569250865194) (lf 10805813397)) (node (lf 7047094345) (lf 9298086850338686091310) (lf 7047094345) (lf 7047094345)) (node (lf 16175145191) (lf 14497079332) (lf 16175145191) (lf 16175145191)) (node (lf 3162419) (lf 990907372917112844) (lf 3162419) (lf 3162419))) (node (node (lf 30239724199943) (lf 9297942718657935556624) (lf 1044956072177893468) (lf 30239724199943)) (node (lf 62128917192721) (lf 963882482926272570) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 1099000916571226162) (lf 16443662515) (lf 16443662515)) (node (lf 3277149) (lf 7748515297854340235284) (lf 3277149) (lf 3277149)))) (node (node (node (lf 15944059559947) (lf 85764591607836) (lf 107757508788260) (lf 15944059559947)) (node (lf 101717107957911) (lf 7379535384781250838556) (lf 127557845221480) (lf 101717107957911)) (node (lf 68725987057755) (lf 8855419057754612645974) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 127556167467088) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966046916740) (lf 900827139937992756) (lf 882796793678037030) (lf 98966046916740)) (node (lf 12953526433) (lf 963872580610506792) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 122607895740436) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 5369004044) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 1008919577168183374) (lf 882803388868755506) (lf 1319055)) (node (lf 12175256455500754599946) (lf 918844287226544180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930667) (lf 105015709843494) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 101165002162196) (lf 3440961) (lf 3440961))) (node (node (lf 58827831894059) (lf 7896044212248988041232) (lf 8117513256112264724548) (lf 58827831894059)) (node (lf 133605361344659) (lf 1008918479602712640) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549875) (lf 127558315606120) (lf 16980549875) (lf 16980549875)) (node (lf 3228009) (lf 909808495837659156) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p38409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c1224249838e09221a4c30d06910d16186834486830c341a04343861a0d0a1cdc30f07350e76187839c880f0c44203443d898210f221fc4c1087d136625e84d888f312fc23c4475897e11d2239c4bf08e511de25f847689af12f426b44d5897a135226dc4bd09b54e1618693a8a6ff0c449bf45078a0e4e12970c4c125c14c1e0e39306a5db0bac9764589838a16229dac03f25514ece0b280fca76304743f4872190421c829d7d069083a41ea9d6c5b520dd07be2a381eea23743e488d538b89124e1a3a4c8210e911f463f787d08ed320843b44f9f9f3e4e2a9d5c5450a7a193210ac6cb042a065a9d4c0550a8e0d22051c0a70146009a00ec4fb003a4c729d3c4b50dae132a9d2c6d7091603ac9c99325274147f69ca85c6a1f743ec20a84111fc143ee807841d23f910161888404a1f343ec20e8fa09f3f4e947cf841d21f14e9620a84111f354e8e2459386a743067c9cfc12502a147fe20a91fea73b107420a9200a73706843f8939982a21cb63c3872ca70f06b49c353978262198c1f5845c899f12d426753958b3616642845393896a068424584caa723304c1f58c16a4e31d7c3c45211a04a48442099270a71f1ac435c8698880b17a4202538d8982189419e8442a7173ea488a841322014e266978ea7082638d2202c0d708094e1e25a86d709964c3c17b538589f600740f853838ae601c427582010ff21d4e3bc8752864f0e841935381819a101a9bfc4bf098210029bec5450a821b2a119c1c304654dee18880cd08094c2e36d930aa6f30c4420252c790021c263f187088eab071429e81ec8e0316fc96387548ba7024c10645338a66174c13a84eb03c61c043fc5377a6d64dc29bac5110ab54dce2d385a30a114dc60e080710405137637284dca6df4dbc904835723d94dbe1ae8351245d4db62b981c100e24d44101936ba57a1c329b4c6b90d5e194a9b3c6cd0d054ace183857725664d960e0807704051e3e3f1878ea6c717142e186caa6c313dc27c8676a52f151c94b535f81e605429aec6bf0d761ae40f48295031a085a9adc6e909b54d662c982e50126082a17ac6d105e94d5e25a86d307be13329aac3030a2e0c529a9c0b714514d4603892f6a69f14642b981c100e20754100934da57a1cd29a5d3210db21b2a9a4c30d098613041a453438dd24d0a9a3c6330c8a1b2a9a2c07704011d7e411875ea68712f40db84dca683028405d533fa1ce07d4834533da67a147428c9216a67b422428a908aa6774cec8fc851b24cd4cee28a851723f54ce606b840884f30b8c13c53378de21e2a945c2df25154cd60188314a6670c3402780ab069107be0e28055042207ba998c27d252d4cbe09c813507314cb61ef83d314454cae3bd932990621d52993c181032602ea992c7e7264720a439353218cce1994284531f8af216aa98ec1c503dd4a5e0e29296a63715ec1cd8397004219b4284531983ea42b298bc17101714c56093845ea627164c2df53118b26076410643c7898602ac1e3530f8f061fb63f787eca61b198c09882a8a61716643655309897e0ba433a86caa60f17a406b8246a5e713ac9798586a60b144c0e953038a6a012c199480983ea1ff60e8870580d61cdc378c8250e091bb637891d90a4646a429091db0dda3cba378c7fd0de119561d891c68ca3195435886508ffb00bc83946f58db61a62378c50b20e6476c0fd81d1238e16d41af850b0e6e1ce437886f50ffa20242ac84e30b054bfe1af92fea6031e7439c47cb823a1f2c418871ea5ff02dc97ec5b507c94bee0fd81d0a5f31a042c352f7805602dc04252f589d64bce40288230fe5073e0de81ce83ab06f401a81d4a5e316d4977c5710b054b9e2b98582a3a30c542c38fd38f1a1e7640f88088e974b9c3a546eda0e600d48ee81bd0a1613d427883130a4e1e7497792e303aa45d47e9824d01960924150913700e215cc101874b0dda20142fc85868f3b0c0c27984f10e6a1bb43ce841d082e10447e991d723a20334203845108c246fc039857107054bbe0e1850b0a4241cc8ee825103a94bb6314811905214bae0de81d4a5d31e74973c8230f114b962f3867504914b8e28e825503a94b86314811908814b7e04492dd8f3a208c38652db8c5618dc36552d98296022a081c66908e903f6081801101f94b5e25e84dca5ab18c4969c6430d95162629e828300a207c22c2c58909c21612968c5710b0d0c96185836706494b3e2718558a59b03240638196878f16a41e3432186160c823a3c4c3078d1c063808746a5971d143ccc7e30f314b262c185ad0ad54ab6956874aa58f20c440952c590461e72961c30b064d1e4e3768792a583032c07f52a986164aa295fc5730ae2413295ec8230e954aee00f8100a56b1e543cf47c58ae64ad237cc6f90f894ae637887fc8ec31be43b047958de21e5295bc30b06494ad64028586a5670e0437e8750a563161c957c79d255b208c40252ab8d9a16fa3a1c8250e854aa62928326a54f00bc0158efe8f4b032c08046fd8dfa1e92952c743104a1d323a0c8230e814a8e0668100a5431fac38cc8170e314a7e0d78166a53b044c08b8026a53704540888026a53319a409c8474a52f01540f842f785be0bda94ac25f0196091a949c417081647520e8c1bd03a14a4661383df14294a3e1ec83cf189d4a36016802b005e3b62945c1ad05e9) (ReplayFast.packedGroup 6 0x51e637d8750a833038ca0c5477a5721e2aa3ac1b1287151ce390877f05ed4fbe33493eea8e30cec1e2546f8eaa4a5c1b8546da59a03faa35c10d07d610a2a34c49f09b5053e075814ea8cf1f543f3546583621284a1c546387d611620a9c2f702a651863958782a8bf025405c545d8b5a089a251c6dd0945516e20a811c8def04240838233026b1d8437b4133826604d401354598bba4dea3d5c7d50f55515e2c394558e2a203aa29c6210d9551462cb83b68bc7178c365544f8b2e082aa26c55b28974ae439b54498b9e1fcaa23c7830fda133aa22c6fd0e61510e0928152a8831b0410b543f891a1b3c266543d8fd620543f293290b264c4e98981f90ba550ee092865f055550e637284daa86f149495b54358da250ce17b8685286320743be542f8f9e10b2a16c13927dd4f460d693d0a7934f242de542ba572201aa14c375076d509e36e849f2795509639f8790a8474a842675421a6521c5aa0fd29b0525507604c83b8a83719d423c541982420542a0bc617021e10b230ac65f024a0b8424686cf034212d43f287e70eda4c8c40e82ab055205440a986850d0620d403885730b9e03042c18805257a1d7c3f98201046618542ca87f4a82b0f7c9e853cf8b224f3aa09c09507720d5c2df53c785ee4f1c05c54118b264f7440d85bca81f1c8408e540d8fa61c92a05c72d1059502609886630555501e098845ea7774eec2665317a62e054aa02c59f0b8d500e29e931ca80304e423b53ff8b220eda9fec31307594fee2a38346a7f3061c05d53f7824e121c9fac65d08bd4fce0d293daa7e316440fd85bea7df0e1c23b53ed8a324fae9db93e9a602161a9f3c387078d4f960d884a109b54f8e40c85bea7c3050433a8476a7bf0cdc1e2469f81d605422e0c33707921b0422145bb8b821a7c2dd53dd833e4f6e36a82f6a7b3125c26d53c78e361e0a251c4a3278d4f5e9928152a7ab1fb43ad53d38efa0bda9e8c6d705ee4c3c26653cf812a0eda9e6c8150b7d206e3c2881aa79706d426d53c9a782133a9e3c1b109b51c8e3918782a78b049c32e93c387d611729e0c7ed10314efe2cb820ca77b197422e53bb8d0a4e5e40e87e6a70706c496b535b8ea61cca9a2c3ad074e0e1c2555335821a047298dc6d1033e0bdc3c187ed091a4e9a98ac6ff0fc94c2e37d8730a60b16741e452f98b3a171a971c33708854b66367848d09954ace3bb87f0a3a31db4154483981ae17a41244837801a006408048358d061454342421585da0852419c1c1270520c618191d08a6706fc2994809805e2022414c03325b1209e28a92f8904b12dc9cb46678cce4c2a411c07725650c9e18783268ba70b942e94821897a4d6a17ac2df05e9207e1819334902f15dc9a247ef896e4c523f1c03925c51f6e0de93048f0f0c3c98d41cd837a0732105c2e50415080e0e08202840307041004385860e0e12266c4b509990cb6182832c86670c14199427b85c609ea0f1c1bf03c507860df81e083cb06fc0f2420d85ca08321c0c30707010a9e17082a684130b9410441d3837a074a11ac1c304690bce16f82f285e30b7c178431586060c52197c305065d0cc61828330866b0c1419a43f986120fe222dc4b708b5117e25b845e876f12ec1db4459896e1162397c7870e5d1e163c387848eef1e1c3bb476b8f0e1daa3aec7870eb91c763c3871c82f31fbc0bc472b8fde1caa3d8c7ef0f611de63f787da8e371fbc38d47238fde1c8a005c77900151cfe3bc873e8e2b1de438a470b8ef21c2a3b2c7790ec91bee3f186fa8f7b1f8c3de47138fc61c4a40ac81710291ebe40b87ae8eb3205c3ac47c990421f223b3c8210ecd1f3e41087ce903b20a441347d590521f523e3c8290f8d1dbe414876e8feb20c43fa46ff90621bfa3e9c8310fa51ea641887a88edb20c43b64811902220723efc8110fbd1ee640f87b88f43207c3d04711903e1c423dbc8250f6d1fce41187f28dd7208c37547c190461f02356c8390d5920be41986ac8ff320dc35647f7906a1ab23fac82f0d5913ae3fa84ea8fe71fcc27547338ff213aa398c7f709d505e639881788e5f1ccc0bc46ff8e5e05e2005c6ff00151bee37d800a8def1bdc00546f38de6002a377c6ef00151bae375800a8e4f068425a84cd0fce20a4393812502a2209c32f86830fca20c43b6825305514ee601f92c2854b0b8415242a985c20aa2155c2e10555117625b845c885712e42154429897210a2216c4b908590eee25d83ba876b12ec1da43b989760ee21bfc30706fd0e0e183838286fb0c1c1be44cb896a132a263c4b5098d132625a84c8a74f06b49d34103897e040a26ec4bd09b94e061889380a663151c998535783564d5a945c6d725154d962bb9364a65f0c3c99753398bd24ce29dbc51903a94b960e392e4a61b0b849865303860a4c0a9d4c52306494a6624e9298842f0bb410b43cb89860f2a191c30b064511c625f8470863f0c2c18f439f861e0e7a1ccc30f07310e5e1878396a52b071c94a43c589860f121e1c4c307850f2626183c8851f0bac147429385d60a4a14ac2eb052910061888400856b0ba415a41f1838a07c20f6c1c503d907ce0e281f28487071c1214247838e091a204c3110811100e188840283d707140f54347861a0d1a222c4c10889110e260844288831304220428d85d60a32148c2eb0521092e0e3824a848b)) (q (ReplayFast.packedGroup 6 0x7ec0e887350e7a1ce496287130f3a0e0c97b80890b0e114424181450cf212bc80355af8a163bcc76c95af0e6e4ae40fd8ee90abb0d7c2da855cab5f07ec28581d0ab5b1cd40e855ab84a23f0aad3c0732b4d56a6296835700920cc2ad3c571070155de29683572aed569613e81f0ab47097412354ad8a5e52b2acfc52d06ae156aacec35f0b6a15623a1c7430ddd554e0de80290022093cace919f23ce09f489081f5008e45b4aa981d0a69b0934128959f1f8e3f5c124827d05423e947db81f50ae607449a69370ab434bdc804559f849a09441238fc6ab3b09341278247233d530631494c0ab37005c1cd52b180e615c49588380ab235644667558f84de0ba417381652b1d56662309380ab2f147c01e92eaab2b14742e781d303bb08cc3af873483b706fc0ed81dd2615564e17a86ff0ef556463208cb482a7067c0a9558f8d2e0b72ac6c5730b0d33263c282f699431d040f04261ab1a32846bc8cc9196a098420a8ce484c30ba417585df04c20912ac6c2e905d6098ca4f558b844a15aaac4c2ed05ce089aac3c573104d56162298382ab070d7418a4e799cf2544aac0c35f0a5a01242ac806b07ae0cc2abfc1cf2afb4c042c15577809255daabcc52d0b6a55e2abdc35f25ee02dc002806aaaf30d4c2ac557787620cc2380c0710e6a1cf439c92bd0e261e74100808525ee160c2c385930d9a1c042e955758a5a1562ab9c0892ae35154968556f8a1a14b41a985b50ab250ac2c152b5a56a0e02151c2a30d921adcab6c2ed05ce4c9c2e38226aad707b427681eb2ad3003495b55678ea21c4ca8955658bba4de2ab1c68125a1356600c800d04de03fa69cc0c1018634e46bc8d58aac301c46d5555f8f321cc2aaec57726b64d92aadc74b062955661ae881eaaaf4ae42ab5555818a1baaaa6c03d2a99554e0389526aaa3003400c80feaa9f512c2ab554985d20bac176954903d555360e9873d2a971e3c18a55498032092c27c81ecaa8f091412184f9003207caaa2c1012a870b6c306554180e20212a9fc7930f12207aa7ad4f5062954f601782510fb55206a40855aaa7715cc3f942a3aa4a0a8aa9cc00d064554de2bb8380aa6b093414f553380224b0a73cce790296343aa98c00d258554be289952da89a1f6aa95c4bb013205e2a94c7950ddd549e37d873caa4b0bac1768754aa3f15a4325550d8e6a1cf439c92c50e261e741c0808507ae160aa80d46102a153f629193b89b4701cc6cec73d0e2602226ccc52d065936562da85829b2302dc0354d8d80ee15dc1c14d3180e60222656c30500921bea151cd9d2a3e34c46568d990a2653f412682a300724bac39c879d2a1a160a6c5c73b1b0720442fe4cad9a6254046564d7f86ce0c7a656ccad1b4653f41358d7e995b0a8c656841b1b2932b669894fd049a0a8c01c92eb0e7a1c4c20e8d831b220e846568d8d1b16548e03992f69b2310746c88d832a430d9c6bdc523063d35e617482eb19e3035c2f4824a854732b467894fd1b3a547c698826f1b4614741318d7b049a4edca9087390d021e742c18d79276e1cf43898735257a00d49a7937100e2544c1518593010a06742e981510e561d6a9d4c03f27515486a8f8d3129fa09349f5551f8ae635e2a8ec1cd2a371cf43898084aa331d7435655178bbe0912a8ad4550111544e0388088aa2315cc9b8550f8e221ce2a86c5b51b19542e1ab852d00920ccaa84c42f26f5541e21783652a0b14ec1a35503819a03faa80c5191b395176057945ca9ff0bac173829ea9fb0bac173829f1afd53ee2c985bca9f30b8432f87f4a9ef1b549e3c1a9278d30ce61994f718620f5c50e54f787be0f4c50b4c33943e30cc1ea8c44a9eb50940e845e38bce178aa79c65f0d0953c67e791cf04aa41baa77c039039953b637293caa9d7164c1ee85bea9d306d426e54e7830a11e2a28c09928a1539623f865d0d9e06849cb943ea9c701e41d354a583560254a5284cea9c3050433a8474a9371b3ca4d54df8dc2193aa6ec09b013a009aa6dc6e129a551a636e9468a9b3049432f82a8904306dc41054d78c4e0a52a6ac6cf08fe1332a69c1b109b153460da92d6a99f1b5ca67545f83560f54a2f54cf83560f6c26754cd8c2e043c13d54cb8e7e1cca11cd29b004e08e414854c9902a1ca2a63c3d9079a2abaa62c3d31531530e62183d919194f5e9eb84caa983046422253bb8cba4eea068c0d501a2065a5e0c10b021a2f02a5fc65d09064d9aa5ec1a505e952ee09c838d08ed52e62d480ab0791525e0879496a96f00fc07f54b58ede1df2a03c663280d52ce0d493590daa4ca43bd82f6a963049c242935ea627164c3928729265220549895317833a1c6c3959316a95f4a8405c5315896a043498a84cea95b011c0f154ab8bf20962a54c0e903360542a45d48b02a14b9612492e50bd211d2a53c111051952961db87af8f5e1faaa51c1710551528624481a72935527e0658242a93b0464221549b89964e5e9cb86828ed71dac35653bb8d9e4eeaa4cc311061e11caa4bc61704f152461c39490a85f17e407990248f5b50bc3d654958e5e1ecaa49c13d032d524635786b3291f11dca46c1870e8d522e3958774a913011c297930aa90f502c3414727891a1c9aa42c12708b9520e0c38476a9034ae4275544587720edc2969445070551fe042947d8e2a1e42a3dc203008e) (q (ReplayFast.packedGroup 6 0x3a9a767d495076d3b0eabc8e35081a3872759c4c1098614bc2968d87270a383a74ec4c10986364c9c28e429d0713042618da5270a394a4b6c0cb04911d4e1d495791d3203b436386b5098212fc7638e7d0b8e16d462f83eb18b11bf66cb93851c8d0fb607687531d063a747598e25074a00dc076957b1d3201cc36386b509823b1c1f683eb0dfa171c62c46fd8b6a39f21f6c5710a220c1c26084bf12da31541c183ed258a1bf43c488050e620c542a685829d673a74039957b074a3acc2888037081639cc1ac83150f221c5404484bd097e12142458c5c9d6755ec25e84bf1c3a114c62e84890916318416d8aa09d3b55ec72c8e5f0816384a741c3a927691d4eabd81830316348468681671a2e34ac286857125fa1e9c96287530e7e2014968867919ea33bca8893b70542093472582dc9cc7144c0ea4e4b85f233fa714d2b90aa937fe2ef80cb04ce09226ecc0b707625772076c0ed1d6619046ff4d25809614d419840edab9603b47144cdf898212fc201937f003213e49a440ed86163b4c25e84c1097e577c69280ed082a106c0708e9d1d663b0c99c937f0806113c6ec84f100220d8476781c3064e337c7418e4b1cc60c1402480730762578637987a12b4d577e7698195097a13040c195791d3a10347618eb3089e0d8466f8e830176392c05b95dd0762572473155dd898212fc2618a2f07d628c2ae5d5cb1da5576e0a280fcabb34ec426552dfa5be0e0aae5c41d0822572c69255d7816e0ec451855d58022100aae9c4ff081157462ef8248ab930e84ae455cf8d2e12aaae6c6790955572eabc8e9cab9312fc2618399072e003c27792c2ab8f130425f94c6ab8b130425f84c306820d0c27b8017073d570e16d80fcab83177c30655bf8306062c0b3544f8132513aadec293048956ee0d095b1099956e63888706ab6f1b542c881a907ae56d69e682f6ab671b4c1ef93572b634f042df55af8e221bca9e6d3cd0f01568617a9585a8621a0aac0c27d053d55e626084bf2af155ee2ee937eaaf3033420154c786224ce2660c25503a532be6609385195d50ce368865d28654fee02a93faa98b531ca628a90aaa71b7c3295529a8ee15629fcc17b27f1543637093caa69b15ac2ce9346a5ff14f4ad252fd80e65612964c82f0ede0aa290dc0730ae254327fec53b06893d3e962880525913d2e36f864b1d1b1b042e347e3a5ea365226ec44d09b91096334847087cb06f43f143818a1a55e418dd44b03a10c0601f8525063a0c6c291800d001e00440148301082a0e041f28f77082a142c78581fb09de074439b92b909da1094272959d1eb510960fd81d10e6a1e4c39e87090e6e4ae47468f4b068e109439c879d0f82030c1fc8451073a3d3c9788f5a9d1b56047ad43e5801a003c00880290602103c20a838107ca433486390c11ae635dc277850b09da3a34851839d08ce3ff40fc907b2b62410a7fed0af06be2c5a746ce8d0e2a203c97890ae9d1b01cc97b90ae87cb0034007801100520c0420a83810a1607ec1f281d10e7a1c24389926706be02dc035800501d6016404143e5801a003c0088029060210541c081fb0a1613b40e8873725723a34acf81fb0052074439c879d0e7a1ef439a92c5001a3ff490d9245068a0d7c05b85b5075e0f927fed2f12b4e489c1d783449f0b02dc0454e8d83f600a428581d10e7a1ef439a8793082a103c277800f001a0e741cd83af2b523e1405b8e8c9f0b13bc007839b075e0e7420a840f001a3e14746c4ed097e4984746925b244e473c2338347077a10ccabd4ff3800a020a7c2c35f25f90e0606184f10a1613b4184928921963dd4aa9838087e701cc0424381a76e1cd40de80c300520c241c09121008e1bac038916c8703003498e8205269e45b2180c4f109de142c2768301204e40a47c78ef1269a4edc39a873d0e121c4c1c08ffd073a11441f981f51f4a4c74102934f1f6d0fce77887c10b9a13b41f990088abb252436f86ca87e702dc97b8005001201ac1fc8355084a0d1c7f9438180e65682180c4ef0a1613b4ad7838107e60c047c9900103f60e6c0e883af0e7a1ef497f900c860313bc28584ed081a0c047c28f8b1f1a0e741cd846708a256cc2e684ed2a521572ad9ccef19d607e47bf8f792b6307c498e8211050a55ee32386caaa530ebc3fd88010f261f0438995a91f060d1c2128f8707f2002497b455d8a1615747c3430183f6074439e87090e260c04abd8ff89b23129c2588d0f827211e2180c1fb03a21cf438987350f821e4c2e6839d073611441d795a90602001400392f707f210941a38fea860307ec0e887350f260ebcad484510e7a1c243e085cd06020fe421283471fd60d7c6c8430183f6074439a8793075e56a439e8713081a002497b83011fd5252630e844e860307ec0e8873d0e264bdc25f8347077e0ef46879007200a11a423384350866065c36584d3129202bc180952902c612c2a94c4d3093a06e24a4c083028a1b6425843f3a0563e447ff85cd03f64bec1ce839b0e6a1cf422883af0f261f0438495a91fea0d1c212900b07f20d7c05b800700d50e061f9902b1f220e042bb8fb887034bec39a92c5037a173403983090fe614b47fa8345075e0e021f9d5b107e64b1440292f11f0d0fce2b880730612569c1c183af07d60fcc1a28f830a5a0d5c0248333129254a2ad8c57100e6) (ReplayFast.packedGroup 6 0x353c6b88d051aad36be1ab81fb0a261394077952c9b1f4ae42ad4d879b0e363c6d78dcb081e37ee3208df29b97361c6d786411bf536be6d78ecb082a3a626d7c41b081e3a9a6c7c30b098212fc26193392af6100c9bf801f09fe0e7c6d7841b1aee377c7368e910a2607ec017824f0762363c0e94daf9ad23b2c73e8e5f1baa07ec1d8953d1b1f56a46c4c7990e79361e6c3957b1d5a106c75f4d879d5a103c74a4d05816e0ec42da8a34995f32bc26084c31a0932be2a58caf1c7d34361b09494995f00bc0fd85130982130c74e8d0d1b1e1054209840f1d0632bc9c28d8706c21494ab48342995f383c72395c9195e38e472781d100e615c47344d0d9b96130425f8311267255ec201937f1a1a3a0c00c84f904a256549a482731b1207cc65782051c9e4d3c6d74dcb818603046e58d8f0bd23432701c02f1c05372e26084bf017a030c2048d8e9b030f3459b4d7d84fa091c00c95a489cb14b4297854b1c7e14b4297937509ca3a0a686c4c1098635f2272c4e504aa3432272c52d0a5e152c71f852d0a5e4dd474185291d3a4bec75994731b12360426f84e5098212fc0168d0d25fa1cd43af8dcb082a363c9898402a8e71304261836106814dd6296852f1d3a19046c052fd83f6074a97dc52d0a5e4bf420e841325f63a0a989c01903e1372e139827d1b96030411952fd8a5a14bc74e8d810a963294abc86411b1e104474152fbaaf6363a968c6c70d6a171a71fc3ed195d35f66e593851af93606297852d1b01363e26084c31b1e4e1471f4ed38d6a1b0c3264e8b85f20a7a6c0c4c1098637a49c28d80995f13042618cae9c97097c9604d0d8982130c6864e178e161e6a6f5c48918e932961f68ca49b7f0704286953a9a6f51cc08e44ad9b7e2b0a1f6c4ad07da03b469b85730a1a355c6ca8dc3901a36ce38993509a6751dc9ba48098ae655ba256cd7107db0fb407684ad101200d469981fb1c061cf4384806b016e3a2a413c0af2a8120261a595c51c9e0d4c74547e3808e2022256c4ad104e15cc038803501da144c36386b51a2636542e38805101a4af438982012a8208140578e4b044d12b641383ed0fc612b26d4c7910e2a5502256c4bf09860e5c2778399003e003c07686c70d6a171c2b980350a2612f425f8db30e7a1ce4389879d2a2636542c381450cf212b46d44db38ae600d428993b7049a37ac6e18db32b0537ae40687132a26051407c4dc39b2a4ee470b47e3904e00d407687e3028a544c389873d1c051f8e4138573006a03b428987e32a261c3438a8713257a203c39e95111b2a161c9db82a10cf209346f882f905b91f8e1f6882701da1f8c2b98071006a03b428986c70d6a12f425f85c71b5216d46ca8805101a4af438982012a820814057822705a60be46fd8deb1b7f32342408c8e9b5315cc03880350a2639f46df8805101a4af438982011b5255026dfc573091e161a6d9c57300e200d428987890f221e3495e87150f3a0804aa08d951b5308140578df119eb0be411347e38ae601c401a8513037a11ecabc8d2b07421f8cac187890f221e3495e87150e7e1e74a8882012a8207446ca8583024a06742d9931302a11f8e70e8e171c6a3acc18485cd0fc5209e1f68cf51b7e03b44138da91b76370c36386b50b8e36cc2da8deb0b0a203c39f93b71c53093407e4deb897a12fc243848d191136a67618da89b8700d428984bf0986370c6f54827904e36a26e1c73d0e721c4c3ce808900da0e7c2b68d951b65209e0a280350a2612fc261816504d236ec6f5873d0e721c4c3ce808900da0e7c2b684ef09fe161c41386790c1a370a6f5c0351c0536861d88d248ea751f404443ed87da1d4c6d08deb0ae201cc01580ed0a1a39a470183ed0ea637ac6d080ed1c52355a734c4bd097e1cf439c87131cd137ae6f58ec382ca3a8e13480fc9cd31e7404485871cb30514ae64e2f8a5e011c0fc81e09c5301cc28692f128aa4bda6d0cda1006a35c26d0c0ed1b421e4439f8d711c07144c97d4da19cd236840768d7103f6144cad68d3300e60c1c0de85130dd602f407f803f2b0638ba6eec51303a1368603983072af23a8c076824d1c06097c6b88ddd037a00d473180c50e6a1bac699c4c1098601240238e4f270a3682695c165097a12fcae74d0d8a5e14b4682cd33270a352a679d5db0111337ea3e83148ea734343a980ed25a2344c1d883531a5614342da95a71c521e7a3a9cd0d01da34243a98d2b098613049c28cf3008e07e40158cdf1a2e06fc039830725a214342b88d050ff656746894d058dd60fdc3f9475381da3474039802b1d8634141ae8511062a1e249628ed307050fb61f687531a4234346978e59082e3412968c4c1098614bc2968cf3270a342272cc0ed1a3a396468b84531d853b4e2b88d2a9d8706540c184bf1a263b0c05d835f25a13b0e6898195030612fc26183611a1202ecaeb4e59861601cc18384c1097e4ce467b937f0806070c27c80bd00324d246848d1300560ec402486ef0f2a56a23a9c3ed032a12f40c184bf09861d4c76195791cb23b4ca4a836101764bf47398e3f076202dc519847d14614bf61f687531d8639647699495081a4bf2a4ac4bd0982113a97ece91032a060c1b08e531bb302ec6ec4ed3aaf23b4c75f52d1816e286a769c40d1d293966abc8e59081a39b2761c75307da3b0c2059579082e)))) (q (q (ReplayFast.packedGroup 6 0x1c1470152d18b4a4b42b52c4a127955a8e0d280e91a6d045e220843d022e0d12b50c311061a10f2b4fc1c7062217a4284569d86260e9ab4dc23b05215a66970829ead2f094c83053b1834e03ac9d89392ad2b014c14a56938cc604c422e432b87a202541955691a53a110ab47c2290bd5597e221965f08795a369bc8478ad1711e40c28444ad1303bc56e568781de03ac531432b821e0caaa05c6830f5b502c0a842a78cbe0a9a195c32b0c2e1eb2b42d1cb23660d3c8d2568381d60552b40c139093611da24ec49d280156bead78088acff0fa4222567da2b20d748a1567b82320a52b3cc1b728d157ae26295eaacef584c1b656759f8e0d5c7e05673821e10aab38c0eb01de29e2b30c6b30d825982b37c6b30d820a74326539ba7361332578c10b021a2bc2b34c29b0c99416e0d381a313993f1e7e3905b2cd2432a8c5d18b215e3e1c129905c9c2f0124a858e1700d50ade15b966d849609c2b35cf5706ba3cf2b34c25304aa418a3b5c2e30c2e1daca6656678d9e1224265566582f611d23d6c7ad0771598e1f5842aacc31134325565f8226101ab2ec72326fd596e36984ceacb31b4c263505b9f8e3e3a7e0cfc120b5595e24a8476acab1da413d5653a0fe0d7485556518a5a54bab27c3cf181159360698196ac9719ec3fa56498182549ab23c02f1c060d5c0248704ac8b046414956438892194a650cca10e6959069318357244958fe4f8963d87a22e7aa7ac03d29e958ee0be8442ac734694b1bc351236558d67cb82511f5158ce069960cac631f543be562f8bde1fcab16c0352c125502b15c03500025826a8781d082af1924b04415582aa05a40ab562982de0542393c6cf0e4d589eb0980550b5256aab12cb9f13e20f545d75623939e2724b10c3d31399587e58583d31621587602881f0ac3741a41ad906ea12f094c7bd505ba12e3e0c129905aac3320e414a561789321a62b0ac1410569584e02a931c9817302c1e68c1aac030144b005611808e4cdab07cc0b07aa306aaffd5ff20fd2f26086810b179110d60298435068d58361568248ac171aec359849f0d3158263208526ac0f069c26755fdabfa41a2b02cf792c07094c8175303a52e0daa952d2a503c11e663a287992605580614181f0abff0d4484655fd86a241aaafdc1a5288d1f2e9d884ce885b1f2c21655f98196091aa23c6d7258f511c945408ba58e01aa043c0d1081100060458001010d4cde018806b266e207aa94d529062957de0608da4a5f70f7497d557f8a3255faaaec3072ab94c560d393149063145c418553b835254ea71ac47d1c690e0601a8380ab3b1434ace559584a256527c2c02b1f0936562868d94abeb09bc07e53bb88fe4eeaa52c3d52949528636794a0a8231b54a08542f891e50baa3bc0d328ed4dd60d093749d5b06ac75652fd8a264bf2af9c03503a157c613694fea5e31434978552b85ca54aaa0ac1ab28294f1624293c4a6230b9498855ed8a3e57b2a56c1f929594f660d893d8a977126ca5d55ef833e0bd2a1fc1a1287d4fbe24c93eea85b126ca1648178382205a94cc4bf253157b601e8314aab31444aac55eb964a0f5459555e980e215cc10055e788c20e72af2c47d274d578e1c580a507895276314949cabbf14dc29c86caabbb125ca3a55cd899a1ebc1dc4c33ab9a30fc50d83d5185d28d651a8c32abaf04e423a55cdab9a0f6c1e88c70ab9b28fc1e68a30ab971b0435d85eb272948b61af8355245957160298342a3db0d6c1aa91ec948b06140be8166946b28d452283d107ba31da522ca3514660f3c52255ad8af20e7a51ac3db07b20f3451a55ab8a7e0d12ad2c04f032d560eac18a2907a2313aac1c3db079a288aab7d56f07b60f64515556f94520f74631554b98120f445fa553d8132165c1dd553b85e24cac2e9547d81fe059a8f7c1af013a065a8f5d1eb28fa0d5c8f751eba8fa47bca3e835f23d554ce14c81ec8e0315cc380552da1560d5484951efa3de47daa3ec35b28f9524e29781e0a317462c12782552331462ead5900c9f833f04128824f1fed3f067e0825523153f1ea49919f04aa3f1aa49c251049e40a2a3ec35d06a2488a8f7c35f06aa47baa3bc18b031251ce2f18248a827130c0508196a6ff069408e53758902132a9a4c0eb01de29aa99cc3eb090a4042989c22b04b14bee2c887830f021ec440a9412a5a316842844eb389260e1ca4884db02f605fc23b86bb0e8d3ab604983df295e4d5a741c09507ae16441dc4e698d661aec34c4e5f8db2192a727c4bf292538fe0d793409c731644ad94e35904a519c2644e1d83420542709c19f2885383e2018dfb89e254ca6d2c5cf046534ee12a82531a750dee2a58da506f6334a6d7c24f1ac53696320854b06f632da6c3ca5707a629723b1c011256d0dee1f6837b2af61d8c2098dfb1d291d8e1bd8d871c4219046f2437b9b5e00e46c38caf09ca130425f84c30ec638d412a84151c3a100c9bf80bd003e172427f839f06f6384a3b1cdaf0072144c6c380db195e130425f841d069e4e246d283112672100c9bf8ddf017a006427c85c9049e1d8c119827303e10dee28981bd060a012497e87350f261bac3f9837b2b511d8eaa587629b5f361c6d78d451b9710746bb4daf9b5e55ec6ae4daf9b0e104c6a24d8781b632bc0ca81830986152c6c395c9251a4b4405d8daf1956) (q (ReplayFast.packedGroup 6 0x546625d82e50b2e546410657adaf5a4852b68c4fd2da15f561a3804f0e8d5f4e01f8320afa31b44ac294bcaf9f15ec1cb57cd8d761abc2e356198232527497096132c315f2e2b1855f26415f26a2794512f8f1ec43ad437b86f603b2be2c6e125ad549ea9381ccab771b4cadd57bb861a5eeabe1c6d30d9e307a543c48b08fa2a1abe0cc89191e121c55f57bf967e2d1c2438a5caf27122cbc957498aa616eab42d6852e9246b41a691b6af0b147cbc2572783465c9ab2bc6692cad5a6e311969aa83b165ca0e52fd805e4bf2bdec5192be55ad637096b4893b19a424e56458c525912b09c5472c2552ee33894ba9e9f14647a74ecf89763b3a9a6c4c32699551613795448def042c37b5751aea2596ab13c5412c4d5eee29f85089b5336a418a57b98a6e148c2b557b18af20e5a947d7b1251e0f3462857b7a14e442c7a9915524ae144c0fb962ca2cb5d148b257b58a6e16aabd9c33729395ec69478c62af5f01ec2368142ae9b5d34547554d8a3e553279fc4151e7d5eb693a841320515ddebd697771f255eb6208841d1f11079602581e4af5748b4927835724395ea69c38a50af1b06d49a04b01824e0494580511daf1a07ec0fa911ca6b715040f648178aee4d6c40b579faf3e2cb2bd3c5710ae644c2bd2cb0727a22c7abd1c51306ae0124382562981d658a2bd0d07903ea43ca98cd3192221446688c81f5217d5e7e59583d316495e769a8936b2bd15e2e0868428a23f5e2c88f81f521915e2e0fd978aaf37471c1af91d8af332c6458f83d316415e5e04f80ba9037206c9ed5795879e0f6459a5741ae8230a240dc81b2e7d54de03b95369e2f3c1c0fa8f16af2711f452d579183ea43d2985c04b26155e3e78381f91ded5e3686181f920793e368598f8d082a431a81ad09f03f240d2bc5d04103f24322acbcfcb1fb610447e85425ab2e5094af657898a264a22bc3d6bb03d943c6878903103f241da878c1fb03ea43c2bc2c5170a224322bc1c5130a32147c90957818a824c72bbfc54104224c72bbec52f03ee54ba21cc43908f14756bbd841d08264752bbdd1b1082a469abbcd5f721b95dde20990b8aebb07d4bae5033a10e07e48195775a1023e0420a908aaeb707d4bad5773a0e607d4876460b879e2cd2301c60b0c064e52bb8c1fb214d5dbe4b883d912e55db646988b327462202bb5d3d118895da685381f522155d9e87481f520dd5d968e581f921d15d8e59683cf16495d868d2835d23955d7e1ad8fe4a1b7436c0fc81fb2059436e82981f521b5443e887973d83f207ec81b510fa15607d4887567dacfa0d7cb9e575d808e1c12badc0470a321c16017870503a55d661de931eac9b071cb2657218bd25c82a8ec0712a395d5e28c81d2aeab147cb1654578ae601c4a2b8084aea7145c99e51038092011c88156ed834a5bb2ba8c6d32b615d3e6008bff07b22fb29e6c6d5279a4f72ba6caa5079e2a72ba5c12502a55d26b42835906a6468ab76c1a72dd95d1e28c87e2ac9f1b0429f81172de5387680884111fc5302e09384811c392fbe6058bf517de2fda605cc0b07b2593aba2c5132c595d0e28f94f4ae830f4c610573f8daa16f2b9ec35b22892fbe1e98beea7931b4c9e4414f8336053ab9dd30f25155ce63e78428ae6f0e1c1e245b98daa16e440d93daae6b05f40c680baae670c34185836aae63197c09286848f5b1974093848708b91a163d68684a56750fc959943aae5f27a41e689e4ae5b127c1d6572b87aa2fbab94c8392981078e02581e28d3f123c34f5727834a066c4d65709833603a4b84572588fe2a1ab91c1ad099d5936b268026884303bc2fc8420ae43035c203571f892a1a62b8ec35123615c6e8fd8351244d5c66ac18a14acdb0afcb36563bac764b5ab8bc3df18015c560ce822b2d555c4e36795ccae2305ec26d570f86a248cab86c3cd146d552eaa58a0eae170d54847568b8d761b04b45570984565aa2b06c6c90d8e1b0414a81972c1a593636486c7019e59328ced0212186093c8ce5707819a03eab82c53f069141967c8825320c95c0e5ba8b67104a2ddab80c0a107893f261288fc8adff027402b522f80921ff601787fca43f487c1af8355245d487e90f835724ad5bf65c58b8708fe2e12b7dd1ed23e60d4490f56f9890a3052b7bd1f306ba495ab7ac6d32d595bce29f8340ade306d426c56e789da5b9ab77ca8d090230625ddc10d02162eeab48d6a12d215bb60cd8a88add7146493f56e998022ffc1e98bfaadcf13bc2d556cd833e5b34a30814cadcb15e41cd55ebabd6271ab71c9cd079a2722b2cc04f06894f069e09658adc30d241b856df84524c32b6ec01f01f55b6e0e389412c2a24bab65c0eb091e1b3cb56471fad961c7ab6cc12702f12fa632e8be8972311fc5c856d7879e2e32b6ac48b2d595b4e29b856aada3006c1a256cfa3160d547e056cd833e0bdab65c1270dfd5b2627c84ff0b555b1e0749629833658a417b56c581d6069424782f52c531dfc3c187210e5658a2b61c17d08815b06092952aad7f129473456bda9f21deab5dc291051e045498e56b98d761b0412096b3ad660a52a05c48f28155ade092935ead6b1134a6856b3830a0ad2b58c0eb2d595abe0e281c7051d5ab60cd84cb0fd21f9c39093232c5358a408e53c589724f1432e87d5105d5aae24796a9a9b20494a4556a7805e) (ReplayFast.packedGroup 6 0x328c12682510202032c6594dc1897612d46e0850b0aaa142c0ea824d04aa09446948ec91bb51ef61df96588aab12ec25a85b507c21edc3de88071002160c27185548fc31f04291832d0fc23372768c03f0836348a75ed3b707ca09349518d228fc3148c6b687e11d9a3af49db83e5049a09446918dd71d9300fc3d24ebd897612d46e0c73d0f7a02dc1f147e19d9a05143f08ec11b7a1cf43898f849b7b0f940b28d228fc3051401a84b7096a1a0424887e10e2a544c6de4c9f896e12d424d84a1187d1f066e0832d1976350c3e080b7006a12ec25a83e30f7e1c5464f4e6b89a2171a728d2b10bf24eda719c57327d136266c48d989c1312ec25a85b507c1372612a92fc86ff12ec25b837e9b830cb43e08dc10f161edc25d84b507c602dc654850b00c653d26e0c50b103d36b62308e61103e1e249628d859d4a3b326bad5091ac134b601e8d6e99cf104474d47c186b61f041aa8e0c98e7105468147c186b631cc70d8e2d1a8632ec01785cd096e12e405b8ce70e6a1cf43e0871307f200240424ce7a76e5ef412881f51bc637249988d8498e70d6c1a58c731c3d327eaa08dac98e713c4276842f068e1b9e00c9378865b38241968e3318e61b9c69684bb096e37047688c9f0f6a1efc3c992c50e2a36647288ce7016e35d475e837f1cd53af61d088291d9135d675e81fb1ae93af625d84b9162e2c9419b8b269d4b12ec25b857106f9327e6e08c9f1da137063248ebc9b3312ec25c8d98993f31cc25a84bb1b810cb675e8c731d4a0cb463984bb097212d43c4878b0f261edc1f08c9f1da20d94c1f4ea5abda35d2196cebd065a3b443248e08865b31cc25a84bb0dce34b401d8ebd065a142c18a878b0f6e37061f08c9f8b6a3b5a196c6e71a5a0cb420c8ec8865b1b9c6968c7308263a9425d84b7097212d464f87890f161e4c3db83e10b5a3b5c2da8ed11b820cb4728842f1872124c61b432d897612e419685290ad5370625c84b5184e1124611437f80e60dfa64fc6e71a5a31cc01d93551dad31ce639835b1c6531ce1a586e71a5a12ec1af8355005a3b447288ebd0a4614ec95b800d068e339c21780b71d4a103c6bd8ec907423b5cc018e6a8dcf3b5cc1e8e3318e63b4429186e71cd600fc25d84b7097215c41be879f0f2a60e4c2092b698e71b9c73584bb096e3b5c2b8837d258a201497846e7b07a38cc01f86e707423b5c19397d329fa142cc218ed1100e16d49738dc08dcf60f4719803f097612d476b86e72fa64b0c1a585231da216d41f087b50f263af425c83612a163942373c6e7070e31cc75e8ed7307a38cc25d84b9096a4ea476885b5193e0d2c1b083e11ca21ed43c9950a993f12ec25a9839186131ce76b8ec9307a38cc01f8c7327523b442da84bb193e59fe37093e4993f5c1c07d80c908ea040c35786bb0b8e2abc2478c7a98e71354a6d84d70d5e5c1cb3246e79d7a1b9cc1e8e331dae00fc25d84b709724ea476885b5193e31a4639844728ca5b74b8e4c9f9dae60f471993a91da216d437384b70972327cc228c7e993f3b5cc1e8e3327523b442da8ce7088e6122373ced71d9260f4719803f0616036c64f84bb096e12cc0b686a1097212d463e8c71131e0e2c94e8ebd27523b442da8c890b3a171c35886db0dce322c60a848f05ee2ae43bf815902be1f240cb8423077e59fac25c6e509a9612625b84b5307202dc61f8c4129da286ac23cc291842309cc22c6e525f1610e1a5983d1c6612ec25c84b50f2a1edc1f085b51da261061b1983f9ca20124197553f809254fc197583d9aea60e425d84b52bda1e2c3db83e3016e339aa77c4bb096a53bac1dc1f52e8560e61af835b1da238cc9d48ebc80eb4af403a820302521baac1bc5d7046560d62b88382b06700ac03558318f361cfc701582f86c60e84b80582d8da61332be3c0992f8d60ae1ef83d71739205e0e08816ae335c6461383d5184160a62ff860525a1609e175861f0d95607e02a981eb04b158c2af8508a0b318743264fbfa0b209541288fbeb04701944df582180c62792c0fc547068960763128442a0b33e041299058b037178c122581980c6294aa45c125291650ea2f0c5e50bc21b2a840c40d210142ce20890b2a9df57b43dc83e081bf037ca7758178a7a07c2c0aca1500c62c5a3dcc7b90f19604e2ed85d90d95604633582b4a77f15a42e353978d9e12242fc865f272e131a6fcc099277d37d66fc8df5032d603e0ec85d2b01b0544c05d3230efa0bc2963c6d5035a0f6496358098c36186428458078b220f5c2de5805866e4b8c0c683c8b0070fcc96e95a68e471c8c9ed57ff8ac25ffac00c6690cca1ae42258e5f0c0a597c19e9320a12f1b4c84b57ff8ace4c82bfec6d90d315fee19b94b8a12f06ac1ef84ce9df33b641298ef8a08b425c82257f98bfe397a757c2a31abe07dc75757f7a2ea47741289072afeb187422157f387fe11e2bf8c6e12fdf113426a57ed8a464adabf5c4f709fe101c00c8344afd30d04b7997e78a861b2ab8ec3a9073e13bc95b83ac96ab16442c98b54ae1f5c3c90651bbae3a46eabf2c40b082e49d2bf1c1c5042d58feb1f97e113ca0f3c4f457e187ba0f5c5c0563fac7e2e22befc1a910355106a208294afbb1284a6d404f809e0d0abedc1a905ed5f6627892b6afaf543ca8952fb83521b5497d82f6af8f165ca2897c70419))) (q (ReplayFast.packedGroup 6 0x2cee2ce874692d725ac2248b3b066a0cb465d8ec11936105c7134c9b96760cd465d8ec1193607541968ed1258532ee64d81d51afe2cec1968cbb1c4612ec25a8c9b189e12dc62e897112d62cec18781d5065a10bc1fd92d1082e0f2471e8cd69c47104420b8e96997732ec1968b3b193625ac25d84b5189e388c7168681081a319470d8e69085e0f2471ec0a126a525ae64d84b9096a25ac62b4ccb80c62cf24b5c44d1c7a326c59d830f066a075419684b7096612e46cc896b18aa308c1c986e10c62136c9e58181144a0f7462c859d304a19b43654c9b9936332c1c38e3d967612e425a84bb18d61134a868c2d00ca28ba64dc4491c7a332c1c3838d1676075419684bb096612d44bf86431c92326c7228d1f9d2e104420a8e232752347a722c30f1c89392625d84b519960e1c2258c311c7a190c4bf838d061e075419684b3082e103420d8d15192a386c722c46b07f63a8271ecb3b066a0754196844b1b311f8620d84150fc239126e0ce49069a389a6dec0a1079135d625a84b7187e12ec6388c8907ba28fc050856b2da635d2665cb3b19962e3a68ad3a91a2a0d542178d069b333b0420b841b1acf389c6918d5b807e4ada665c4b7096a11242258c3f096e12d40348b3e971f12dc25c84b518fa2e3c63f94ed147211340328c36971f12dc25a84b918fa1134a868c3707ba28e259dcccb171e356c25b84b9096a31f42268c3700d22cea6adc4bb097212d4249838718d52e3e5c7832d03aa0cd46ad84611ace35fc673834b097612e46cc8e1b1c7a146ca9f4d99865a0cd45c78d5b08c207546b38d7f082236626b3cce71b820db2673c36106ca339c7134d5b9996325e25b84b918a92e3e66584b709722f7c5c78c5497bf12e425a8c56971f119c2308c97199611ec0ea832d09a2125424b830f097612cc25c8c4b12d6316c54f83930bf22e3cc0480eb17be4b441e481930d952f7e0b684b90bd608a411e96a917bd325e66584b7097212d462b8c5508d2119c2308ccb066a075419684b309a6134418f8d5b077e0ef46b38435032e325c64a4d67896614ec2a18c9d0d95356e25983412fd214ec64e4ccb9996356c6b383a1066a389c6ccc6491bc535d629d83c89acf332c25b84b508920d6c696c44b187d340e20e8d14999711246654c978822325a665cd67065a075419a8d2d1a06366423084111d36332c18784b512e235d475e8ec5066e36f2762c4b506b6309a75ec4b526a5359e19681d5066a34b46818d671b33119c230830f097612cc25a849309320e1c4bf8c79083a10442fc8e9b192e34545ce8d751d79340e23384611a5a0c3c19a81d5065a12ec25984b51b320e842498499070e389c64a8e1b12fe31e420a8d750bf2340c5ce8ebd84c6190c2f58ea1abbe14226ccc4491b31385e00796dc9b33359c6cc832d03aa0cd42308dc1192a389c2338d2d061e12cc25a844b1c9a35d461383551c2e3832726d76f12b5385e1de92d29b834ee46bf8e9b082a348a6ded73508893666225846703aa0c7c6b38c95096616742ae4d758a7218842844d2d9a5a0e341c98d67897612d42248c4e9ab711246a4c4b7096a3172696c4bb096e12d42248c710f6b0e2462e4555885e1184af384ff08010f8e10d9612866b0d7c19683350a1e15521bfc6810b090cd6196850f066a0dfc71683591d6e105c20e84111d8a34a475083e3085e39346cc87930f1234b418a43e3819a100c23083a686ff338c0ea8eb706be0cd419684bb096a02dc1f187b50f264b146cc837f1c9a399c1b083a1256e3b1401f841b1a510f8637084d4866b352419a81d51d6e0c7c6b783e1016e338a6a4c335065a143c25b84b91c5a338c01b8cb308220c5475b8e671d421e2420b87931d8a36642308e4d085e3152659c03706fe4ba418a47b98f720c521c2c4bb096e01dc2bb83848f8312ec25b84b9096a31f419b8c708f471b74a68433583aa0d2c1ac831f1c59075619687c10a46075419a835f1d990cd6291835f066a3ac237cc6dd09a90cd61af834b0a4613c419a86f91d360c0419046f986960c84008937906aa10bc72443358a460d7c6b684f10a1612ec25c831d0df20e8466e8ec1006a10343408e9b0f461cd439e87390f261c4c3ce85870b0a106c27183dd1a460214a848005066a39223d1c3e5276e348c12695028df3398475287a70f464b1439f86f9100a32cc74d8d492ac63b026a4ccdd1b7a3af2659c4b70972173420683f91d82105405e80c51a46375c0b28263020132a620d8d1a8fc33a5c2178eaa83ab1f0419681d50fc1327e36f85c68fbf1b7c3ddc61d0c95124600c80fa87c312e41b08e4d005e07ec70b41d583aa16d46718d6f006a32a40a281fb016e12ec25a83e30f7e1c2c38a8ff33065075628584bb096a07541f087b50f2636642aa8e4d06c23ada0eac1d50a4632fa0eacca9028a142c25d84b7096a0c5c1f08c9f0f7e1eec39f87df196615546718ec5092217e40ea4cb3896e12d46b78d670d021242654c52309e212ec25b84b5196635bc65485b507c21ed43dd8793258a1f7c6cc837f1a9235346e08cbf0742359c20686810922356c0a58d7519d937061b08d60997f12ec25a9846996713c46e08cb3002200fc1808ca3199609549bc92fd0e6a1e4c6cc8cbf085e3342659cce30b6a12ec25a8cb307c21efc39f92fc9bb71b942e34cb384aa) (q (ReplayFast.packedGroup 6 0x2f2e18884b7096616742f083c9080210dc19f896f1c452d8e6128a2707ba317a518c7b500c228c4520c6e129a128c63da806107c21ed44b5806103aa12ec25b84b316c64b5c0c08a41179628c40328cd6979716745e54a418f6a01845b1849f094225ac0ea84b719ae32ec5204cd7a5ae06040be84bb096e12cc25c8c37185e1874bfa8bcb29be192c19f86bb269932ee0309343096e0f745218a0d2d8a26da520cc4100ca29025e5c3110bc20f243a38401080e0cfc1c480230a112d8e37087b492d701840bf97c48f6b12ec25b84b518e225ac3da80a1147e12d425b8cd68f6b12dc25a8c5d097612dc25a8c7119761d1c25c8c7d0f6a10dc19f896b131e0c44030833503aa12cc1c485090bca3ac42b586df0d96609c59f82ed05462f2c0ec8b62997712dc25a896b097631c4030833503aa32ea3dac4b5096e25ac25d8c710622018419a81d50f6a0f2465dc59d2da63ac23dac4b5096e263c25d8c71097231f403081d5031a607422186c10c420f0c3da850892d712d425b806103aa317425a84b7097631c43e084b918fa263c18895e312d64a7418c836a92d7607497186c10c420f0c342c3890a11018625d84b7097212d44b5868500c231f46388cbb085e0f0cb80859d147e32241ee8d2c997725ac34284bb096e12d40308c71097231f449a87c119761d1c0508ce698e731cc6818e1a98e710446394ce7896e12d451f8cd780ca30fa665ce9b082210546b34cbb896a018434284b712d612e463e84bb18e224d43e08c3f0b3a32241ee8a3f197638fc55c4cbb896e12d4342806112d612e463e84bb18e224d43e0859d066a0754196814519760b5c5d480f301fa35d46914cbb896e12d455c8c8b0956123c68f8d98926b0f0c1e286c10fc30634222406192d60cd419687e100c224d46738be187860f1435d818708f124d63f0896b19760f0c4b587e11976328c188868503aa12d45f08499126a0fec4b892d0997701841a58335065a0d941b08e270a36105c6d68ec0926b12e425a893519452f8603087e10d0a25ac19a832d097212d42258c850bea2f841b283611c4e391420b8ec097c312e425a970114762e3e25a84b9199501863f0868512d6075425c84b500c22f841888cbb19ae32144cd8b8e99af1f844b5868500c22f8465d859d0622075425a8cd7194612645ef8e4d171d335e4b587e10d0a01845f08cbb0b4a075425c84b5085e0d1c00692b718ae12641d14cbb897212d43a383c3030e10bc64293ef18ad2f8603087e10d0a25ac0ea84b51a2a32ec1868be10e8e335c0c3899b0cd211e25f0c7e112d61a140308ba3096a2f846238499184d2f864b586bb08f2343c3f0868500c2345465d8433061a2e8c70884b51a860f745f084991d2e291a5f0c59d0d7611ec34281d50d4e05cc0b684b51c9a12c45518be125a20b5c2f58b9304525adc8e887249a8725ac3f0859d0d0a01845d184b5191e12646314d15974612e425a8ced990a24d624c8c5680c31a14227896b1a2a384419681d50d0a1f8467685f9096a32ec1868d4319ae004c4ad8935256e25c4030849b113d350e4b587e11a2a32ec219830d1c221a140ea816d096a1aec6878d4312b62a5c5ec92d10bd608a407596aa9a87075434287e112d633b423d8d151c2232ec18684330d76343c6a1847907ba35fc74bc17b2681350e2ce86bb02da12d44cb8beb1a862afa6bfc6bb02da12d443b89b91402350e96885eb01d635fa68ac1d512d61a143f084b50622113c21783fb07865c042ce92d112b621dc1ee89969a170f0cb80859d14760f746414ced9746328c217844e99470f0c1e286bb29052e8e23884730d7652323f0c68512d60cd40ea832d097612e425a8c6b12fe2604225861d194636643f0847108e6326c0c2853b08891f8619681d5066a12e425a84bb0d0a31ac5d18c790896328c6cc8c310bf225ac1f483fb19da34541aa87e099db12ec25a93e117c630c44c0897f00c22ab4a008671304a0e949474061891e0182651c4bb096a1a1425c8c6b065a2e8c63c844b186217e44c0897f12d60cd40ea84b308f6328c21783fb08c633b46a1849b155a01845f182e91a16370432195df0ad5342e9ca855c80c303ac0304ced99460fa425d84b50d0a12e4635844b18620cd40ea831f256e00fc24d8aad01d634546914ca388f612ec25a8685097231ac1968ba318f2112c61885f90bea25ac0ea816d0d42350c24d8aad01d638445f1973100c24adc01f8ca30052342c6768e3da4364eda708c141283501860b686a100c25cc26a1c4b50d0a12ec6274ba3897612d4342833503aa0cb45d18499189d2e8e25c84b5097631ac22586691b32190c34c4b8f87f64b42342c96b08922e3c3428e3d097612e46378eb318b51a163708b8f27b211244b584bb09721a140bd817f09a606dc23b86bb0e8e2aa4b628c048d0b11243708b8f27b2136c249868509722a7a342c1d5089a2e3c249831f08f611244b5832d01d617e4353817302da1a8425c8685184601861ad806100d2384475287a71a861cfcbab4b8f88920cb425b817302da1a8425c8c55171e128424f8ab3190217e45d182cb181e1a7c724d32327a538f636e8e3c9c8b0d2c19a832d06ca339c6d68e269c7b1254b8896569c474c843654d7f84525aa266bc3c30e8e10bc19f8187193611e265dd68b0785326e33686710a11) (ReplayFast.packedGroup 6 0x3141fc87c30f420e146db432d8d825a842d080612cbe0cdc1de832d0a4a4adc00997ba865b167403084b7065a4b442908eb7066a0cbc1be8c4086d306cc03084b7096612d43a383c906d20cdc19f81d5065a0efc29085c7066a30fc26a94d127062d8c24f83fa866b0cd470f43fba68612dc5f98a952d8a310a1dfc061061e12dc25985090af60e246a494d125ae2d8c0c092db0b8d0cb625b8cbb12ad07561878525256e0c7c0098684836706cc3a383c9070e0cdc0ea831f06590da6c0985dd077d0cb61e4833f066e1d1c1c98387061e018425984b5065a0da4284849d077f17640c7844086d332ec4a5432d861e1774230850909aa25c20eac0610a4a387c0308eb70a420cd465f85b51d6106ce03084b503aa06cc2928521065a0e1c23083bd09aa335c1b48c2686fb16d471341b380c207542ee86c12d4216842d281b30a110cb603085250a420cb470f832f866a0cbc7528e611a9a16d4a77433586b23ac2197d2c50f121e7c3db8e092bda35b2196c0610a4214942858e671c5a3b341ac8cb319c507563608bcb0f8106ce35d84b5036606140be92d712e20e1c21c83c48367004c2ce86c90d761b0425a844308824b8c1de92b703aa3acc4ad899707ba21dc0d9941308ca0e920d9c4b51d6601842f686a702f606cc23b93ef128611ecbe8899a83ab25c44b9894b29a20f744354061865a075419a80610f6a0cbc1df83fb25ae05fc21d837d0e8e0f147588337180d127664d86cb0e8e18841c9850888770cbc03083fb0f6a135424a849327064d0c25d8c5317f65b1454e43ff8d661ac4c0243fb8dc20cba1dfc32f0dc20cbc03087b509aa124c9c19343077e05cc0b684b917fa2a7caf794610d3d0efe19780610f6a135424a8493072b12e462d437d872a3452197c7b500c20cb421d832f06fa34541df83ff066e10141fd8747066e12e425a859d0d661b0468a83c716c2193c59e9613093a43e40ec8bc7052a0a6c0be9341044d127625c84b5093a09a45d2449d897212d412685f9190a127407e43fb83aa01843da843b065e0efc18880a107f60ffc19b8b8e87ff01841be836b08750efe19680610f6a0df468a832f17c20cb403087b506fa34541978ba308f631cc06d843b03aa12e425a830d066e0ce44c48c9b077e343c55a8ced097212d44c4816d1c221d1c5f386c125a25a3cb54437d86fa0cb40ea80610f6a0cbc1ca843b066a3ac41b183c3078a1b040c680a501524b8c197830b08761ed40ea84b9096a262496883ff004e0c6462b43fb897212d443b8a3b066e0fec673437d865a075403087b5065e0e541be8ba327723344197843b00c20cd425c84b51d620d8cc1780b70f8228ea1cac387258600fc6548eab08c20df668d84151d250cbe21d80611a5a347c21d8cdd06c612ec25a81d5066a01843da84b918d625fc4c08395069612dc64d8d4307f614242b68e411cb6012419787970f420df266ec4bb066a0e547308cdd1d9a02dc01598029a8711e40c2843f06c63ac21fec13d004d0e5603083351d62075468f84bb096a26044bf84b918d610ec3da8061065a0ff41fd8d2d0a120e541c695309a5b12e425a84bb18d64e34b9a8b3500c628ca1fec43b1a3e0d8c25d84b5097231ac030843f2e6a28cc05b8cd0872b0ff41fd84610a120e54013803f19523aaa68fc7b500c20cb46818d159c3e104420b8e9308c23aaa685c21b16b9340e25d84b5074e313a5efc49b189d10ee03084bb096a10ec6188bdf19970d547204bdf97be018419a853b1d612f7e25a84bb087630c41a2800d00c2075495b8cba88771ed403081d5096a10ec1888bdf07f6332c4ad92d119ce0cfc64d8509072615f2673d2d107860f241c9818d303a1422665c43b0f6a2f7c1fd831100c207546658cd7063e4adc1c3801325a20f0a66bce1f069a3902665c43b0f6a2f7c1fd831103aa12d419f8ccb070e0e4c4b8850899972f7c19f843b0f6a0fec1888061066a075425d84b719964adc00985090ada3ac472d8d611d6e3d3c1be4ccb80c232ea603c59d2da52f7e03084b9096a30e465d84b9096a30e43da8bdf070e332c030833503aa3ac429d8c06999712e425a8d0a980f55a41a3443b8f6a12e425a843b180e0e1c62b4cbb86b6387a603c7b5066a07541968c0708f2061c3a3859d2da6332a603c7b5097212d421d898913160cd40ea832d0d76326c1e1853b199510ee3da80610f8210ec3608bcb8d760ef4a738440887701843e0833f061a1ed40ea84b5179606343a38387087625c464d443b866a07541968ccb00c21f045e5843b067e12cc0c786cb03aa1b7c2b54bcb80c225aa1dfc187077e11e23e0c43f087a063436083c88f6b2f2c3da806103aa0cb425b84b5097231f430e843d0f823a4c20884151c3e356c68d4bcb80c212dc25c8c0719762f2c6404cbb8f6a018464bd7c50c3a5b0a603c0610f6a1b7426a92d7093e05f464b896b8c3a11023dac061096e12e43da896b180e320436e84d5181f127c62a4c0780c21ed44b58bcb8dc228c69a184b9096e303c9c18ab314624c8c3be95ee946305cc0b6869e92d701843da896b268612ec25b817302da28c419b8c072f8a1b840d884d5155611ec075980c94635f140be97f492d71ed40308a310dc24e0c4b584af09a925ae25b8a3100c21ed44b58a4116c61b8496b818103aa2f2c25d84b71899))))) (q (q (q (ReplayFast.packedGroup 6 0x209219ec48529090a5e24294b1281a20920d9c7d50f9905ce38f811c82db0bb42d386ca822706849eb4061897601840d984b7052e044c25c844918d1018614b8113089a044c14b844902260cf42498821052e06cc03085ed0d4e12ec0b9816d02ee1a8425c897b12f230b460286e12a1a18f49f28a2f15520f74b51838518da2e6463786030b8d0cfe29d8340867b0a5c08981b3097612e42248c4a852f044c19e83e109260184089833d066a0cb40d985ed0d4e12ec0b9816d0d420a5a19ec061022606cc35384bb096e05cc0b686a1067a31342f6849f094231d41c28aaa867b0f840894335892e536a14bc29715390cb636e849509a90a5e1c28c52822706cc030832d022612ec25a8aad0bda1a9c0b9816d0d4203ac31f838518f2181c07e8cfc82270cd425c84b5097606cc635844b0c3a0cb455680610bda1a9c0b9816d0d42044cbfc8438822712ec25a81b3066a12e4635861d02260cf41968aad052e26044bf80610bda1a9c259817302da1a8428480eb067e3244691838518f2199c63b85b51a510cfe55685ed01fa181c21c413f827e0ff219ac4b5097606cc61883351976018431e81b3067e0cd60d98113303e12d425d832d155a0a5c25c8c6b096e31c403085ed0d4e12cc0b9816d0d424adc00683452b563ff43128335264e0e3c1fd86cb0cd210e61c28c7887f718ec030438fa1e22cd219ac1b302260a5c95b800d1ffa56ac64f8a34822712ec25a81b3022630c466584b5036612ec0898c31065a2ab414b80610c7a0cd407592b7007e0d54683411383660cb4030838f07f612d425d84b918d62ab4bfa811301d610e467e863f06e110e601f80fa87f712e425a84bb089631aa1c7c4b5036612ec25c8c6b08960daa196c1b3097612dc25a8c7117be01840d984bb096e12d463884b918d60a5c1fd843902720cb461892b7007e4a7c0328a32865b25fc4c0832d297614243128319067a112cb48838f07510fee0d984bb096a0fea21cc4bb096a06cc6274297897612d40d980610a4a0a5c1fdc3ad189d0a5e03081b3097612dc25a8c710bda1a9c0b686a108f6313c24d8499052e31e4ad08c08852f06cc25d84b500c2148429283fb0872088c63b84b718e21184276821916ba2cd4b3b843b0b6a3a6c6cd8e2703b2104c5e28dfd1a460a5c07e443b9d9a35bc0fb8d9e8873018429281b31a050fee03085210a4a06cc19fc4bb096a0cfc61843f9957e0f744dc41b38366018431c863b1bed0f061b0832e872b1f841e4437d866e1f02196c5db0bba575a0eaccc9105906ce0d981d5096e12d425c8c7d00c20cb455a8395174a03bc1e08c8525325164648837c878319e425c81d5096a06cc0308395065a2ad425b8c7d078218342ed942d18ad0f060308525096e12d425c8c7d18ae126c1d64395897212d41968ab5096e31f42f686a702da1a8430382cd190a30441ca882d0f0a0bd21cac68308f6315c1c383a886fb12e425a8989131612dc63e84b30cd260a41be432d81d6051425c84b51312262c25b8c7d0d4e12cc0b9816d0d420cb464286693052181c07e8c9106fb33f431786ca83ab06cc25b84b903aa113426a938306fa28c46078c8086fb06cc7598495072a06cc03086a702e605b435084b9153e0cb62f6838483ab06cc0ea837d03660184759832f065a18f419f437d9d6612e4611432da7b201842f686a702e605b435084b909aa125465d8a93070a30f20eac1b3096e12e461b81d529a2019451c41d5896e06cc25c80610bda1a9c0b9816d0d4218f40ea8a3918aa4f94a138ab3070a32020eac1b3096e12e41ee92f918fd06ce0d9817f031a064c05081d5065a018425b84b3096a28fc1b48c3f07ba32242ce981306fa0efe31e85c686fb0da430e80610882101c008943719750da630e844b25c50d6629085c6867f0d7c1ad8e2683ab06cc0bf81d5065b112496b41d583aa06cc196861d0142064c0c684b30d960d64186833f066e018425a8971193614842e3956f184d0d66222846b07850d4e40292e6865b07541c383c30366064c2598061302618743658671067e0c3419b837d070e0e9a0eac1b3031a061c03085ed0d4e05cc0b686a1096a1b0435d85a50b420f0422184450622177422584490c7a0df419a8c27285a4fbc1fd41b38366112c1b481d50366018425a83bf085e10cc1968747070e309c197863d06a6389c2e38e2d0b6a318a1a9c4b306b23a6c64e840b0d96119c760432d83aa1aec0d98369077e10bc1de8ba31a1e1684186835300c217b4353817302da1a8425a863d07f212641fd83a7065a0df21fdcc47070a2a5a1fcc971305212c21dfc061096a0f141c38c27065e18f419a4385891e521c34f4369889206ca197c525063d07560d9832f03aa1d1c1e2844906d10df629292b7002614221b4c5a100c212dc25a898f2f7614941d38c5c83ab06cc225832f03aa06ca1a9c5a5067e0f2219acdc106b20d4c70641d580c212dc25a8641089218f461f833507920cfc0ea8dfd06b2378a19acc3f0b4a0ef40ea9684865f06cc03084b7096612d4197844b066a190431e8c931bfa604c1a983bd1bcd0cbe0d984b7096a0f1419b832f066b112461f432f80c218f4196c0610bba177c2e4835f096e12e47308dd71d3603141fc87c30f4236120d9c061096e12e40d98369065a17242ef85dd0f820ef472d8e931ba2) (ReplayFast.packedGroup 6 0x16fa6ebd4a928c252f26ead5012fb5374630f864e9b9f067c09381509b8f197436886829b8352d4a6c4dbb83161b2a6dbc61f051d0d4e95e83529b5b06f428c857129964baa6d5d17504a2477226fc03509bd141e01785192afa07421e5c30b061a5becb9983cb0a0e36b4279973309f636ac45f4dad9b5a22fc6dad11703ea42f26d6c8bf18e307ec0fc903a8cab556caf443cb98e20a64b9988bf061a0c3c8df91b52ee600741e5865512a531c6b99830b18e2420c45f830b03f636b49044c71ae6631c418890b1082241cc18890b111fe0be449e841304b622fc3b380630efe21a494593f312ba53a44b04c71ae6622fc0fd81f51b5a22fc88b801d1ed2459c102806318e136b627984fb1b57562c6cfc06310d1366e34b860c9b33145c2c18fd3103d365e35c86af0c9d078e29a81e29b0b43ec906901f082649aa6bfc30d061e5c026bac0931adf06ac05c4d6d835652bc266493d927a0c2c18783a69ad30c341878d2290cb086c4324d67889e25242224d6186160c3c25283aa9abf0a140f84929af1e07ec78b4875861a0c44085810d125253044c5484f891611f44278d2910e9219610c88649a9b0c3c18884249a9316449e447aba7fe1eac3f74d4388961874b504d4181e617e4a054d33889a31da45bc61d08925a821e5c5a9061a0c3c05583ca90cb219403188b69a5b15a41b64d2982725262691c59d07853486a2f9421289d08de11b82069a3f574441c80d30205346e30f828f27565aea68cc5e508011f7e2b4844b0fbd34066808b2a9a2b123c5514d0f8022003c0ae81429a0f5e4cbdf446b8d9611ac61e4d038c121942680ca5526362cba67ec3d3163133b68f9925b083a4012673c1a109024e6a671d00d0826494a66fc07b073d33761e68bae8fab3efc3ea4cd989122cba66bd31b134533462ee860c999f407c7c582511f89332e35785ea99931b643294cbf88c212aa65dcb3707aa2d1265cc499020532ce3709382995317742034ca18d821acc3294c9daf065e14844850d210d32662ff86050a1132561ef872695571b8c5554c938a8618741a44c91806e0c52644c61f05293206050809b073531fe01b85110a5e54a263bc6dd093e1352639cf0702963e3a638c03700e202143868715257a1e4410084e1062931be2ce970486030c84180831e98db068424084cc98d71b8422494d098d318a4b3d4c5b86ba34ccaac47d58faa422a398c4612e4113aeab3951087eb012418487930dd60fd4a8543ef809214b4184802b0a1a0704038857309d61cc43ca86fb07de542a62ac57b08ce0e72626c563301130f62f08406986f119cbe74c2d8a4a1832607c461080d0ede04a819f05be12ec9ed95b70f065b643c088150f061ec438d86d50352601c2c880950a1a0edc05c857100fe161c9579834980b5ca49764bfd89de13fc3064be183f6591a0c7cccf1b6a01c46af8bfd006a36746af8eb5031e064c0c0818917c25ef475d8eaf0c7e37d25fecccf0d7e303c60282e705d2051416e86b70d323aa40c78193030206240a58bfd1a312f865f093b6981f05146678c0505ce0ba416e86971d763ad428a86791abe36d45f0857327d52f8660282e905d62f82602c1810312063c0c98c0504d237d2602cccf1abe346401c824d05da0b9c75a93b70a321cf439c87130f3a36d403892e728ba02125fed5f11be92fee126867905b92f8612a82511a32527c6e74bdf8f061ec41eb8591012a50a41d44bcb8982514a5e3c5e304952f16107931c97470284b9a85c097330b8c085872e82a71b44093848702a52e3e266946708bd2d8e226934296bb0cdcb804ab589da13e43064ab38c0e1942555c29b1477187c3294a398b2628ce369909707be56c2518c46308011c7e28c871e945f4754acb4989ae4253024adc93d1276009a4abc0c5306d1f8606295948fab3efc8c1824f1fd11f0e28b85110a364a223e0c03726a91ee601b8cdf01051ed601a92eb2a1e020a3a1c0370f720f9a38fc0351c79081e30f829083c31d0c0f041df85ce0a8c64a81bf1a821c7c12682d505ae36ac65c8e2b2ac200d42b993b7269e1cd439e8207257a1d7c10187b51c621f046f082691a0203046d2827503be076437d8883116a23840a482f10cfe5af23e0c7b51c621c7c17482eb1b8e33c41318e19082a34023dac71f04d6378238fd4ff1bc11c0628c957d2f791bf629785588d4f0ba4175825f048512ce2598d688d0b5154a894667838201c43754621837e4c2a301c3b1163117663c6879d25cd16561ef8b34896733642ec8ecb0a3a12cc6dd86672c5912ce6dd80710c0614743108035037a326426084b3098607d40fd8d97270a391c18286670d0a02147638e7d0e1a15cca2b870126da5e7403a87f30cfe19ec9db822d0b2a14c496446a1a8fe207a2ecc5d90c431304261804700921bf22ecccd91b7601c43108e250a4a55ec74c83090d0a02f42ec80c51a42375401f8dff0bbe099c08082c90c191a1601a81bd0de61c443424621806a147c310881f0f221c54342c0850ccf02dc73e462186961304261835d06a203b419f8e468bb3030c06085d88c07173c2e685d99baa571c74c44df80e2176427084df254a08022ecc1d108761cd427185a7a57a080224ec51303f6380ca25959e887732840e84439ac2602acc0f43fd891a0684a4d43fba12e4c3c9ed438f8906)) (q (ReplayFast.packedGroup 6 0x23a40928679116e5b34154825704b20a9432b86a50aea147401a8071105a08044798751257a1c4c40295412b1a0f7cb9f48b791c608ac47381c7038a31a4477887511d6067c47a86d5114b0bdc3bf87211c1120b643a88eb033e23d436a82f70f061cac9d0847b10f220b436e869890f321d447b8879110a229447188b711e20b3416e48b790ea23ac09384871bad229647b8879110a0afc474887511d622860cf82f50f061cac092869e90f321e43be881d11ee0b5443a88eb058a23a447a88a110aa2294479848928292296471865f0046004c0d885f9297e4d9c478847b027251f2450c8790efa207447a88f705aa0b1447488ed11c6228447985f90cbe12249b348a18942543243cc87511d64fcc47a482d90f2226441682d5110920b643c88f70bda21d447588a111e220b444948a190ea23ac47a887911ee17b436a82cd11d2197c2478dfc905b20b43c295ee9133141427a860c9127121c6e3487990ea23ac47a887905b622140cf82c705ae1a5c34988e911c6224c47993dd0f061cac72d489389b222a40e286410c7a43c243cc8f510f223cc0e3817b302223a443a88eb11264e94442489390ea23ac0d78855111b0f7cafd487990ea06d411348758442215403188a890e30be434dc1c7038a36da166c1410599168e2d182168d132584328861f053d1a1e344869b0d0d21a600a97cb26c5219607580ef14dd216611f82b490a716a4b72484f885e4fea281c1ad07a613ee2c8801c89e7005436f856923f90fee31686390d950f2e297851303ee156a1d2c6c10d66192a1d1c17f030e0c9c0b3431183f23e7a187c0150cde19ccc12430da4a6175c8cc430b890a123c2458c8a859b071c33a82b4823b067c0ce8860804b11e423986690961007636a95b4802b009400e8015061a229416688ff12ba22dc4aa810d034a4f6c3bf8721023a03ac16a8892859b0c2c1668025114a0c3c37083a3079e4f2c4b4849f2d4a261cb628898861f007403488d6861735fc166c01510a5009649e82cb002a13cc27d88a50b5a15ac1868e4d11fd007600a84c50a0622942d684f309f60094432893d061615ac00e82cd053a5d92166c30b004a21941668015061a229447f885911ca154c51c430b804a24f400a8e2a859b379c012c84f002b009400a893d035a0fec6bf8025002a24f4452830b061e4e1cafd847b07a60e944b44025802a24f41e5844d061a22944888875034a4f6c3bf872126fe03ac16a88a0802b0f2c226801511ae08840318878802b00941858015062221a414e82cd01f628bc1e5863d117d21a645286d31a860c34482810d27620b444464723834a1c8c9bf484f914a4b1c43495fa87f722949c383fb109d140e28188a510d22572281c8a507b221c21d1c50307950c3600a8025049a0f2c1d180ff06160c34188899323d521c61ee898110f1140e185830d23d61924730835123490e8e00a83cb1242140c1d18871004a093407f831106160c34077894f12b225d45174959914a190431e8fd70b6a3f624a7c30b0622400c7e786411ad121c62278493129d0e8e49083cb049a009400a831110e211344aa895901fe03bc1f58fd10c82405c4a785f907462592438c92107960934012830b002a0c341888871131626444ae80ff01de0fac7e889758c920db2438c50308f624841e5824d004a0c2c00a830d089e03fc438836d079618f44a9c64929e121c645283d307be254c4bd8d7f10e1254e45286d3034e043407795d890d3378c434493583e2443a281c9210a062632490c3cb114a0c3418783112982112c45b89351242254c4ae810b0da60f4c4ba450386220c3c23886af293205ec26d8d4d1a520c346518e11049a2294281802509e60054080860d133226741e98899285e261a4cec503049a13cc3068015004a04044ce942f11412666281824d09e6183400a8025020209248c5498d861a0f2c126802506160054188898d01fe0db44c9c63d0c9228ba4c6c015004a093407f830b062225544ac80ef07d63f447ef90110c82105c80b497581de1f2a46dc34d1f81229646d8d2d12ea34b41e5844d1332069c6a188a5179200941858015061a0c441b6863d0c924754517811d01f61c846b087e92cce26824b0c6df2a3d229645288db91b608944294919834a0bc2452cd2d114922fe185830d06d92296452829b127a0a6418683112982263448c810d079611344cc80ef2cba4a2a452c30d062253041e58e3d117e263408688db089a266436b9387276211ec23e88a51a52264a46dc8db00d2258245fc2251a5a214e42980691b3d214e4298065117d3986185830d23460d6c8d9484f88f6213a71ec93d057238f270fc6171c3d396e24596b69c9b0c2c18691ea9c8f53042274e45ae6a389a696c30b061a34b24c0c30d061e0f3c1ec9701130139061d8909e9c7b187c281802509f60bbc43296bb05960922715c4f309f6088c2b5830b061a38aa718d73b299d38b616f81272b2538ae8f588be9c4f187c1494e258d9e132a0b9c4b701d605ca711ce1f03660e3a1d1c30b061e127c1d14e1f87d659ca70dc6112a1535a680684111fb9302e0748c0a8f97069c3e54d4987a63522434c86907aa0f7c4a98d6912c138662c995ba9c1b3dec7d582511f753826086937e9bfb5614af74df783ae37e26f3c2211279378e186830f07a65c044a94de18daa) (q (ReplayFast.packedGroup 6 0x3040ee83e4923f4d44a2a8582923b071c0e28519276e1cd439c875f0f3a4b9c86797791f2907762e781dc91f3093c7ca48418596089a413c519006a23e49db82d705aa0b2c15f873d0e7224b4447891f123a1c4c3ce95ef0ef61db4a1d8827043e08144958226812f249c0e281c71b6e14cc10f82052062434478790f30a32025c057884111f24edc1658739044e1e74495c5ad25cd210629981c5038e437c8188505004613d4009824f04a23e64aa290f4812f071478790d100e240c401a90f3038e437c420821f0376216c11282211ac224ac48f870d0e261c442c993f3257a1cf43bd9511276e4ca4116820d012e1bca493c533038e0714493903121be434478790f3006a55045d1c70d0e264af439e8ba29ac3071481880352a8243426aac857059621825d1d51104564eda493c533038a3c3c05b90e891af0e1c49e45338a66235c492c1c7038a0a646db48d78a66087c0ec82d705aa0b2c15f892d111e247c450891c90df1e0c395869e8a67087c10281c7003613d40e284fd002614cc17c892518d221bc5d182270dca32240be84dd068e4b5c32488d7221e4adc8f580b710cd21be49289270a660be4437806310c121be0e281c7124a31a45d1806310ee215c437928b0dae1dfc3c187210fda32240868e092d464e9c06d884b08f629126a6c59d10f52e8e4928927ae6a3222492ce8b0a65248e2fc84890d051a6e24695b28a671a6c10f81d90a66018c42d45338d36087c0ec88f9038a43c4110891f044a24ac36a82f30f02205410f85930a9614cc2df8923124e249408696a31c7e223a493c4f509fa562c2258ba29247249c49183d3125525564aa83a6846b175c11a4d43831236ea644c1c7038a3222696c1a11cb534a636894f29a23164c6f04859ab065c6209dc13b10b108de14c8236998f1b5cb914a318bca28c264bc449192d2f2609e97f294df1864bfc49a18dae5f0a353c0cb0d4d01860308d10933b018470a499980c23a024c9c0611cf526460308dee931f01846aa498d80c2331a4c5c0611d11261e0308e5693030184738497b80c23a3a4bcc0611c7525d60308e7481470054102821f014525ce0d0939a8def070c37b4971806a547234fc19b0d3d25a60fd96a68ed712e43b54965838255724aec1fb2f4525660cf94b092ab0eb424d839e929f07d486b493d81421d1a49dc1c7038a042c08688ad18d22322499c02300260402490c205044d24460308dcc920b4a2c995820c91ef195c32e865f2db523ce3bd93290f060b9404981a90ba6221613b817885571b44bed95ef109507fe15481ff055520b614a88ac8f431e84a9b4533844a13d427e96b50ad5140e01b9512854b1ec4a0e41ff83fe14ca10fc2a50a0620b447b821f11e60f54428421f910a087c46383d311b123de28182a511ee086c42848f791ee140c1528219116523de41681ab288d23ce44288c6905b140c41688d28a070a9410e850290f71b7c9df48798db6171a281c8790a0620b4152888512e2259c1e989728a070a9410d82a510f20714887854b0432140c031887a8a0720b4152888512e2259c281893a90f30a9410c887891db23cc43b48eb87be0f5c4bf487991da20b4152888510f223ac43d8983132e251445183d511e3122c9e848eb90f223b441682a5110a23ac43b886111ee212a475c879105a0a9444281c511d624fc448894307aa1644245973d2b7523ae43c82a5110a1b54bed88f1112e23ac23d8bde91e323b441682a5110a23c44bf88f7891623d2478c6d52fb61e0440a81c507ae16449f893cd03f240da43cc8ed105a0a94442850509ea008428082db05aa23c41cf83a908f60594306887910f6260c4cb894507aa4f4243cc2a5110a071c43c88f510c223ec1ef918a90f320b41528885038e25fc486887910ed23c647682d505b620b41528885093623c447b894312fe21dc36a88ff97be5f6a47bc4f50a0a183447f887d128e23dc4c248ff891223d443088fb07be17e493048f797be4a2a47ad41527a223ce1e9886c91e320b4152888510f6260c4cb8945133e0f54477c48927a123b610d82a491d720b41528885112e227c45183d327a12396472898f090a227a472c48b08fa2272416c2a5043620b2454c1a5003921d60d493da905b1b8441688a9054a2394226887490f30f5c8c54875910a1414011801b09fa135496b8371092605f40bf8349080e5f8c3608440905b22a415288e527ca221428281c7004607142a588eb06ce0d8c63b934309aa4b5c23d8493033205ec0be817f080e5f8ca20843f0b161aec15a882d10ea21e41eb801d00c622ca416c2a5043a2514451899f105a24da475c8e5110a1414011801b09fa113426a836b09260d242038c9691cb087427a84fd0ad62392474c493073d239e1e883dd1305239644296d1043a13d40e28013256e47ac4a888bb10ce257c1eb910e91c70d9c1d348d7838a24a245fcf0f03ea3bea45bc6e109b522a6152821b10d6018c4614885815616a4bf141b38366209243cc87d10b62174439885510dd21d64c2892312f224cc4be88558c2e388a152c2a5115208940318854905b197c09286d1033e57bcba594350ef61df43b6881d05560d4e41a83532bd115d632f9434854b0a9444282db10f10a9643c82d711c603a443a88eb11c6067c47a86d505ee1e0440a877b0eda1dfc3b38879058e) (ReplayFast.packedGroup 6 0x21b443b811d05b621f208ec2d110c2087ca5e87830f6251441ba886b09420ea2078c21f1146164c07885d110da217404c814d10fa1b3408e821f05de3554438885b045653643b987592622214208ec125043e026425d81c7038a047443082f70f061deca95932929f20414106860f04ee0a5442d414d824a20ec0a2821f0b26071c0dd867905a60b5c08e886110ae24cc9e686d528220bdc079850d0f061dec39587b126520534a28941d289e15dc296945725e600d41178f7c8ba3087c45185ad040a1744310c2d3044d174645180f10ba20b2c0ce8097115e22ac46f81250cbe1b346a045d19146087c2d689208b97042c086879881e3051445185d10c420ae416385cb01e2251c36a97db0f061cac4ac4621858e21f22e8c5d10c420afc42b46218ba219e40a285cb85720afc2e589028ba3228c36682cd0542087c2c982e505720474310886d10e6218425d8099024e1974243943305ee1eac2c087830ef61de43d893290fea4ef4a0e944f0a621742310c6cd059a188423d8487128225f447f896e8c431b3416682a10c42250447b81271a8117462e889648c43087c04986cd0b2606ecbef94f72fb615fc03f80810f061dec39587b1265250649ac820d008e4dc43a886fb060a3a0c42340e3835612d410f809305ca210c49f892f0b2e0b3416382bf1282251c2e58127090250fc36788f701c64eea078c2cd058e2652071d71329ca1f946f18ce70ae21fd42fb85f1123a0de407880e30a621882476c2cd10e6120415c93d110c1228e451822311da57ec73a48ed91da23be04b88d2914723b447888a311de0b444a248ef932e0b6c477899e91e323b44cb88f3133e0b4c478894491e712349e8894505960ae448a8727126d23b647688f3012e0b1c10f88fb01260b9444088c7115e06742cb81251186127c1d4837512763b3a479c8f311f7025c42848f391da241c47d882d857e087c17281c7038a025c73a8e71115e220446381a90da20aac092865f0976165c3c1877b2a561fd4082860f11e620b2483c2cb11f739ec444c0971155172e10f8597097622240ce891b05ca0b7447d82a1059a1b44af789070f061dec3be865d090e50cc3bc87b126521fd440e86830a2a4fdca0e944f0a62172c4b2468989ba15a422681b70d1139ee28284f50c1a071c499918a91db0b6c16a88ed1cc139d604b88b29ce3025c46f4e67812e231a730c097118523b644c81c70046004ca32891501fe462a475c8eb11d9396e2c9801c9caf126c09c929e9c9b14843064e3d80a6569271dc5670ac208c2715c13302cd388e9c38b0c9c2b15a43444e098152009a6fec47f163937be09393bd2c6257ba6f3d613078e607a6f1c12703422e3a6f0c3d72c410cc6aaf833085630ac416e4dcd980a607cb224dbb8cba11fc3fa87e51c49367e36086b30c9935fe0de95269ad303bc086965d05e1358601f95028f331e640f14c998a7e5f9a0d9c1b31c3d005600a8c98989b00546264c9b802a326a09fc015027d04ce00a813297470054bff492d802a6002495c0152f95249e00a980892030054a0f48e5802a60a2453c0153049226e00a964c907f00549684827802a572a3b0c01529b908e600a82388e7700549b94687802a4e52299c0152695142600a93208813005494d4235802a4a72013c015004d08c600a850883bb57bca188686826b3be47854097812e04d413981dd04d63a2a0eec13504e6025c29981dd04623a2c17c821f05ae08d407588a7021606949c582f1113e1dfc3b494cd04f6226c3548c6b2a76212a11ac0eb112108c60ee8135012e0be429981c70376071411a840904d23e9c7d48f791f2e3b6c7ca93b70a2a173c01a8ba300e21cd439d8739257a20443ce95110bfa561c118867f0ec2210c02e86ea8ec30bcc3c1872b2742018c0414409846a008c0e28013020223ec4448fa71f523de476d8f95033e4edc17887350e721e0c95e879d0e565444ac393a0846b008c009824d020224020eec097026a09cc16a8e8a826b025c29981c7038a209c09a904121c6223c7d3824f107e249a09ac1c5012e14cc4138023002604d40ee80ff1db5077629981c5038e3c3477b80db049e20fc0ee4135812e14cc4138e8b191207140e38c6905f2141427a8135125618ec320888f046a550c28284f50c1a32240be8185038a071c634850500461a3434b937908ea136447290e1049e3e8a11ac17d030a14140e38023038a40bc7bc80c1125a08d416e868d0d2e4de423a84d911ca40f211ac1c5038e40bc816850500460a84166951108121d3c81c8761046924b628284f52a8524ae2998023002624ac07f89009257071c0e2891d2086093c872491d838e071412a96029203071c0e296351ef1223e011801301fd04d604b8533104e008c009883f01fe04d241fc533012e071431f864118e2445a09ac533012e209c10f82f911f60694178877b265237e4481877f0e4207140e38e8b18d220fc6448105026a4edc39a875f258a569c4478957120257dc9bf49018a0a008c0e29115220e10241c38900911f4edc39e8713006a087c0e381c5219e2474aa085932a7504d629981c703760714816902f1ef2410c03880330182017409a8da4904f0714126892505aa09a4135888f124e077441380eb1ef107760e381c51dee3c3476d81dd1e31249e0e381c52082438c7d3912303bb)))) (q (q (ReplayFast.packedGroup 6 0x9546ae46898d1234bc677825119ed1a2669d8ddf049e35da33ec48b08fa2a82330c047009232ba2fbc321063e003427683448ba317e424786828a0b12549e545018d821acc2d285a106ee193a25cc6172ce5115683282551f910fd677982551e110dde304860104610b36b09949c84cf032c13380fe84574c1c708417797222e4a00dc097003622ac16a82d705960afc44088df1166228445740e3868e47aa00dc09701c6006c1118e7505b60b1442888df115e06a417a877d103a230c32f86d128ca248c46940239df63cdc1288f208037025c07185ad0046006c1d782231cea214444081a905e21e0c3bd877d0ef21db440e8177115e0b3416388cd11be054c44993f7090e50cc2fb95a7255e4bba0bbc72b0352087c04980971102093417281c7038a0a8409282dd0db605dc4568c69119212e40bc8105052a0fd49c7417783521152071c21f040a025c47d8377115a089c07188d905720b4446f8593115e2204366865f045604940ce8176896b09547de4177843e024c17282a90ee21dd43b987770ed21d642e984b502ee1aac13c44b5910a1ab222bc0ef29551156092822b0552195c34c83f588f64d7a1dfc6692c2d0de6386951286ef087c1028871044d0aae30e864e8377513470141ad9c665ef2011c0230446025c00d802310a222cc2ce86df035a1b4436b88df11a61a5c1df84d4835b1b7c12688b30b3a17b426197db0efe1d9c0d688df0d1a0b6c1639827110222bc45680f3262506b633c8898823b1b4c2df40f1890e37ba011c02301c7087c10286208047093444c40218dc21d1c1e1817f25ae113422483468037087c102801b004202b407180f111f604740d682ab03760ddc011896707a2252a011c0210046006c0098b6312b50dde1bc84bd049a14140e3801b09ea13f4009834506ee0f4449f82e7036e59e4a3692b70c1a236c3ea4377803613f41a284bd049a14140e384f500421404009893912a20b9c41081b72cf2124ca36860d12c60e7c7e085f907620dda1bcc6e52fde093428284f5093e18343444377838e40048c6824f21450aae4c188e712be25141ea8b63132d06ee04b88d307aa231a0d6c8fb01c606b41ea8e66835b23bc47d811d01c6399c1e881a905de09340e381c5012e22ec6b488c918d2111c05b829f1e5d047644482d705aa047441688fa823b23ec07880e30596245448183d507a2243447e81b709b903c607188eb01e221b443583cf10ce0474699887c823b2d8c43086e1089a32cc26a884b055611ec24980eb0f0621cc3958dce81e30f741eb896712a234cc4c286cd01e22d8c49f40f1afb61e0c39586e1089a4f9426a889708f6124c0758dcf12f9038e10f88a301e2038c0d681bb2bf604720ddc1ab01261b4c25a85930f661ea43ae871d10264d6410680b929f616fc01585730a1a161c402880d257a1d043899511295a544c0928b98823b228c07181ad0cfa03c40d5821f0b264f3c741811d2792087c2e8837706f20c1c0dd845526ae3ab471c87e500560124286852d0fa6161c97988050cc201d41fa845c88ab087c2e881ab0902115422b871728be1c643f5965a8e2f0c1c0d5821f01261b4c25a859305ca28e4b2d850d0fca50f4015804926521db43fa84eb03fe08322e8c3790da6164c9ac8d210eb64ca43f6881318da53ec2df802b0a1a55ca08ec1ad1146038c33e93cf01e2087c36985930ba21d6c40c935929f616fc286811c8cfb2614169893e8ba31fb484b41ad81c621f40d682d310c106b6071887d10da03c410f88a30b2623d494581ad10361e0c3bd87810f624ca440a9451289e344428682db1096120408ecd8d258a1f12071c8a301e2038c08e848911e9047643082d1109623b46aa872710b9038e07888a3023a06ac10f80e3045f164c9e440e38da6087c117943f287a038c2e8893e81c7087c049822f091a164ca1f87e526520834023876d03561b4ca1e87ed028a160425a82e52b9a0c1433e88f70ff2038c09281fe8cfb087c369943f287a174615c82cb11561c9c457422f843e164c04986d3045e17449f1821f0126164c0d585d10eb608349ac857f0b021b4c25a867d0f661c7405c81f9008e20f438d467d843e024c2c985d10eb608349ac857f0b021b4c25a82e503764f3c741830700ee012c0fc83570e36517c756871708fe19f43fa94450c2618443cc471b8eea087c17281bb005607e427595130cbe1c343fc807503fd17462bf81ab0fda1c6c3d894d5017200ac9e7807325bd08be44b82d1127d0476afd80f1843e228c2c982e5037603c408e8093045e174441d897f1092250c4cd84bb0daa5f7ca7b81a92fb64bec2bf87830ef61ec49948097279e3a0c9ac820d0056011c03985cb01121eac0bc483b8ba2087c08e8093114603c42c982e51076225c44884bb0daa5f7ca7b81a92fb64bec44a87830ef61ec499480971d064d641068bdf0056172c24984eb02f204c444e483b8ba208bc451811d01e2008c00d802100260b14b3f897712b61b3410f80930b260b940dd97df29ee5f6c2c0857f0f061dec04b893112ce21143d893290eda197c25d93cf26b208343fa802b008e01cc04481ff0f5701d438645d181e20b4404b8880845f0b4c07885d1045e0b6c44b45d185b6227a117c11d114603c416d88910daa5f6c3c187b1279e0dd444a814d893e0ea208ec0f11096) (q (ReplayFast.packedGroup 6 0x2ab2452c8a511e60f3c66e48f3914a2e7c1ec8b9c91e32eac5d483d3173523be2e196d291db15ec1cf446f88de350a475c9fb17ae0f545ec48e7938a0f5458c48dbae56281246cc8d918f20f4452348d987b65c32466cc9b08ed021e64d8086861f0ba418786c291930ec4c0148c78d861a6417482dc9177333c12a824f233522be7e7824f22e522b6854814b1dfd22ae77d907502963dfa452cb8917020f4c5c348a3adc60f441ed8b34913f0f64663489d8ec202ea44cc35b267d225e44b8899138a2c7c6de8cfc91330f641e789cd1b7a2cd244bcb21168a273c1e68dbd166d1b5e07786d72da9213e1b0884e89b31b7424a84d88147028c10b489380a201340cb482d806220b2448d6450809222612995f6910b007c07f487d889651620cac2ed05d60654151487790ee21f480b84171fbd21f6205840d1fd121de70e902490e7187cb34487184c64eca1fec65f07f921b61cd83990af611d2435cb79057a2daa076c0ed1c7921a60768c9890cf03b443443fb81da0fea430c0ed303511ae076846a90b703b461e485981da51b2428c0ed25a9212e0768bc682db03b40b6484781da51ca2f0c0ed0bc120f60769812907703b4bf447d581da609a3ddc0ed23dd1eae07695de8f3303b49b1455d81da15722f1c0ed0bc5034607680d0842b03b410a471781da4df2382c0ed268d14ce07685328d9703b496d46c781da4b32361c0ed0d95065e07681968d7b067c72493a08d6b067cc058958810f03b42f080868d57249c327400981da38f41a240038012000c04244e58dc211243dd44c3806a00cc7bf44bf8b6a4b9a16cc4a705b212a225ed387161512ce112885887db4edc01a951a86f708944f2434f89f213c42b54195977a07645ab418b8a6a1fca0c1c2d5095503b635e84b30d8e065435a81830986062c1bd834f19560fb46a286491a1a57240768d4b1a9e35c46ab80bb0b8e34121f6c34f19560dec0c586490c82372c1f6434f805e0dec0c5834f0c9203b427281fb292a0d2ca97437b831612f41bd8e211cee358c017834f0d7a12cc25f84c319a602dc3558e5d07420e6475c806d010a543c9db46ab869e1c7c75c437b86f6358c1a7831306d60ca474e81f52a99198639b92b92ae912f66b1834f097a1cf466993b71d7112f673b8d6306f600bc0ca81830e121e3c33081f51b26211c75f851d01760d3c35e84b3097a130c42c83151d7238841d08cd30e3e3972330c66101da20f47218049005e01ac05b8cd28cc30d3c25e84c309ca19840fd92fd0a261c1439b80af257215642d687aa86f70dec076835f1ced0dee1a5883d1096390a0c8c12719cd062e0c18191032a062c1bd94951be90dee0c181910d5634fc0ca818b1bea1b0c6f2837b0c7a1074705437b86f63b4a361c34f06ce34340768de91be232dc05b895c8d5706540c88183031637d467f95791be61aac31e93a90d86382a355c3ed196d13061ea8b0a86f755ec2098df2869f093435e84b3276613043558851069e09543cc434f89821af4259837b2b9239b4674834f0d5606540c18dd90e2d0dee260837b27110d3e1a7837b0982216c41d87d5194a0954686938890b7130435588519aee1054677483b8982342412a8e528e2f1c5c689468983ea07421a7c34f0d12093435e84b31ba6358c4308d1d02ca032c0808cd3001a00fc1f6885b25fe390c428883a8e2f130438b486189823afc12a8d628e2f3a4412a8d5689830d3c32084c11c420d3c35e84b30c821a5c344824d0a4a18342ef8dd2898313041a786412af6104c74a44c18d7a12cc695834f0c7e32921bdc3e92af655e4355434f83220d3c0c58195030637d21a7c6891b8a0d3c7058d3f04aa33fc1bd84bf0982531c6f993a90d8710446f2437b9da60d3e3448dc5049a1af4259819109821b0c26185df0e2e03b41bd81d70526091c00c8d3f0d2e07dcae084ed0a4a0d246f28de9069e5d0a38bc6891b8a14842ef824d0d7a366c259468990c21a241278d3e8d13218406d82290d12190438b48618452218467f8ca50c7e1a22430c6bd096609349d9485d8ebe255a42dc4c10986215e29d834890a30d44710484b86aa39da424c2b505b9211e0eb863f06f5211629e856a9087574c1cf483d8982130c19f483b9c4260ec6c9482d816e1a82355c4bf09821a24a6386ab1a2d1f5626084c306ca0cfa3e2c57325e51eae51a8e768d7b1af43d587c5081e1f5431e95f51a391f5635e87c5081e1eacafa8ca48f8b1af4abd87ab0f8a57d468b47c58d7a1eacabd8e73199a065425e8183097e052c05b80bb137211f44db46bd8d6a1af423d86990f5612f425f830b0f8a11f42418ac08f8b12fc25e830b157a122455c47ab8f5611ecadf47ab85b655e406d87c509061eac3ea8ccd07da37cc3248e948f8b1eac23d84bd0306062c25f82d105b6059c60a84bf097a322c36880db097e12f42608c7d034a22923d5c4bf091211f43d582db05a230623d5c2db08fa57ec3e282250f55204e04c859712091f5625e84c1097e32141f58c8a8f8b11f425f84c30f660f546f547b38912290a3d5c4bf0986122464683d318e91e6667f8ca50c9234723bbca2d08fe289a38ec71d18ba120c632477188fa317a38ec48908fa318238dc71b18ca31742438aa28e371c6c553847f15411c6e240848d18c105de0bb8b968e2f36bc6e946ab9d4e) (ReplayFast.packedGroup 6 0x3efe5148c4f07ae318a7dec6b90d5e192a7dbc3c91f571b0435d85eb107d3e5eba08c2691d323a41d64de18a2658aa479d4c5152e23cc55f4be387be0f5c5f14cbb955e26ec1ea8abe8b2b588c65d96231bc216527bbc83f07913da659689c707be2caa6d4c0371b512a765528a9d07a62a8a7a7c19b01d6123cb984f4189261344798d3610e2d3c86895824f1f6d12b626284ac861f1b7c187482d86b620b225fc50d097d378e2408de29c5b067c7164f178a325632786c09b017524b65d1892c9d4f179c7534ef983424b62282c6dd0a093bde1eb93ce8497179c1254bc98cda2f2276bc22500353b4e23083a109de0e7400f84f1080d1c5e0eb87169da315143614dd5833a37520b9c19b02e50ede1eb83b683c306fc0f0438583360e12350c0310d4138b625b8e2c9b3315cc6cc4075838201d269bc1a51a6d205e18388169d9f18a4b0c4239ad5e08e2766d5eb16553b2e903920d08363f82474c8e9074d34ee112801b1a7537966f283a69a9f0a44b578408851b353c0e2828c9d8f03a45404ca5881e32949024399872e0e6427b8ec5802e4c72480d6af12013b0632f97d09d7f034c0cb4ebd87e651549774ebb8dbe193275bceb717fd3ae65a38b112d8a297275bcc652d8a2a8a75ad6c518c906560ca8b1e846b08d42204d3b8d0e34ea758cb07169e07645db4bcba4222f2c8ff88769d5f034442d4aa78912122c5534cc98c3a3322756c3552345189631286c29d5724ac3824ea98b3e4d6a753c2af04893a96449931c9d430abc12e88469d3b025c00a4e9b88c6129a74cc1d921d936d6b0990f081eb03d407b802698e331c46da469d835e02ea216c10d034e4ec4075869d08593a5e03883ec999b16642cd8ccc9d2b0d5483e4e93854607d469e4e91a0e607ec8ec4e8f8b32166c1bb8d9e9d1b53842028d049d13075c0f6871785461c5a740cf4b0c0a13ca73ed6130a765a541a34e7b98d2584ca604dad860e36b273bc5c725f256b26b4c6df0b8618cc18742cd859a31a258dc1fb03ea4412576c1a51ad1090657c8aed163a06cc58d423d847a090414f4e75a63a005c49b4e7396462c7c2468a529ce306d405d4e6d827e11ca733c18500fa102272ecd050955092e15980d3049519de23386769ca70264a8c4e43a3be07ec83a4e3da7f24a7a3edd54f0fb538ce36380fa9c4307646fc4c5d89161224530467d8cfa31742428aa29c3b1204613403b80763b62705d0e720d207dc8d64d019a022c226fac927061d37ce25583ac9be30ba40cb400981da33040044def9f6e45b420d916a957b11f455e4debaec20d7c1ad91ac9bd31ac47464de5873e11a41d64ddfac820d541af92389bb35c2c8534da186b6147c0fa961092af49c44ab4577a1e646e48e180778aee01dc1d892b51b41374eab48ffc9b970d549184dc585d608c431385e32d7536be5c9938716e136762e790ae9b3707d47894d93970e4e1c5b74d77968e57ec58a4d7196e257ec5c94d63b03e0d04ae294d69abf07b40f584ed2a71357661393d117d9355e59595fb161110a623f84289aab2fb4afd8c269a9f189c1484d4b86b637b26a2c627052934fe21b86c29a7715f41184d2f801a3ff2337c6730cde38ea695cb030cbe2d1a645c51b0a3e5d4c86642b5856a19bc6454087810e1b0a256c4ad091a11fc55d4d218d821acc3274d1d8cde0ad2684c6b91a11345e8d783512371344e24697249a1b4eac326861f03e534262be86269a0b19d4b0a4cffa5da4fea67ec5e126f133de1c5874690e71b8c4394cef912607aa674c6b9055e0a5234ac68f0d29339e35c82af0521337614c83770c99334e02681f084a741ec82b82531efd33460768342998333041b64ccf960e57ec58f4ccd874a32841bb829e998f482c1ae927e99830dcc2259704996f1b643ea4caf8e2e07c2655c2850d85329620c8876979721dc20e921081b3036401346259796189411848bb999e22ecb4b90c0993341642274c1988fa122460c47b388fa1eca646c0151b3d322e339823098eb0bb443493328827104c20e8f6498db03449bc4c5f9dc63bd42088eea8d2b1a543614c3d82c6134c0dc4c15896232fc1d34bdf9e6e3b8420d8f3097af2f5c20c841b23612f5e8d5841d23c52f1e20b8fd49757107420d9206973f21a41a24b9ba3960d5c8d94b919faa478c20a91d28c4f189c3118230966f15ec3614aa18c5e18ec36149fba17a0d7484149b784a23c8a4cfc5e32529266e31a86470d85265e2f38676932b46bc1ad91cc930b3c9c1a88f28930744cc1ad912e92ff3da41ae8f408a131524284497d8c3e19324bbc5451abd009601284a892df47a48f0841b1fb10f36aa583cd1411259e35c86af0c992596b29835b06be421a4b1c9270a65256e288952892b30f6c5bc49518e2e07ca4a5c0cb004d10a632e8e250fd21f943e787d3085205bc22e49478a4a33424a2c0eb01de269a4a1c9431e12143478349438a2614647b94941a6ee550249fceff209e00ccaa0493b8db224e62848698926f326c476493380f6065a498c13f08e924be6ce81cc9247147401c8cc09243052c28c962a923b1e741bf491ba6020dfa48ac5190a3a40aa486c0352c12241e01a83f2920b187408b49038ae21c0247fd5410cce1c3247ed72f13dd0fd61fa8f7691f7178c12348f7837a06fc81b48f5879e0f3464748f3879e))) (q (ReplayFast.packedGroup 6 0x2c2a9b1ca13091a26b268acaa71a2a319274ad4171619080e2b992e7255a080a6e2c35b1d29360e06588469a971874b214983889a0dca473c01119f91d0e1a083430bb313dcacd41958e8637ac0ca874326fa11342d685d911cd1d0e9be8631044a006c2e1830f032a11242af85690c7a158c11187431306352c64d8d19145e03f40b294749a972144c0a8d4b03bd260ea32972d05b91d0e10e937d0c62089400d85c3061e0654224855f0ad218f42b186e50b5a09346c18799193634643a18a2f05aa385c87d9815132a586cbd393628e87089400d8c9b0b861b9426285ad074e0eb42bd847b1b8a260c3a18240a6c700bc9d34983ac3626544c1802f19ad11ae218846a92b325644f152f3803202b475f52d98c364bca96ad379145d3ac634683fa832b06541118deb279d3236112801b0b32166c6464e0182ba12c26f9cc3514420f546234ded844a006c7478c9e98ff1b7c112801b061e211a48ec42f2de506562b4937d1be60874111937d0c7a15a42d68c7f0546077c6f68e011c0e145c1ad881f032a3ac43c6891d270d31fe112856918fe605496a938898ff170c112801b26fa18c463f863d0dbe0eb41d393b3166e229c2f08a2e98ff16b463f8d8383be37b41ad93629017360c4054c7f844a170c9be82d7044615a416a8c7f1a02605496ac8992ecd3f4e0d58e249be759142274cd78ae64e9a63fc563044a006c2af86df0c621b0c64d85331be52f5e4e195fb13992f1e4e189cd19ae27424adcbd71f962f1c7ed439d80f20e7246dc8db17e9239e11285ad1bd627144ad8c7e9147228c4734e0b9fa60c522ecd3bb25aa382c96c85170bb232429e7d0f1279e43c411285ad18fe256c4e353cf875a11ec11285ad18fe256c836c9c3270e2732733c18d1ccd256e83680b71e4e00c44ad8f0ea0db02dc799495b8a5e3ccc4ad8f2698ff5d948e591a521d231fc795506ba0d6411c837903100ee41b29e4d1ad03f641a29dfc21d2c254eee87981f923c91d0e99f97a12ece22fc28b80b70e854e9e28c957d25d54e762f08400a73745bc834825123614e5656e8afb14aa2cbc3938b2aa71b00341a3538980ca271a48dc519123607429c1d7d5067d4df62d691db238e3cbc83991370a32247e2b9891ea6ef14649735373a3525d0c8395367815a1b1a868d04703ea43429b1c1df1b4e366470052db80324b6a21fc26f087e1b2a9aac7171d494d4e0da9796a617607c985534d8dca5012957d2af22e54d2e6508c9e91cf239c58f5347874e56641d6532d9e6607ec77d532b8d861eac2d550eba1d607d483846158c2a3be263ad38518ea168a990d61321d94c4e839942523514c461e480a928054c3e899934f1e554c2eb2283412b8a150c14952e38b524b8a979c61d068d4826b7b835f06b64822974c357211d4b8e0558216a5bf018c51452db802e050c4494491801a1242678d6bb0ea922464488cf09c9b481472652d9a27607e486852d59e6607e478752d3828603b2968d61306d54b3601f97eca5930c6402052b5a3ca07ec83c52b1a39607ec83752afa39e094483752a5af2241ea94fc1111c4d4a6e44994029c9b4a5cb0e97f48a8b18dc315929a832303ac0c8443f8bb61a2c726443da7f64b8494b843d087e1514b0e529d83ea43ba94dc533107a393294cc53b0ad54a5675f8248a08b20fc1e14abd8616122455e4e0d9c1a41141278255225943e6a7090f8a51f0eb41d3846711d94a268ca824f21554a065228294a2f345e41a3527f983e11fc60b527197f22fd423f8bf2a4735eb49ce8fe50822404a918d6fd1b25484620e90aea41b171c97c96e4a4175ddcbba516789a2459c2574a498ad23d2a51bca49146e291c1eb8c78946f0f4c1ef8a368a1339a4284520788f636ba902c44b29394106172904098970f4c62550b1a1623e2c20a90c0a3ff112cbfa51fd812e5db28f7c64b0bc238ea6cecd9d20b947468fd825122fd46fe8528411215d397672e82dca31b19746f151839f8a4baa8bcd36110d1116e093845aa2eb0ce41c4823082bb058c0ae8196827f04fc23c516d993611d28b5c2eb1d7e529a684c6c11a11323e12496c9108d29265248c8f07aa31ea75fc0cf1d7d459e64d86c2994b166c2a44bcba3ce09448bc4877979621dc20d8ca494771b8451d5117853e1b8482ac61f0c9541168229054a22b3f5c83b824f22f10e5e59b8396a20f2b64afd8ae4a20b1a343064df1abce13fc6074dd7824e375a069c0d3019e37c412250fb966e0e7287cd5d705b9439e2bc857b0e094396249950ca1c71834b64883c966f15e459b5039937e2b9c1ef8ae49f7f40e47df50e1962e2cb41ec8b2aa1bf23b4ad687d4a1af20fc6de50a38af215ec4cd507d88c2100a4a0c57312814196bb18b16a08304340b9503d8926100a81cd32d14560f54628502d964a2cb41eb89c69f2f4a3c7cb4b9596fe5b5c5ca4b8d971a2e541e98b9287975894c1589e907a627ba18dc3cb0a260c6a812cae515be0f4c573416d82da580410a501f996e0a7a80bc68d1f7932be3ea8caea023181429950018faa0a7a7f9cb9513ce0f7c5c94fc5807a3f12352c6a528693fa69bc8d8498ab315436142398c3e08e27f0c4f709de15aa7efc3771a413f565fb938718893f46904901b083a4a027e4c48b09122a6a01dc03700753f1601a80391dc52afe55f855314b9) (q (ReplayFast.packedGroup 6 0x142634c938f0a1155161df88ed0d31022e045855aa9ef2e4ca7b8b71a7a22dc2aa1cba32ff954fe28c93e92f794f1685e85b5217d4cf67e381fb03f25814821524787a62de225ec3d3097945c688e979e9c0f14648644cfb99f610747034ead85be1b549e24c8b80e660d227ed247216a3d8438f9272869b371495791bb1d5a09441a6917089eb13f427a856a93132624976445588aa4684866824f20552ae6645933c86170c2c55c553995b24e1c572523583f63e42862d0c5246a2574942552f8a4a356aa95d6e72da554a603d839aa55b563495695e8aa4f447ca8fc9291282436a655c21119555476b7c8a88aa332dec9c38baeaa1f0d447f550f9a4125414b7d50cb86be484a457c8af20dd38766ae8a8f1c3a3092421d3fb042e4b8cb79446da1f2337a06ac0d500f611b442150c9a46e432428a90caa46f144c287850d219946268c4909104a248daa85c3d915c9540e0f880a2aa0316bcb2554af834a068c50745438a860d22a2eca0d141e11fc5094d139a265bba6cdcd9b1dfd5136a2e960f07be5132a0bcb65282e2e9247dd4af11f511ce4368472a9ff26fc56f83d515c953e64f1938713dd3dbe1ea8b3881f3056407c4c6f8d8231a414a811518dd13069c384c09e0b3dbc0fd8f0486230c4491c433b801a006419d53e39a9e1ae409f4c5d98ba4f8c5a354e187ae295a5f5c59f2f012f8e5f18bea81b304cc06c4be98cbe2fa2768d4e116f128a60f6935b26c23b423bbc77714513ade5538eb68a931b0c2a48c9aa9ef2e4c2448b9690af215c1b547538ea63242a7ac6bb08ed53be370844d0ca551c622694dea8430db4b0981948377144c0dd53679c2e4d9c07d4f71a8422ec42418ba89d4341d4ba191aa9ceb4884854849d24b938261b08dd29beb158c6fa4cdd924a33726e2cdc52bfd260e2b4898284730a6411c4abd8d5e2af26ddc0a928e1352e3708d4a9297071c4a5495f803608944af41bb83f206ea004c6c9001107fe35181fe896f12dc6dd4331860a0cc20d6c519035937d636f8df499ef071473a4cdd8c3e337255ec6bb1d412ae655e8ab8997716342c787f295630cec67b49b387ae2ac219dc33b1c11189665d862507be32ec4d986249ebf3bbc7b884151ebd4dae038951326d60802a76c1fb1ead24be01a892ea9d343c42ca52bb801e4aea907d293236148067338290a103420490781fb2401539e91c81fb24150346b908401080e31a410780d09a8716a40558d428c4713e431196baa7d74fac8e754e5a0f65d0c8d84753806e1d4aa70c1ab13c536d66da836ea9bb00fc1b94f5d9dda3db420a8f5c96372c6c81a54d7889a32ca999d333270a085aa6acc6707ae314a2d2c20f05290ce619c85a5078552d6b8b8a0693cb52d44f28b889487290c20d840d200551d61e3961328e95336a6697e12c79534641f8746a99f58cc0b354cd93d20f3c4f854c59f8e0d7c8c55269806600e477f50b39f0e429420a90ae98c3290c9268415200d290e8069253081e498251fc48518c1280e80c927d082a49a24fbd0a5243a127492741b3940628f44fb81b314851ece3d98a3e8f8742cc3e1908b0a1e421a6b2cd65029633aaa5dc281055e1b0a704ce09079147468e8907ea96b52d44f883db175d52d61ee83d913dd52be174824299ef009c7048cf6a8bb517450842b185ba0ba4158541382fe4b5a668d41319a1461e36e93caa30346041a89186a95703b4a145461a5b64c72158c19705621b0a943d28706b65182a54cfdd06ba4022a53c0b72c59526e12e9499847a0b72a4ac17f09b508ae1158244a8bb51745074be587be0f545f24a4794ee269c1ef8a78947f291c2418a3ea91b10046c25487951e121461254858bf22c8a69fc5e11a7d520e226911698ab134462a547f82b61242a3ec27d2a8d51d61e283c301525e02a39c88501fe10240658294a8db584c14a546784fe0a046a1c2b31a86065a152c2a5103144860fa9120a8c30d7c90a545d87a60f7c5044c359892311c1e98c34a8b3271459083df163d514e1ed83d9139d51361eb8c08a88f164c3fc4e09814a3822a22c1f522254a46ab7929118514a1e932835d23f5312e62c8c4b18ad26ce1e989b2959b164c2c88acca05f088414f4247848e11024f2c9e507be2e1a5e4cbc90485058683181f9205d056e0b0815b032d221600788849a7f4e042318d3f250d510683f81f521ed362e28e8d8b25d550c692a925b082e47ca159c19705664a52a17c409052950463348d18a1671f0c28e851324293cc6798931ca10342cca089080a41f42cc0fd920ea85311342248342a50f17849bd5201afca4802840d08121154806900840d2429431e03189f4a167431c8599084a41f4a1c907841124d9508623e84891759507e5768c56a83b4934930841123e92b0612f958095732b042418ab884975524125541b86ba5d0a125c1ed19de092c38b541981aa5eba821d0cb03f2410aa08c417081642e2965c4012d924e720f1d2cb03c5502e0388d7e955b00dc77f4625997626e41eb8aac848f1ae436086c50c49034e0698246a7ff52e494b92e29c17382c2c153f18a5e553a7a3cc9b08f13cfe2e1830e99b333645954c5f98be104e2098f3f1e8d4fae8d2841123894f8e2478a5ca5a7271c1ed8b2aa2f345e400b801925a54f5e58493d396564e8c52a53cf965e123c52a53bbabde) (ReplayFast.packedGroup 6 0x3e5c251974ca3a7584ca01836c906300bc0168f86903359543ab46a18b260832181c0710a2e20b418185730292051c01588311c16207c35086cd0f1202c495e95e90b2616fc40c8179017e01143334df19da64b0c00780111be146ae13295d0933f035c13e85e92b45252625889490d291a9e353899ea24f0c248935011890a4042449c6c511250ace35f82b2887f563c21f4e098a46382285cc6dd217138962448e2485031b041404bc5809a2f1201dc313007546860d394ae957b1afc55e5167a2ce12c2004c53f00111516290854481a30bac0685199ad5e4802447c88f28e511ae2358cfc9c17145c70544b78d9e12da8bec34b29990ace2f382b2a2a714ec9c14e4d889639327a0c49f1e81453e32e847f08b1078e0f18d24a2933becba18f269a770054bfe438d84620e3469d50b98cd25c7a724c1a51c924d7a1bdcb87170222941ea837a9c4b069c7124f93807e4a8a630d23b18c13e36a96835f06ae42327c4c35f06aa46da7afcf5f1c47388c100840f1ec9388e206841b1dd536067c68c7b98f63e4c20790b898f7103420d8f88986b388c59e48f591ea30d263cc2252f31182e63c860b044a2d1263cc22507b2360247ac8f518f60f6463c502b88f60ea438d5029853a089a05cc1ab284602e2806cbf507be2fda7fbc6e3044d319e63390ab0a2241fa633c5130a3e47da601cc030daa1b446334c0398021b346014fdb84aa48527ddd45328b13ea634094129deb07e42978c5a97930d7428895b084033f6c1008bc89c2354dc96e8f1c979340ac8148ef51f2607ec701873725724034116c35f17910806116902b1f263bd47dd85191c22403405b93512c5a0804386422d9f7640ac1028ef52f3a4032100d2bd054201c4015857303ea0fb47d4824d0a7a51f47929613040208b47fb83050ccd38469b6900c9793144c2da92cf0e0108ae983822b1c222f228a0c4492fe944c693683572455430e05b961098e73f5c0198f32973b31cc86148fd91fa0f441ed8b9c99a7061c0bf8166908706341488cd2809f4fec971804f108512b625697c0a24f070caaa4577a39a15dc89e50d5a1aa483c8f150d5a1aa474c20891aaa1ab4a4c20691a68f17363c3c550d38d721b041fd4b7d8c920652546ca8d16fa0b6c5354a8d85ae0b541658a8c975f2ebc11289ee97d32fa4be84b7196e22e4a866c47b1b8e2d02826d2ef00e6545279fc6311e7d24ce55a93aa81f3032407c408b84c6022a44dc1f521a5034e069827f1266226a069c5e301a53c7601a95409cb30d2cba1438183ee0e026e8c57325ea4b9a3b2d3ad20ed076e2e781c303b61ccc3b28da4992300d4a8d97bc863700d40fb831a958303ac0778a4c91cf066cb60423b8476188a100c00500860804102931c913b1ae435887172ae50a06358828111f5200e89181f521991f86371829b1ba102269db873d0e261cd496280350ae201cc1c193ed0112114472c47b991ce4b0a045c0cb038e22740af87a480074134112808b21aa1ee48a080030696519c8be423384e61f82001c08b21aa2b040019131011643540fd82328007012401780af00d61c2c401800322a2144cacf4003a262022c00190d495830f8c8a447b9811643543dc9151000644c23dcd14d1e3a147c1ad8c910f221cfc05781fb25fa4cdc12680050f72051407480fd1f6108ce0019150811745340459151229e1924898408b83ea00bc02380af0a5e144c1af808a800718fc8a9821b0eaa09cc13e9127209a3c742e780af1582466439a873d0ebe1c4c0018232a33f0944ab7517da2fa4542560c2551581466628e802f25d60f94560c2511f62449c17c8ac0a2fb0d7c8a64da1816e368206fc307007206f403989070e1a1c4c375873d01bd44b61ad8c90a0cf1d2caf44f25a2fa467c792919923413c968be919f2342419c79246618a2607ec70183570cc1419e833912d0ae607ec380519b8532081a8bed19b22f956d638992f6a33719248cd55b3816e4d44adc9832ab634cdc00286a0a33316d48cc5557af7a1c0439b84e32aad56ae41c8c68ab4b60c4ad44ea19c863a829ead6452c263012768d3d526b138d60088320817302e46b794ae96eb2de45b38ed116ee38d45ba55a1843a500aa46d65f2919566e90581f51f3d4e3618f832109da4e32a33c5231089165e4f38a2515da281a195c597065551564b38698a6174c2ca604da3806a368caf95413aa265154ac640f781ee0102069d46701a535f627884ed1af94f0e1b8831e87ff566c1ff5011824e4f0a757c1d705460714808444788c63aba1ffc447066e0ffca0983c8ab370cdc35986c1088e58eaacbc65d28c5215e42b837282e705cc58e4cfb99f6077a280c5010791564eb57828f0bbe08c2995cb37265556161388848ab0746aca12907480773f1401d4dc19b8257baabec1df196a34f4baa8da6aaf7125ca695579985228541eb8c20aae70a140f6556f8b9e362a74ace9515d5224e4498976aacf2c4c9c38b44813330c404c8b5699072bb46414ccb8d62332aab1c1a7034a2de24a8c6c3050a2542ab0cd090529557e2918322a9634c94a58555dabca2a52aadcaa507b22a8aaacd00924ca0954855554f808e60ca720ce41212554761a2844706912a1e543951caa9314fcbac523b86be0d5491d4c61a4ca0d5c9134a439486318278acf152eba3c0aaa3c61d1cbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x395418b8b81093e1b7434c97cd1cd213c428584ed094659e4a13822706ae35f45e281e707de0f2426a8449009d0fbe1a2967522fa0fbc03389e3134e27c44f4819f0aa613ea1f7cadf15b22b9c97d89be86af509cb3c849f0dba1a64be68227040a39a41df84a30cf2085c971817f2cb203441f78f5f15820d5a1f7c929223e4ab486d435784020d5c20685cd1f6a408c81083ef1fe10d5e80983571fd92e0624f852505ae148c36e86992f9a0edc72a9679284e089c10286dd093e1a64335938f0cf251a40be829110723604521896f1ebe2e046c08a4312de3d7c1af953f0ae644ea1dbc2d71caa127c36e85250d3239a41df83170a46509c25196790cf2136cbe6817f09ca0eda5c0d79d03f637ba1dbcd7312ce089c10b804f1afa52e41db4a199ebe02dc50c43b79b0228647328b8314da2e045b783b7171139967e3849d1f810ede08683b6940748ec5018201081a403a72ac4a305ae03f2727c94513d627b499c89a6929309f475340df81be252271bc0df21a538ce06f8e3281a7037c06947b981be1ee2223c0df088d384606f94aa9c03037c995495181be25426f8c0df259532ae06f8caa9ba7037ca5d4db981be3a926d9c0df26cd350e06f8d428a93037c2a44a2981be28a2668c0df19a136c606f94609b4f037ca3f4c5581be315269fc0df1a7d368606f8e0082b7037c0ad446b81be11aa6c1c0df1b0535e606f8eb09ae7037c9ce4d6b81be45e26b2c0df26a9151606f854499fb037c67e4d5381be4a526a3c0df25b534e606f91669a6b037c87d4d2f81be3afa0aec0df02b9349e06f90e699f7037c8514c6d81be31b259bc0df166d0e5e06f8396995f037c6574cef81be47ba675c0df1d551a5606f8694810f037c0434b9f81be2e7a550c0df1541266e06f899a99cb037c677496381be258a076c0df01d921a606f886890cf037c43343fb81be0fea430c0df10c1216e06f885a90b3037c42c485181be2142425c0df1095211e06f88468bc3037c2f0483d81be20f241dc0df1075338606f8e4e8f77037c3dd47ab81be1eaa3ccc0df0f31157606f855c8bc7037c2f1470581be1c12299c0df0a651b2e06f86ca8d8f037c36346c381be1b0a0cbc0df032d2e6e7c48b9a99b7037c36d86690f55236e4e18b0707a22c2a1e6ccdb079a236a66dc8db07b6552a57cc2b915f1106624681a1287e4c94a2142ed88320bb266ad379198b037cb6485e0991f037c647801f25e5286607e8945143226bc99c8a1a998751647dd89cd07ba2d1265ec0df0c864caa65ad471096102b606f9551015a2162658c063161112ce2598f96994f3c2c0fa8f1898ff037c2e18c7e93eb2d8cb5a9726918f069c0cd8aa2915f0f741e78a22909b53c4a8b88ae8d933da49ca46c581be438a35fd17529a1038e1a580e28d6f1674a5c93108c074b7c595422d845a512cbde45038d025632176c41704010bae1a8922e85d3148c29d83630ad50b9e29192c285470844a0141df876238420c9c59d22a6348a0c7c2e5288d037e35b86c901be55b20c4cd5b09e254220c0c07f0dd5037e99381810a06077c42680df03be148c28186c903261d1c0c48dd3197906260c986c905da1d1c06f8cc305d60a8c0fa850306aa180a06fc2eb01be146415181f5008e06044fa928d05da077c29185030d92064c05b97bd03121ff490d83a106aa4adc3a38d2f1c6d037e67082a305d607d4023818113ea0bb40ef80b703120e8469380df1cc906260ef9521031d06060ef85031af6562417482ed075216b40c089f50312059c35b84db05d64a3400d85030d7e1b240c982e70d8a3a4c45183c9071214ec69d82dd049a0ddcac28d791b4e335c76a8e9f082a349a362c2eb05da06044fa818902ce1adc26d928d05461afc36486c505ce18fc37a88c7049a07d40e68c5d0e7a33546d98db885db0bac17682e71d0e089c2d689f5054607d466297bd0e721e7401785190a06077c6538d7b03be0e849778e54994f3314bde873d0e2639e46d849f58a064b340ef484d874235ea28dc30700e65782175cd5303261b24175874703be148c28182a3030206246ad8d7b194e4b7469a8ceb251a0e840238d3902ce359442688fe85d7077c291850305460bac17692b7194e4b7400680471ffa351c1aa89d913ea0764ad98d348a071b240ef86b7031e0d9cab64261874237c20efc1df0062140c151851b04c256446538cdb19ca32c41ae82512ef9146e0ef85030a363bd4151451b854635ac6d08e7e8a07146c67d92f51d2635cc06d854b196a077c28f803d03a21cf4ba187390f3a1c4c39a92bd1b4e55f405a92e72bd25444281958d091e1b349cf94c929d54bd61758d3c9ae7077c28d82a319c236847434d3d84d23a2a28dc1df194e34d469e80710a3620b46a94d3d9ae618fc69e4cfb99f618f40c74cfb831e192467d52dd816e354a94dd52525354b3e1e4862499e314f467852a3838a1a1c2cf86231d514a4e55c8367219149f62258370a4db1b7ca024f858bbe30b27baccdf0751202e03498148aab10bc2aa45b384422fb22aad07d003e15522c2c5b51ee9143e28785b3101616127bac0b71d792f967c28f7497c72f945f141db8182076a935c4ab07510cc62b98330a477280c20d840f24d52eae7658bab083249f2915d819135d4856a54975f06be52a2907c35b2a1d062e182818aa403) (ReplayFast.packedGroup 6 0x81c8d582a88f2f1e5c7ec47a180e2147c41647979efe17c60fd822c8a63146434442a98402147411494a700e2080428e882d1f9602dc01a81bd19f207d40fd8f991fae1e5c7e6830500923f642b992f726da515c47f870d0e2a17c433d867f0252203c3f982a925ce163c298876f105d1e5e9df82e8876355dc1d887a10f2d26c62fc82008e7718bc4c885ff0c0a1cea463c0190491227e3158b3712e911ae1ad846a912b02dc28c95f30ffa1cf400295b490c3492c92d841520091d1e2e1822500360c3c2e28861253e31fa348c10d2cc51a2e34586910d8502a644f8aa3098a02a43a38e51150657ec54e8aa5258e2a3c9c38895153e5ecc14f82d7154d225655180a91ca22a0c44a8aa48e8f02a45528aa31ca22a0c9f987830fda425c4d8874714fa295444f8e9104361d5474c8a66913f2a8c0548e5115062a949f987830fda227c6fd47478e8e02a455288c71a5e383a463caa3098a231c3a38a5501522a94369965b044208644d8943d14cd1d1e5518a830e8e57ec54180a9154a2a8c262955b1bf72a3c2258a9f112b043426293870e463adc16b88648e8f187c0548aa51546131444a8747153a0f7caad8a8f13622954376821b1d221584b5d8dfb2c265dca6fdc0a11b7a3ddc2ef8d208e8f2a0cafd8aa2815308946fd89b080431d1c05480209c9f24ac4284aa39546295472796b500d22a3a728ca550442393e03189b09c1f08844d84dfb80c62952697c3dd07be2a3c5b18aa29a3f106c8ee4bdf81d603bc5364bab8806531c6b9801902225e0414a44c38ae20c1c0e884c32c5e1cd20f2c53503c9085627c85db042a07ca081c47502062ad464d4b71963e4e1c5834b3ba782047247ecc6d1b0923be05789e9010921b6997886c8d2719344b386878c3e3a22310d3bf032911be7c5841d2181045e112801b022e08d41c58441822e11040c68b3a8863089400d80d72d3e1664218446ba3f60d548f842c184e20b04425443188d633f442d88cd086211ba207c40d081e0802122c8fd06f5071e994876d29461a82067cdfb0bbe09941638249019e00645ef8245038e3944360977f052618fc1b941c78d2e1a3413282db0c4203f45ef86932de2181472787d50bbe071c39d883f058e0b4c1248d1f1756004400c88ef07524adc63b84b316e1188630286930d1a393c3ea85df038e1cec343862097bf177c69786930d2e4f2c5ef8605038e393c346844f0c52264439d883f0232089413286411c4e4c2c6e6871701ae383c2034bdf8c7a1a5c72785df04ca071c16382491a3e004400f80190d2e1a4c34687d511ca2f7c66083a925512dc633e8b7101de3f8c8108ef51f45383e98f93e09a5f19042ef8265058e092472a8d2f05b60b4c0dc8dfb0d2e383c68f844d0d2e18f46f594871d413956349817f0bbe09941638249019e393cb19868d1ca21b044c782929ca31a4c727868d0fa9393e13282c72a2d383e6fd869707592eae13286970d26177c1248d1f175537ee13286970bbe071c1638249048a347c008801f25522f7c1d44d898c3e219a63bc71726392f7e349868d0faa239486f4bab803e437a5ccd2a1212d02e604980b89707089400d8686933b4aa40089564831f081410f873a80c301840c7430380c20c0a4ccc0612a01264e0308b988fef01843fb417980c205e237fc0610dfd1cbe030872e8d5b0184356482f80c220ba3fcc0610ff11fd603087f493231a4c34686c29297252c6a7478b8a5e1e2a4c7c2151ac926368f1907504a245da4c5d1c923c216d48ef49879d962eac17690189303259c657497b9f92311c2478a9692f309f474449758a4220f411849118a76241419f4689805e1a2239fc869046112ee0348b2a892f15cc9b54189892e04e40b3c1b102cd018603089750c822642030c98d12f6262c39f8993131e062420d8060831325d420b899d17be260425d897906c2062225dc417133a25d425d93a92b4a266239fc97b13162f7c4c08975131e1cfc4ce841d00c203345c189870e6241f4488842f04a225e41a89424970712ec5c0473f97be260413089870976569c3d3873f0e2a2f7c4c0803507ca4edc6988b8300c12f7e208899d18ee261c206899312ea0e845ef4c7789762e044c74bdfaa422664180898f06960d847018d8912f12e0e12681451f252e06ad387a70e7e14547284a6f88921b841554a198d720acc148407da7f201f240cc8190ba527c6168822693d301c40398002937f08443824243848637ec122496f9c1e100249cd7cd0de919968f5852b2baa0c82295d1eb06025eaa09bc52b068220ec09b93608a5703b41a144fb8ad229bc74043ef8a5609ea1abc6c30cd20e5a0a6cc7707de18f41f78357284e006c24f86dd1a664adc007801109f6352cab28c771c6e053459b84db02f6040c1cf88e51af113ee1f7864118ed130e28c93e903a10fbe16b849f09f61b742618357256e003ca13801b0d3224e4332853b07de55141d444fb9a660b1c272849f094603f41ab92b7002242e427d8f5f0dba509c7348847148602dc50c94c51c9d13ee36e960b10b5130e1b384d487df52547bb425384a60fbc10084b5849e3c921f7c25109690ede28c851520f50d5e2928357076e3954285849f05ae3a2c33c896f09f62f7c261941307de22aa27dd139227e106c7d643ef8ae6515c033953e86af149416b8523076e)) (q (ReplayFast.packedGroup 6 0x14942ef8b8294873f1477e80331f0128ae2cf859b0b3a3b14b724989a552251c197800f089a5b946c84985a8065e042e34975ae42325a4abc1a903a901eea71807b032d23f61a2844b069122be30f8900894f089411080eb2dd24e8c6318c570887043439142d989660b64654801125520dcc31f828a85b3088416c4437998a101a16cc28b09660b649c088af09e24ee41b942d9844a5e7c259844305b20dc421b8e5f094e12cc1b88e3d0cfa086c5214443880625bc00c885685b318ccb9088fd031a027c22182cd03020a7c16c898691fb18ccb9a80bb088606bc0c084a9130d22be11293810c8a086c662489f984a0a5c61143d1aaf222bc62883d114552176008885a83ab1b440ea8dc68f43584c9ad83c88ddb018c0328b1f1bfa2c8a338c5192aad18de68491988c5703ac3124621871241122f2c2650a8b177c067860c8a7700ac375870d19e50d9629d842f06ca541c1a0801926f213c42f28c0710a110d629d8434887f26246f39644875703f45ef8796872303f49a4879685170a2c8ec811120e63cbc8d491c70f4244da145d1db238e41cc2f88f2e82ef14bc0fc959d28564bc2088d1c720e64df417491b500920c1479780b70222476c0bb824d051505de839802f02ee2254bb9862b226e02dcbce936d11fe081415080bd2ba233c2088cf2f016e0444839937d1a4247748ed828b049a36ac12a8797226e032cbce936d040a0a8411382fd108d0a2e1f68071226d05de0bb8f2f2f36471c1aa80b7236a0ba48ed821d2c2641ccbb985192c5a44da0bbc34b23520d440bb86212369044608891c682ef1bb41a8835d236a4a648ec411182ee46a41ad86ed044a4dcc7488111108a5dca0bbc21b0dda02bc839817705164764bcd8be10a2646d43f1932085170894057884505d25b4cbb98a41112d05de8398f2f0696044444a91da8223086c9fc81112ee64a6c0d791db20e6088479791c7015e44dc28c802b00e24db4a2b83ed05422fea088d1d920e60d2c057851317c21f8c8da83e321d9021e02895a100a2605c2c48177072229bc145811102ee021c2c4834f28ce4b521c8c28b02ee021c0c6817d07220464227946711fa13c4422439180a2605a145c177010e01442c4853d280607c4145828728e20864138853d00a207c408c940302ee162404387971506558c0758391075629ac5bc8b7b0da6291416284cb0fca1f4cb81849b1b5d0eae1d58ae500c6086c4f743aba70e0e463cb847b1a3e0d9c4ad41778a4201442c4817d0a7a0714151863d0c6e18ac4ba86cb0a8a14cc44f86712f8a0b5481595cf23ad021e29e805103e20a2ca018211150616240be81c5043a021c29086370d963abc4228c9b113e0d2c733803f0c7a10fc13783ab2b06135c0bb40878a7a0144a01821d03e20a1c08c8273040a2a0c2c48391086a4ea455c8957010e4dec42e95fd2376261468b934f225e104489a40878a7a01440f8828705160464139940304222a0c2c4818d02fa0714278834f0c860d2c043885c8723014429e817d031a16240f8828705160e443278ccb153e00fc6b082d51c652a7e0289403043a0e441a7834b0b122a0c9894a8fa84a44bc8d7934f1e4d0e46028853d280608742c481f1050e04641398a8307222ae44ab8a8f26f62172547c58906961bb44224957806200bc83443918a7a0144a018211018e16240e28523007e08c40138d970afa0e449dc485d90ba41a4838905712ae0c5242ed2eb284a1cd48b7885d234d10d61b28434950714f402881f1050e044408c9403049a16240c6817d0422151412993b310b200fc54197f68a8b14f40e28544950718f486a864319f928560ac815f032d202ec0a880b271111ae235971a915715ac3fcd3610f5517de94e88aa8abb01a4c114181844a0ba2072c03301ca0602243c0cb04be52da207d227215e127493243c18d860abc42343bd881e49d420d9012845b103c54140df984a2a3c2438c2a810754841b083bd045a0c042fb927301be020c2ce97cd0ab9037e7b1978d142a4942041c3bd078208b43fc8361060249dca9092732fa6405485b8dc90e7a1c4c7b185f7064200a48b08071153e02bc041814501be4fe401285a92a912a7e94892509487584c88e47f986c25f4c1de822d07821fe45218a83a4ee106c80a4a4386c20c023fcc3bd045a0d84180926e877b0d84217938c845b0d841168301063e13b4190800d068e10bc85283c106c208b418085f7075e0c7c2768321001a0d1c2179253086610d400797d31ea22e0491e87bd077a290c62a86951b411f463e887f894fb06fca444a1586be02dc50a422d86c20f0418f832106025f4ca9084ed0a1600341a3842f14fa2a0c54f822c95073c0485a80b70b6a30a41128a14845b2a0c2da822d1eca3bac6e482550e6e4ae42ac84e32afd2a0e44a8f6094fb0d84190800d063e13b41a3842f2fa6548418083c114fa2a0c54fc1fb1ec2404c93a80b704aa0fb4038915e95070d8418095210642003418f84ed068e10bc53e850b06be3d84a53915e94fb0d7c85a4a6784c657e252ad0ef23c25d6c83a4677855e19da416c2e305be0b845da46659a8e07c2232c66523d614ac190831f1da6119400884f12d191a1634292e68f2f3f3c154cee11fb23dfc28c87971fae02dc0158fad128201c4bce962d05420fb410281f51f32500c3aa801900a2) (q (ReplayFast.packedGroup 6 0x864147853d2d751d863b0822116251d863b08b4116891d863b081a505b62d24b9d9666968306d437084db165a4f94a34849314be2d242538b40996b5ef47019262995318642f54ca58b221b4ca5246e7885e1b9ca834ca1ac261ada64cc225003618cc1874c938926135262ac5192f110c7ebe9832f0436548418f832109da13bc278800d00224c748788c552d121e5a62ad66d0dc23372628d0e12f1a4192603d4032a624b425fdca15106d0d0e1a0834309f21b9a5c8c0cb296d2d760d888b68d7f1afc7bb4ab389260f82558c27d1d4e26fa541d0072016561c7d94a4fa242410a329c9270ca5290e6a38c768657268c5258a5914a6293c1958a56947f57bcb1893f68d47089411086a316261d869d18a5e8d47088423d83d907a61a8c24c876116e20884b9a836914ae4e8c58547618da60884b7684cb0fd21f943e787d304425ea49c38b0f097a2c32351c22108f612ac3518b710ec20e1c5ae476196724e2c58546a38da60884b7684cb0fd21fc43e787850ec20e1c351476196724eec52b46a384421dc4b8088d706521b0435d93f92e6a11e4202829527b63a522a2c5d328f6082a25ed0110d461a4206bd73506e60c5c14582990c3e0a5406b854520a9035eb9a861f052a0dcc18c828b0532223c520863b0db2035cb9a8c8906e60c643b0869d0d662ac436c828b0c3e0a64447928d1482088411280af05ba0a84a938c5d1d72559c25e97b681af035c11f8221044a02bc16e81451c7a11ec63895672f6e4f147ae8de12dd658aa4cec2dd2f42434415089409333083cb0949899b3e327a13dc1fb1f1507860f0827a9127173c0c5416d912605b24c0d67f01f923ee339857c8d5f0f7c6ba418b837e062a223c6af088d00ee01d8a42871b3b5c1c648c383823742437c4911b6505b60b68d64888f1aec22348418db2515240dc34b21f11f1e47d828907811dc61c3947487274b4c58b4359898a0d641c98e3f09650e4e24580a886b31dc426284b308f6006c948859d0f8e19a436d948f07261bd441e83590462336c43c47c78f8e0f6c2448c2a8f8f12245164771903608943e383d90ee1206e3e383db08fa289a3e3c47d18491ee60be818d1aa51ac603289d08d4b1a9440d45f7a02a16d4809455d829a5cb2253c127067511c64e78065164110ae2ae982115b50e76054848f147d0cee43795ee856f17b4366854b056e2662160c64914810ade307864a855302a407e8980847b08f468e41038cae1a0a009c2b702060cec291836306ce0b5c15482e72772003400982c10ac215a41ce822104360b54a0180a9096234542fb93d6873b3efc7b48501178a5dca154c2b702060cec16b856106ce0d8cbf896b50dc25f14a6b801b02f605f48a094fd0a460b9c257801119360e743608d212aca0aa47ef439d8d961f5436186192cd90cee08182b706761134bf896b529de1b846a597c529ae19449b48ca11a062acc9e184af0036249c3dc817b255211e4006839319250cee3e382b7020609341a5833b1942340c55993c3193e0e7405782d507c612c468a8a54873b3a447b4433b856e020c3e38103073a43c404b833b0a4a4aa4300800d002213cc2159735043607ac11b91ab040d10ae7df94b910810cee15b8083073a025c87887c71b3e259c64f842b1f7e0ceca5c8ff7195d10ae6cf82b701060e74878844b0f8e36f421584ed178a02ec0d784a7015110ae6cf82b70206020c4b3839d21e2112c96193b9001a09c465784050d621b6416a8cb51a2a2e421cec7c702060adc461839d1b3e327c7b48dbd2f3d0e76292860109e63da486b979e855313dc59b8f4682070adc2158bfb0516020c225844d073a4fe423882a91b7a5c0471f86c10d66367c29292a9133a003c0098d3511ca12c408142a9844a2e3407782a888e35cd4112803f01fa4ee49609551150638fc2768207013e07cc878979e873b0adc145844d01062fec215801b08e23efc4c4803f276a4ee46b08d9f12ce13bc1e483c3276624c41ce498988560adc145844d08e23fcc077879688e30adc145844d08962fec2158de90dbe353464f97cd1d763234954899d1312003c90684710e3a390c7664bfb856e04461b38110976b02a44c0c0eb0f2d10ae21587c7a38e020c8e5906f093b12748d9442b856e0b061b391c6856f35ec5da832f1b3e0b04be98083063e0c0419084f1001a004421582b70db21b8c36f87cd0f8e53c4a7b47cd97f612ca3e3c2d5096234547218d56856f259c6cf90590faa4de4628922d130243c456e82b71aad10ae6138c990db21b8c615938b17d90b065da832f2fa6020c18984490dc235ec18083210c9a367c4b380110c1e187c603847b08ca2eec611842b0f9a1f1c20f80eb01de02a41608b7e980f2ed4224832100220c7c27893791af60cbc370864d0c3e259c6cf83012fa6020cbfe8d81180e44c4628966d172e3d7c24783bd00d201946f04c51849a23ecb3a4c07acda23ec7328b7e976b35ec5da4bfb9b7a4a425dac32f0ca12e0628e851924cd2de65fb83db18352ab660083dd140d214e2d48853077e56b2553ccff1b6d2a96247948a92fb1b844be4a9fa3020944b8746b98892536a148c6b919ce0a441318d82807b2a7c01e80351e792a8e30d855f19492a7e556907e9263575c248893092230d8c4884031806200bc0158efc950703f40d7885894d7) (ReplayFast.packedGroup 6 0x19146b988608113092441884df2c260a047c38fb31fd607ec0248797201214c426a852328061d54324900b1dd23f0c166918b0402003400c93b700e21cd439c91270f3a400c54192c3064e100c24980891ff10a064188281209e175c95885232806003419290a68baf584c8468049060a07040eb8531215a3bfc82e807101821bbc00586f319de1e5438885d721561a2632490a68baf203c3d38573060a0704ad4850d0a5a37e4be387330eb6363469885d70ef21eb4ac642818d122224298828091134ac426a91ce85031a24b09883111121354140824f03f64652140c4d5195a53b4b098cf10e7a1ce4389879d050203044df4cf1a76e398c93149bf80e213544df4cad83f645624dfc1bd03f632b49114889837a20c4933915d244e3d6c792918b00e20c140249649276d1a26b0988310d1226fc1f287350e7a1ce43af87130f3a0a0444482730eaa07ac0f6800d003213b427c841513ee4adc93e93788503465c8948f2326ee55042d68280937f4ac421cc43919e11a2629892b10a46500c0068325238d14c617c825d2b01137ebb3910f0c925da2140c0af19e9097e7c381f51f3909268a191f91e7a41fc12f82490a32544495e87351c061a249db91f721ee135429e91a523a2032c13e8abd137e07b212fcfdd050247dc83f8e030492097a140c24920fe13548fd83e504bf1cd495e95111e79092679e91a5049247ec32091f284930a8483f851919e63f7467c917f0196469412f82810492527c2f3827304fa43dca2080470a62137c39a82050e8252b48fb879919ea0d3c057834b0ff933e66798fdd20fe00d428c825125d61ce43ce958723ea3b0c8d24cf381d641fc1f280352fad33be03894792bd133ae4e18065160d1ebe77b87af26ad339e1ec8a52998b098c764434386c20d0a4d8c0ef136111de361954908ed2a3ea9092d694ef5ed44284a19aa9233ba4cec02f25d5258e0af885892b734c4a898fb0927703ac0778a768ccb2cdc1d3457d933a22fa26ac63f0c7a0a2a1a6c7e321e50406080834d280600643aa82d7058e148c27882db106e19247678fe8869b13c427781c51c7604042be821b043a08443248705069a19a408086d9050a1a54169852305b613541d692911c3915f616b810105a60a7a080c2d72b860b5c16385230f2e040449d8252820315f41028665020124ee41c91d48ccb148c3cb834b151e4eba2bec4f105ae0b1c29182db28061d549ea857c82030b5c16384f105b60404112821d28060064124883704a610aa2bec019106e4b52080c2d70afa1b6416982c70a4614f416d893b020239a4bfe86690436256c0dc866492b7021c148895a82030b5c2be86d90d1e258c10d810092c74a5cb1387d4820311ec49d82d70afa0b4c16384ef069a52e451a81011ab924ee16d852305ae15f449d868f14de42e436c80870a7a2f141088caf1ae6369c517493b94de42e4bfe8d1901fa28ba2bec4f10db2500c3aa8d1b00320b1c12444398c3e1d521a6c34b0afa519c1a586d905b60d349fd92972c2610e402a96271bce1874657866b05a61a54481821b05ae04640dc819714325064324896a869b258c00c834b0afa5bec16b86310c920d3c163834d049233c410d94b90afa5bec324893a92c70d2c2be96fb05ae19241a7940329720b1c1a6821b127745f4b1c434d88d637141a6825512da1e5a2bec57d043a1d54112801b1b1124aea018ca1002e4a3a2bec2250036170c4b18cc50d96158c2af892b114e24ec0ca857d0742004a365c225003624ac3654cdb9af60652666c4d310a532de1128cb699974c049754cc5844a170c65bc01b19d5258e27c84ff09e2258a651c41d241d31662c9980e981f113c1454b4981fa59c43cb4b45866e0e1c651407d813601f25a0c26b13220b72596c8bb24611a9e6e986a69643097c6c14453947e1eb42299432962729dc23e8a74868710bc1a14b05837a070c82e49b79eb626dc77f4ae79f0e3ba480497451f652b8e6a38f30849709f41254ae19346273424689d095af5dc492b485385fe06e2426d279217645947b3439f9ce60f64bdf4393872608948704101869e1b6400d868f0f5608c4291849f08f61b641df82db074e0e7c69085a90422214c51a800f002e007c5cf8c0f02025d9c723884d2a710e7e65b93ff073e003c00b801f2a052b5607e89450f2d0d66afd8359270d297e372844d0ad237b42e382991999273e2d8867b0d59240e22483e090ab2c644e283d716411e863aa86df04762e0c3ea476183d601343d046538dc6194a373c6e30d5517a62f486e68cb7316451283df18ad17469338f5b215e240c922447195d22b5c56a8ae110aa2b8a147d48515b50776111819d8ec211c44e78ae7033a2c4c0ee8a5f160a0a3c59641dd8bf203bca5e877f0ece096c3be881d0f061cac368848f03ba5a0c32d85d0965b2c143708471139e2b9c0ce8b13297a1df440e85f929b655ec866419d960a06741688a5e960b11c44e78ae7168a38943f88785297a2c4c57a82b916092bd62fc865f2941273e23882cb05aa0afc5898a5f11422c12238cb4905ae2d2416d8a5f139e2c4c57387610dae2d145968d3308e1273e1698b488cb7196c38044d788fe3f4a0cec761033a0a3e2268470833b0b4c1658ae701d20ae45828b49036e1d844e7819d09ae11ecb8496a915ea08a414d861f1556)))) (q (q (ReplayFast.packedGroup 6 0x3e1c31b87030e0e1c441f98829213242a41d08261214a0c240618689211a0124333904e8d13020c8534637862601741a580af00d601248468361214d137e2888831069602bc124813f062a1e4438a84df127e3e1a26fc2490696509412684df2e85144631b824d0a2204fc124834b015e509431cceff1b52413a31bc511027e00f4124821b04425cd49fc834b044a18dc8e983150f221c5431c9767221e1924322863306d6093c06583c12a9223bc6cd4639869602bcba19611206d18de3dd88368a230c4c028450f86264cec28b851109aa498a26fc05d0626086cb9a84df2c260db41b584d50a7a500c5e28bfb12a50e4e287822100d20e4c6ab45afac8a0974634450f9ce2143c635978d26a606d4b9a93f9044a33448f5852b06421b840088cd48a1f08841128fe114821924640831f0a1d169e0a8815502464bda29dc3af289e12cc9a98b528a1f089428785a70c92290429d80691aad169e28784d50b5e4cec03485a68b5f143c2d781b526a65e3411293f920ca4a6c44c45af844a12ccb8083e3113243822d3c0af20de3cac48691bc8a1f47ac287856faf1a06d49fc8e112411143e112850f0a7701a4870450fa3d60f8c8878d56869b0d3483c427b84f6406a281c4f90a7a56f224ecec716dd10366c2864924710c960ce8b1115ca297459f8b010daa1214724430d97fe507c5c9426f81fa24ec3cb426781d602a20d6c4b10359097e5688e5b162108ce38988ee842b148c32188aa83e73c240fd8f7283e308940348bf6839f48d481341bf8b22164c68541bb96564b1c58441ad9a2a447209fcab909aa327207fca3b0c3e1354a6f40fb9c6a3352066c22516a62fb46148593115102f60668cd481134ba485e4051849202240288d5b09da00fc5e280fb092203f470b80bc81f700fc0af82d510b102f611c81f080a3092402e808900a202f407d83710a8e09a45e2960104bd03ee320826901fa0d8476184871ac20144207814501f626dc01580ff252642b485486812826413a07fc2512326465c34081ad225103ee1b0834b01f604fc07f925d081a493a09fd221081a487207fc02f2ca103ee10a90a8817b0924044805d0516014407f81bb04c609341b0803f05aa0afc16b970701f602f409f81bf239207cc0e78215881a42920e7cb81039e1ce43ce8b812266140c8e641f3a44e42bc7ad915d060a0124017940a837f0e8422684b0827f00fc07d80c71c2e1244b8381c5037e085418b8637027e12ac2698f4103e61b1a09fc967027d08560e292c3096212bc27684d319c24f8c0f9c20f03e506fe1d491c91cda0e720ddc051172203fc226803f276635840e2896712625ff49578f71239103fe01f852504de179471b863901fa52dc07c88851ab2057c16d80c71a9e0854306405180a24ea4853802f01fe09a431f92ff1ac2605c92d91910466492a07fd3a9214e00bc01f98172806187c10292591296146403681d122aa1cd42b985a680a301440268a150921031628690ac8113092407f81bb21d206ec044952f239d0226186803f06c20224857826f10fa099c852905d018a42341828047037e3bfc29d8071209d02260dd808923960c340dd836109390c3614581bb81120c3492b910b214e496ca97834b0a5e06ea186c089090e09a46b086412226499c8ae8573160a499492990af061a381c2978e030612532a07fc24900ba0c941348d610bda02242438b051d8603fc6ce90ab206e429485690c9215214bc18486810f8a413a07fc0fd1ac203fc928840d24bd03fe28e803f01fe02f40a28d610d1244249278e6f231e3d4492685cf04a200d4bde8681125e565439a962b123654fca09850f000a09d43a085af0ade1ab4a49875d26b11a26344840d22191a262e68309081a49747aa852f2f7a1cd46df9156864b092419285d784c62e42192c24900ba0c948b985ed01124abc6b081c30b9e43a48378f2b23964714297851d006a0c240e987350fe647342b99132864b092402e906f064a00d47954325a2e6093404483250b9e093428e81d30e721e7404497d321d2472c8e6852f1b5a46f41d091c92b0e44ca192c34b21d25df48e54089a7520224134828a8503299c9574089811235849d984d5238a473c20691c8811318cc140405d8492022402e424f853e5cd414a421f8c660be46b4886705b90226044821f049e18cc1348281807e223c745424f843e02242c4853d04d22f1412f421f811209a47458089221e0a0c044910f049e584c1348d6113ee3a8c0b28a1505b639d45e28ab5081a087a127c089221e09a4107824f0506097e50a80fc849f34f4044421fa15e07ec9324089a5625d9c29e8bc509aa00fc044820520de021c10f8a15049a1e949574089aece500c3aa8051040e500c028853d178a2854662405d8112081402e92b109aa53c4837821fa61e473202ec0890492087c344910f209e07048568f871062081477f95e900e21d4412790a504be0174060899f20b9097e8878305211a213c56b424f8612030c02ec05d0df5087e044821f04be443c1088205049d097e0fd9008849f32b41668281059a443c0fd926504be0934127919504fa3a9c55042cd83f6498a140c25504bf4d3ca76421f8112081412484d5043e097c98c894f03ea444c12a934f1e25087e324853d0422148c102821d108a0ba472684d5043e148c29e87051936) (q (ReplayFast.packedGroup 6 0x6c2d6823b0f422e0c118856d052247340b98e0a88df06543aa86df1a3505ce0b9824888c33cac7a986491dfe1184189966b29da3bfcba184619ea6118477f8f5b098611bc7ab44c38c923caa237c05d00a23ba449187351e7a147420a8f51037a106c7aa82611e9a3d64183857108de213c2178f13080a14bca248f2288df01447748f3d08363d547ac805d24d2147420a8f5104c23d340de8f490a5a130a230cf530c823caa223c3d31cae4ff4028443b89260ea2056c88501590fde50e8a17102627621b2c5130fb50d467b78b46868723646f9431f84e2094c56d4311acfe2dfa17fc9af140a288451f8a1a85db5ee41d242eb8c5e18ec292868b107a2ff455a8230854b147462a42a3a9721d8203bd09320a601dc81f425fa5124022083c10702121bea11ccc79000d07c67f79233082a48a20e2c41d0822400a0ddc1bb1b0a19247cf82230b5a48e43e183110a5e155c3fd8741295a09cc14f41bb9b0a19249df92390446361410e85ad10ee482ca7385270cc206ec13e935b1d4e266a0ddc225003611ec4138fc11cd654e20a6c69502ba12aa02ac14d019a446c0fd8fd100aa14f45e28d85130e071432281f1050a52740dd821105462eac00c8461078a33520f8c6451b0a1d54c0b8211003206ec30e8cfc838b17142e18633037501569df80cd03f63f443228547178a07bc02a8977252e4cc4b0981c51b0a261c3618463088e216c008801f04720bfc45d825f03e233b212fc21b085507c67de8d85130e28c45d183370cde0b740d781b1079506ee6c289870bc21b0c231948c82e7328c235414d83ea053406681f902e619248434173819a07e40eb81730c92293a0b9c0cd03f210743248f8e829b4ebc3cb40cd88de420a035c797267e1074952401daa4205342498214800f06ec14580070442086c03580cd02e606ec0f882eb049208940ce847b0a960a949a08e3f0332097c49e885106ea195c233801d1592294470c8b10803b1b5400e859314962b446f18ace84bf08940b9819d00d6152c10d82210b165d4412f42a5959a2cec58f8ad1166a2c441a882a51a210bae11284d5036a5e34be28c6b2a56214451893ea83e306ec0b980cd000e089403584f51fc20d3c26a821b04425cd418982e928ce148cbdc80511c4e249c6de94f103e2537c18f814d2cfe5fb4008966d15d22934b628ad883e35ee417491c70c862144bf68d670022118c21b41bb844a05cc0ce80cd08f6001c03584d50a96086c11080af0c922904bd281bb06260ba4a3385232f7201448818dd92b1636f42948acd24b6442c7a9843b200906ee112800700d6033423d81730442192452097a5033a0d3c26a824924b606ec67683a7082256649254173819a11ec003806b0a96086c11093f903e25d9c1f1929b036a05ccb1b805c83e3017418980cd08f6001c035854b043608843248a4102e65bec1f1976882e705cc0f88593169e4f445ab41f191522cec5fa4173844a5dac0f840cd80d6152c10d8221000e05cc02e8313075a01a40664173815e001c110806b0a961354112819d02e60ba4a3385232f7236f410d8acd2b1614a418980511c7a440c175836505da3bfc1a18f8686cb3d6c1008343829622a452842ed815e0884035854b09aa08940ce800702e6519c189805105d2440cbdc8dbd0a46562c294821b159a0bac28e841b015e05cc18980511dd258b47d942eb9eaa42a4930910d0876401a0b9c249044a001c035834f09aa05cc8548417215d05ce124851f2e8650c40b982eb06ca50720b9c2490816105c17692532a1211aa035c06b049202bc0b9835d06865d0c1248bc91dfd0d0e035824902e60d7463380af03f618e20b9c06b18ce09240578173221e0f8c8f5863682e701ac8558f5718ce02bcb16915880d7001c05784df00d60c4c02890ab1eae20c402e86890e7a1c4c1f9924104c20e84180924e80d7137c057806b215a380c39e871302e60e847ac8907248505ce03590ad015e2f84912808324b101ae28684df0626014402e80af00d63e1c7748be1121a3fac7fc83a101064012035c50d09be0c4c02e8051106202bc0358eff037a2f847a483e31e2614bc7958f530c82020c7ad83a109863d32035c4df08f6001c189805110620174110806b1aa20d0c58b811b2f4a39c42508493011a05cc52943438a1a137c112831300ba06740288831015e15347c690a707c6020c47b90370742011c84c8307300615c403983f3075e1c341a192c50fe61bac85283f7306901ae189805d000e02bc7018c910e7a0014384871300d614441c944df800e0884189805d00a2137c71e8225015e543466786ef033a29449638abe89bf137c93146ef81d62b9a31bcf571b52456221dc0330a3a10ec486962d2c565f249e68b0a8a230e8447744df815e3d5c855925d12424022175c0af21520bac91040498c9225ac42b4007869602bc10d851109be0c4c02e8637000e402c28c87e30ffa3e7402496131fd5001e31b84df06260174288883104360d2c11280af000e0ba41b096130d121cf4384806b008e442a003c63709be0c4c02e85111062086c1a580af0dde2e040e887fd0e6a001c021804922061d7c8d9922703d609f412a82731b4a4612377c34b015e13541b886890e7a1c2403580490c8246ca356c327001a0a640f5468983a232d44a1463789be144441880af1dfe) (ReplayFast.packedGroup 6 0xb3c0e38bd91df229fa0e3c76d0cbe53640e38a648823001c1ad90cb000d103e28b881e809b02bc8f2907912ba46e200ec01d036a1b8410d8e712e6a4fe40268bc519ca4a6c68684ed09ee1794146437f800e452444a837e803b00741108e4504360fceb5a8c6b044a0674003978d1ce20fcc566808d284e4394b3f8af108de0f3c5778b0b16622ce452b84c316650d3605789950699007687882252d6a5dcc0da88b7081e0074bd082a1000e22fc9b690d0881f089487881b5116e1444b5a8fe126a6103c5188575267e10448754575a1e2135495245118a2229ba2acc6410025155e12e89488a9b09744a489788a871b7caa99369043a1a1a294d1e904a245ea26cc4d9059e11dc2948b488a2313546a544d9859e0b2c5fb852909b22a62167c4770a220b445a48543059e31222a1cc450a220b44b658a988a2331145fb8fd5274612242a18a9888ef144454c8477188a0be45fb928b0f061fb4712854385b63122288c477188a0be42458fd488ef14a454c847717ee088414e82d305720a6c50f8b8917be31245ed9715177d11de2948a9909b22e2423b8aed089230ea26cc2d7057e31244508bda88ef14a454c86e112be2e2435a8aed188230ec30e8511189242e424a866909b21cec0bd817d08ee5fd2294c4a305a20b1416a8c4917ee2f6c5c4865f15da17e4be88c3b08f61ae228fc38729ea235a289c48f2d051446b628a988a0f3bec787975b1e6913d61b094b889bf39cc5b844c38c2e3ab2237cb0714a62c8c7168b1c88bb001c057911f12522c6c703871f300616147204433815e0fb420dc5191e29103e112978d14ee29021f9c007044a31421bfd031218641a21a0cbd107a62f3a074c0e90f2d0c1e219854284f3042c30987f50baa09e2181d57107e50b361f18e448523060c1d641c58c6208941d3928f1979052e4d783df15310396038851706061d4a062c47b2a1a12ca05fc5692695016e5d88ba107aa27ca022c4b3005900f60e28ce2806f08743d0402d807a16b4016846109aa00dc85690a9215e4a9c1bf880d0e26105c022814b2a26413a01bc03d09aa118401b803517020174af9873d0e26016c022814b2a26106c8ae405b88c200dc02e803d09aa2e04af987390f3a00b42d6925f25ce455a022c0511062017401685ad200e3e1c805891b040100b6022802d007a16b423084d5006e00d45c0824900ba01440e8900b0e721e749778ff9074254848024045805a3e1c0288313007a135485685ad209e36642e185c51b8a34fc8df402d88f600f423084d5005a016c05f8e85215a499c0de803717020f94124805d0e6a1cf41d092bd258a1c4c9218907060e368c03980b50162051c022872f22b61f749b28d8d082a5a4a05fc05b007a1354230847b0b5a0314124805d0742174405f87010ae215cc8a640bf8a2a00b423085ad1aa2426418385711d7a4bbc8268073016a02c44028147257a4b14c1a904f03824dc433180450e5e1f7420a845c808b011405f86ea818b00f426a80e480b700f426a847b00b6031402e80e5806e4842062c03d09aa0314857841d0492548485340c5807a11842d680370e0209242b9952122a9016e111803d09aa1184856926722b600dc12a805d12e22b7458480b505ae0afc597857515f500f601e85ad24c642ac8ac8573006e0174283403d80b600dc028805b08c200dc02e80c52be61cdc95c87390f3a1cf43898249007a16b4380846f25ce039427185590cc2452c8aa80830742455c032882884db47aca1240e5a5de4ddc8a6405b807a0b3484c8461060e09b414880511f0e00ac06285ad209e4bbc75e904d0382201402d80e4859b152c1368f8d05220924853808300a23e1c230802b007a03142d683a1115a1a14827426d8522017410e803d018a16b413683410ffd0a4601e85ad06ba3664827426daaea1bf48469613206d00f6856803700ba144c2a585ad005e00f46ef821d2c2637749f89110807b00bc01b805d0a2616b46ee873725721bf488890ad0b5a4efc3309224806f118401a821d0b5a0c4c01b803d221e0b34b0991eb09e900f601b83130b5a118401e87012e8615ccb3e403d806e506c9314037807a09b401b85ad08c20a4401a8e0b083a15cc7d9403d862600f2148c41d201509b626a8313052200f61a5803c806f0c4c10e8225098600dc26a8291069611acb09819510163b0c1d640378626087428884c30626087423080372412190494340378a3e16b426f9743081e0b3413680371959144695881952c2647acba144f59c1615cc65644dfac26443cba144c38bda0c4c26185271bd25f3410e8c9f0dbe3aec325859b0b3a2e0c27a961309be443c72c44f58bda327c2cc859b0626149c2d691eb09ea5a7ca128251232a19848c244f5882227da26fc8fd123a00347258ca889870c4c2b4803c88df16b480592e71f650d063ce92e7209d031628980c4806f00dcaed8684852316b49338d9922b905ce2b4926c807b087401e8755032a192417c84d5053e09a4676403d8ac61b7c2af84d52676089400d861f007a192414d82990b86219c3cc8d6919363b3c10f8145196605cc0c98ca10af6229c4cb85e11cfa35140c68fb682e70924112801b08c20d04b7d8173126e01b43a94173874e355201ec61f09aa06542379403003231fc0ca84d50ac611bc14396130dbe157c01e8249044a))) (q (ReplayFast.packedGroup 6 0xfac412820b26da3d82062c01d013200cc10d8e71011a31ac872967f1482037c0d293db0f061de406281d70c925e345aa80f114a607e42dc40f188a6447c58e40df84422fc45f98b4f20822a02062c099006659fc738808d2f1a086c5aa81a527b61dec994820d2d8a2992019c0990b6600cc07880c501bd03c611b8c2a81bf5b1405440c5803a0cd432393d8806708dc6158237044a08e42d98007184a30849f9865d0f061dec994803305aa2e5406285f92fa100ce3bc872b184a19740d2894d05be001c05780df01521fbc0a9812701e205441d98033018605e429d810911fd08de11b8239af1a026211bc0990a0a128ca1394870442001c112920117da309436a80eb0d6a1af45bf82c317a902661108007044a08dc5f781a50daa4f6c3c187ed01320f4c00382251c4a23d416d93931521026600e8225000e088411b8bef034a4f6c3bd876d26521e0c3bf87671862164411c821b01322d5c710820d177a075c14688f506f630e414c8007044a08845f78aed170d0dee2d78c69170e08a422b428d800e12cc10d8b5727f230c411282db058e23cc5ec88e7021a30e42d78c69045220e49868cb9187d08de11b8e3f152e0884b768bf527b61e0c39586d527f20a3454b80eb04422fd415f82d717b225ec9d0428d84422fd45c386b5187e5b1c23d851f184d08de71f82210da608dc1468a81093a5b52146d3f91c7e4a2c3c187ed051a02a49c58a9b27de55721a6c375229d0a3611b96cb05190b3e112838711ae0bb41d3428da74a1b5c5c582c716d108de71f82bf05ae08dc9c58bdd274a2a6a11bc2d71c7e088454096cb17f1071e0038225038e5e62104d50b15b507160038225077e0e1c47a413f800e0894625408b99ce2972026d07b03f6479a00ec13f044201341a5801d000e08940e283e305d2022ca97879721e206740e383d91c7e2b0416b8eb88117022c09f8225038a0ba41f18221009a0d2c00e80071b3e082471f88d7127a0e8442090f1033a0e7c4c542098442013409f8225038a0ba41f1801d21e2071e3058006838b04fc110804d069600740038225015e2e6cbdc8069112d04fe04583ad08f60e9c110804d132a001c00e813f11320d6c1aa83e3234504fe1ba8007044a0674bca83d90b6e38fc1c38b1114ba2cfcb638a3f2a720b5c5a3408b844201341a5801d000e12cc71f80a9044a5d3c15482d7038901360268209003a001c11282a91c7e2e34077879702ca071c11b804d2e6a4fe410d8209044a007400382a91c7e2e340778797035e02ec04d979f0f760b14045828d0e3a11cc6b0813e851b390c26a898c8117022c41c8dff007e4352104c21b009a08dc0e3801d044a02bc1bd828d2dda0b7407e839116924f6c150928d0f2e1decb438ac12652164c2be81d704120444057932d12824ad2146c1c7009a0dec18b831904364fe4b9a801d044a05140d787bb0d3a0b141a683e3263a500c67284f709f20a344b694cf0f2e0e8c23d82cf01de54621a6c0af06fe000438787150e261bc4407873d0762434487897a10aea15cc1b185150b0e17e41a643b1815e0ec4bde954f21e50ec6057954f20610dfe0578f351df65d1c787437b84364fe4b9a81c706f61eec09fd1d3027e22fc8a4437b875a11ec026801d04df0e449c3826e847741a412a91b0809b08ec026823705aa0074166c007044a2a74b7481c5a7463ad2026c24d038e01340e2836d07c60b320e2c1c7009a086c11d824d059a500c9688017038901360e3811100990d3605790d1117e15d4bd080710d020fb452a832720d501360e3828b049a02bc1b0804d069a3ccc89d8e9720ed0d3600382250b6a0674996834d03f6411a1a6c0071b8612fa167c007059e0d348f2913d076246e21a6c007015e16d479991b718e62322167d1c10b6a470a11dc2370476071a166c0af027e141a11dc2cf059a152c11d801d1c7e5bb4112973504360da426a8761069a02a46018bc127620894601801d000e31946318bff16b22f0c62b82df05ee164c0ec86170f0a16e44e790f4869b007468042cf859a38fc00e82cf012e237c46988b326362202166c23b1c7e028400e821b0ec20b349a2831706fe180435f809711be234cb658880859b00741128d15096243bc4c591df03f2067211dc92504760d34166837a86ff19446cf83611b790dee86b8dbd0c12367a167c01d014238fc1679344869b249411d8567059a435a11dc21b04750b3e1b383630a0108de16d81c7046e0b5c1c8828b05b603f43cb8ac10db20074137938708f60eb41d48367108218b459b8e9d21e215046bc423785b60b5c15441c7844a007416780070436071c16d8e3f11ea2fbc11c82d50d9a069417b837b0ef617e49c593290aea2d5c6fb8c30838f08dc0e383e3003a089426f90f1117e0ba409f41c7803a071c607413f815e04fc1a6837f21a236a499f41c7838e086cb9a801d015e187422283ab049a0b5c26f897b08de141cbd090d114aa01c465f83ed20d511be00e81eb0eaa07b40068e4309da4adc60a41c784365cd40e3823785ae0eaa080c84509aa04020e3c2070452389c0e382370755071e0eb801d2dda0894167800708de5d3c5fa8a8117f22f345f787710da6071c5f987e526e911be0eb8225003a0b3c36a82f70f061dec3f6876d08de08940038c4717ba23d49868c2b0ee2530a237c225003a) (q (ReplayFast.packedGroup 6 0x1a8c75c40cf803a000c17c82dd05423a2c01280df019e14c40a980fb013208dc1b080d71a0108de112819d0132000c003803304120f644d88b4682a708e488f40fb803a3a2c17c800305ba037c067823f0a6200949fc823d05425cd464480fb21ae054c0198ddf0472077e0198099000e08940dac19d07b23ae20a9c099062e04060d68d0081f70a840018099000e089408080fb06e2112c746830b223a067475c8ac12dea361a080d7352dfe0a84001809909620e8403e8027259203ee01981c70472377a067c01d05f2000c16e80991a0a12ac001801d05f20b7468293f910923ef404c86bb1d165cd430f829507c636f4067844b1a32077c0da40cf800e089401994c51149009600e8ea32519000eb9a8099003a086c16b8e8b0006009406780fb02a603f494640fbae6a086c06797fd0cd239a430f8c890db20b1c0038225174606040808dbd0f9a0a541d48847003e23b2067c61f019e51b407d4153804a000c00e82d71d16187cb9a8c890db2026400382251cd25ff472f866901fa054c1b0892d1a3236f40da81df0a62142418b867d22e1077e7328d80836b001c11280af171a40941d48d811ebe23b40fd806d077a0fb4942415385ae0074745861f01fa000c73497350132001c112803302a60a54a6283e31b7a22920a9c01d000639a436c82c705ae211c0088025256e142c41c8531006603f433c8007015e3d7c1af8def28ae08da012c003003a0b5c745861f058e086cb9a802501e2584c14a80cf107203f443b4025ae6a322400e863f2a860b02001c01d05ae3a2c30f973519121b64163821b0cf24fe404c82250d2e1a3c34a81530c9206d400181df004a0b020efc1b5003a001c11280af27665ee41b1852306963dac1618fb91f223fd448a81df0fc63ffc7d38e0104c20bd2161c537217e4a0c112825507ca362c39e85c90e2620fc98f88ee836b0074761928c80070b5c0a9801d1d16000c0da82c1858e086c00e86491d9e187cb9a8225069e00cc080881b118e0a520dac2c705ae0074745821b02a6192430f869527f25cd404c8225004b4b44012836a80070b5c34b8153003a3a2c30f86950c9206d434797351912086c36c8679044a02bc9d997b90a460d2c16082010586515c1818f7b00061f8c70082611f2a0bd62a68faa858700740578ed90fc63b6c2a6919f1dbd0b0633c82d7003a1a5c0a98649036a0b041618f1f0ae63db49f483e4858719e405794570606000c1d08864858302bc781945720a106d628c85152181054e34b801d05ae1b6416382210cf23b0c94681b5077e054c29882c1223e381c14642c18132001c11286a306490a3605790db28ae24a20a9c153036a0e8434b801d05ae3a2c30f8ec3251a1a54347847b04361b6411086792e6a0264112829507c61c5ca3a85ab0ada0a347038587101a1c4c47782c12ce254647328ed88583086c11082d708f61a5c00e8e8b0c3e3b0c0a9828d0d1e1b64b9a829518ee006411281b5077e0e84a3a84371cf6026400385b70b6a3f1c27e88f107d629ccb588ba4851b026422a9539039e4d249c3893a836b1a5c00e82d71d16187c72f81531d861a54347847b04361b6411097350132089404181b5052a31dc006804325860c8428596e706960ebc14682c108aa36ba160c0070b6a3f1c6d7428d813208940ce96712a3208040e78fc71f8238342f9852d03820cc20dac697003a0b5c761928d08f6088433c8099044a02bc29881b5033a59c4a8c90db223e24a410085fb28ad06d616382d710721a5c00e8e8b0c3e397c0a98083013214c4723834b29823b0c23d8221000e06d411b85b701520c3443296ac846f447c5609026836b1a5c00e82d71d8611ec1108099000e16d488f953915820fd47c8831b1f4d054e00e82d71d16187c34a82c704364fe4b9a8099044a03c4b098025aa920a541d38839004903ee00e863f0c820dc490f803281334d4cbc68099284e1e8c36e822502a6548404196b518d600cc07d852a82a702643d1801d02a6192407841539ce20274bc68099230e1e8ca8e83070a7e1a52078d1eb06da00ca04cc221013100ce00e8225006502660da8099116d00ce0198476818b03ac69b4099ad6a2904738809d27f24d4cbc680c5000e00cc1e781b5003a134476186410726124c0a9809919ca09f479896cf057e01a456f4099818a001c019801d01325e349fc8641072603c40a98ddf0b6e0e84761928d079e11ec31a823704ba0b74150823914ae2c2cb638ade847302bca8f4237803a4a34b9a93532d9e093c8cd845d07e5054e0da8e1081e302642b791ea818b031423d80f1044a300cb148c0081e35ad40628099003a089423b8ec3251a124c738809d26a65e3423d80af0dc229046358641285237c46ef91eb18c25eac28a83a1272210540cf82f10f061cac0aa93a11d7a25047d840c588f60074003822515162b0c0d282f50ef61df4994881d2f1a39c49a98aaf013a29a4a2796b508ee0264ba684931d862aec94694331b8e17e466b8a4128523e3204cc2c1003900ce1108099046e00ccb3f80c517f22a6c9ee87830e5603c423d8493188604260758dce81e3543404c40df9d460072062c033013206d400e8007044a086cbc68e7116aa02343708a4118d622dc32490e52cfe37c423d80df034a4f6c3c1877b0ef24ca406285b52d8a001c54a8a9314ca) (ReplayFast.packedGroup 6 0x3d7480e8ffb122a0c0a04dcaed270e26c46424099a162001c112902522323d744f48432812f000c34e809f06e2584c06b408b85aa000a024c0030d3a027c71f801d044a18fc16d86410c76054c18b826b0d89009603e8003035e007400382252e6a4fe405d87bb1cc2027c04d808b004a012471e82f9058a11ec16a96e9053e36bc7678aed027d012600180f51ac200fc9dc896b05ce13b4b704025800606bc05d809f2e6a4fe43dd8007044a5e7c00e8153004a012431f85610ace0b6406780551d862332045ce6100fa112c04c801d0c6a5cd400193f90f7606bc05d809701150266001801d000e089471e82f908f60b54b7493870619025e04d8003003a03d4243803f277213b45e2942f1d15022e00e8647089619043248003035e02ec04f973527f21eec00382252f3e474c660899b011602f40b290808117000c71e959b05b63a6a03ece3f0005010e6658f16804b5bec1b580328007009404c80430442000c6804025803a01f414c8097004a010c11080030132317407d826124f5009601280970086088400193f92e6a02842e0808b01f6147a045c043044201f415f882d04360264b768225033a000c0458b15161a2c3c5888ac915d6185c2c984b68117026402180031a0e088403e82bf105a5bb4112819d05e21b543c187ed01be022c5a340df81320884b7684ca81170bc43c28225033a1b540038af31a562cf45f494350c2e273a012c07d057e025c00e8269251a026402182212dda0094112819d0c7e000c00380af0066438404581c707b20f3c1678b11168e34ac5818b3f1a0e1b54ba59435300628fa03ec01d004a0894021819d044218fc0018099000e0b74324807d0066438404581c704120f641678b11168e2cfc6838dd680fb4fe400e80250086088411e9735053e32243248099000e089403e866f1c761c142d08579074e5e7a021c043012f0074324802480870884021809701be03c403ec01d004a086c31f829f03025cd429197f50ac2191400193f90132089416e866f047a0ad4382813b107e14c4662931f2dfe01f401392c90962335450140f1804a037c00e8269251a0a6412e824d0c7e0604021834b015e086c3aa80f1020206b420d8f02835b02bc0d681f507da01c486c41ada182423c828903b20c21454182857300e214d40ed4101803a09a412e824d000e02bc1008515020215cc0d6807126a20fb43868f7d1ef2224c7c141ad9db607d476c41019f2a07d47bd40f1803a009414c821b0eaa446206fc01d004a18fc06f8054819f007431986450c7e08946938a18808701a40194025803a0be4012826b00060b7402193f9047a30b2021c02502a6190400e40258006026400e82f9008603c41948153019e112c0128c5d1d7230d49c3842d14a100960218153003a009412e80030132191c11b852701e2025c0d683a7075a33ec2558c1508ce32a439f40cf803a010c11b802505f20934057803312ca1044067892907da01c4b3e40cf8006077a021d735003a009412e919b0436010c067946f01320be400180af18e2340407d8c5d1099033e00e804304360be40018033243e584c63881de8087007417c80030132001c1128043006606d4067804304365cd400e802504ba466c00180990202357c0d641018066000c04c801d0c8e0be40e284ab0201071604c844f0006089400e864727f2001c0e281f3039e23d20f9d70111ae10bc35d8478839f02640038225039d071604c8007044a0e1c0e281cf97de5b144794101803a009470382bf04365cd412e919b04d24a340018099044a28a4146911d0d0212b42a98a4e819f010c019801d0436026417c8003000e08946ef9613223e06d2021c003003a191c01282bf04365cd412e919b04d24a3417c844b06c2033c080911f03e6073c0f58e8903da28a402180190cda13b4228937904661ab411682388467093411f89e911de138427384e90e1a1c4c375873d01860304975905e8203026462e823901f63402067c01d004a0be410d8003013208cc06784ed062e54cc080423388960074b9a802504ba466c17c80030132089432382bf0436001c514830b095644740ce8eb90b6e2bc49c393b114a1033e04c801d004a0be4b9a825d23360d8410d800304664d6c06780a12e6e0402067c01d2e6a009412e919b043608cc9ad845106c20be4134928d049a000c05780cf2592098449490db2a8201c42b9871507da08fc4079043064e561c88e42618132001c112819d18ba361c75c85b72d6108ce04c801d05f247f41b086350c8e15241b0844b003a5cd4012825d23360d2c0018647057e086c0f581ed14520034021801909da13e42289379003a381c134928d049a02bc130832705820b0c97589690e7a08cc77842c3803a09a494692bf047e3b62160c01d04d24a3412682c1257e08fc78084151e150b067038007015e4bac4b4873d09fa03ac389841517c9098600380af1ebe36042f883ed00e237ba07dc09901f6001a11fc24d015e27a4477870d0e2a4b144078383047e4864850895d249108fe1268007015e0fb46ca909e8473093405790c4846f0f8c07840cf803a0be400180990599009600e800327f25cd417c8e8b05ba322411e821b019e03c4293961319d2009441f899b02a70dcc9048032804b000c00e82f905ba0a84012821b01e2584c0a98099000e0894bcf83ad01f7))))) (q (q (q (ReplayFast.packedGroup 6 0x2a84664850506e6303a282caa1181e089c05585052552003465792e28c0f17ec30382db2ce20d049a4888d1275184e309801c8c4b181cae145fb8bfe18145c186cb10f115ee3538b208a6b382448844ff8bce13fa0c9cd4d032513be016822687f313bc1fc40258696009205cc4c5017107e60fc878a871b0c941c644ff8af619da045ccb101150dde1bb959287f313fc29a40d18bba03421ecc3f907b217ea310c3df173235ba110cbe304410bf617e83c08c2b0f741ec809a8c270fac04e460b85f6057c0dc4609ad0a0eaa0f4c1e9044d180e9ff82d88bf70f6c05d45f7a01a0602151d297054517ce5d98913122e29e430a8b6c8bb7176c88243fb87f617960c782268bab176c33981de8ba31e1c38245c596f203ea216c2e501261cba1f6cc5d085a130475c43819f163bb480e8fef20360e047d0415b8c92056a0a9cb2300c6054a0adc5630c8618c49d481950a7a056c1d38b3706160fb4428821d12550fb6754859f25460a1cb4d95512639056e2e288710ac618c49d481950a7a4a8c421852b07da021c0ad45c5a75217061d683f280f70e9c03d8de48b7317dc801414b8422089a01cc0390085000e001814a80b7000c02d42ff80060bfa2dbc00311d50fde00183f68b67000cb1f434380060d0a175c0030c55001e00382ea8b5f000ca7440ad800602b22d5c00319d51686003916c843f001c10f442b800610aa2cbc0070ca5165600386e68b0f000c55645858006196a2bec00714bd15e60018ccc8adf000c67a454d800621522a4c00310a515060018ae08a7f000c56a432b80060caa29dc0030d6114d600386208a67001c3554531800e1cea295c0071c9d147e0018602848b000c12240b9800602e227dc00709f5145e00189f08a17000c46d450980061b22283c003191d141600386be879b000c1e6450180064b3a27ec0071a7513ce0038d4487a3000c1e844e9800648aa273c0071e7d1386001902889bf000c5ba44d18006165a261c0072ac112fe0038faa896f000c8d044b380065172256c00329f1127600194fe88f3000c8364477800621ba239c003289911be00187768367000c0d94465800652d222ec003148d115e00189e488a7000c3d943f980060fe2223c003252111160018ff2848f001c12344378006431a219c003198510b60018bc6884f000c4ac442380062f5a20dc00326c5104600188a28813001c7a343f580063b321f9c00310150fb60038d3887cb000c81643e3800628da1e5c0031f7d0eee00183ca8767000c81c43b18006189211ac00704690e8e0018f68873f001c6fa4393800e3a3a1c8c0071ad10e0e0018c3c86ff001c337437b800e38aa1bbc0070c4d0d7e00185948683000c4a2430f800e0c3a19ac00706ed0cc600384f2802b001c00a4327800e3132192c007193504ce00381328637001c5d1430d800e2392185c007114d0c1e00197268607000caf542f58006416a173c00318650b660018a34859f001c29942cd800e1022113c003044d06e600181b88587000c4ea42c18006218a15ac00310bd0a3600189e084c3000c4f9424f8006278a11fc00313d508f600189ee804f001c01342398006272a11bc003137908ce00189c68463000c4d142258006270a110c0031401086e00189f88413000c4ff41f3800627020efc0070461076e00189a4839f000c4e941c78006277a0e2c00313b506fe00189d6836b000c4ee41af800627220d6c003141106060018a0482a7000c510413f8006271209bc003142d04060018a1c81f7000c50840f58006288a078c0031399037e0018a2481b3000c4f340d78006269a067c00313a102f600189ac8177000c4dd40af800626aa050c0031351027e00189b8813b000c505409b8006283a04bc0031369023600189fc8117000c503407d800628f203bc003142501260018a2c8067000c4f6401d8006283200dc003144d001e00d80038006001cb3f800700fa000c25181af003a1b84b5a8a4118d622dc32493d9006604dc012c465146214aa003c0070066000c71f8069038d001e01280031c7e06bc786801d000e25541d38cfb1a4e054a003c0250006022c34e809d013e0234b9a8e3f035e3c3400e83130632025c225864701420a6c64482db0092075c125977f12a2195c03b80db01760ea416290df013602bc00393f30ef64ca435080bd2716111c5af40bd95da2d82003c003015e0ea41ba80070d3a027c0468e3f068202f460e8c0918222d440df86cd0bf2394c10687570eb61f243d88423084e0eea05ec0031c7e111c57a8c0c815f08940578c1b183e2bd45e940af844a02bc9c58c82815f08945768c8681370894057809b175e2ecc9c58b7a8137001c04d93f30e461e0c08687ed174a38945d340bb804a000c18c801d012e06bc786869d013a112cb9a80a11912191c04f804904965dfc4a8816500ed026e9238b7280ef5cd40018e3d14620362024c0250632000c02480970896028400e829b05b60d843248317000e022c34e8e3f044a026471e928d074611ec03b819d204a026cb0f407780060d2c0a28007015e24a488f90db13d2381c14686850b6a293c2fc87b500ee40d2050c01d011640ba04cc61f111d025e012831706320074024800301161a7404f93f9035e0be41628e8b0c3e025c94d824f111e20e494683a30006022c71f834b015e42c404c80ef1362) (q (ReplayFast.packedGroup 6 0x2c8c2538b1c80f3003c37292d702fa612c2499141192e3ff4bf5800d002e5fb4474404586b2309a007c00f008a02a40d884dd07e5003e111804501520d14007808b07e6147c6a695fb270e0c0c23d80632f9a500423780150de90116022822301160fcc2be93a30a3d01161f981450446022c36f83450b8e03f407593a32d8a147c144844d04f62cba007c00f1a9a0fca009c0690449003e007856901be03d402280e3001e01e416a801304d60b5c01683d907ea44740548c53091a313a06fc21d09ea004c69380de81eb003c009807904d61f7a022c00f0696088c03c82d5043a0afc1ba804481bf5f340098079043a0f52022c08b015224643c1877b2652011403181c5011a037c08688e681c7003c2b4847b001e0d2c0098079044609ac10e82d7057e0b541ba85ad011602a448c87830ef61df439587b126521db440e804502ae038c03180f482af2d345ad865f287634a470986d106a5038e1ba85ad1bf2513ca2881d71252447c703891e808b1ec457d8acb164a239c6fc85cb2a79003e009807905320114009807904d6003c272855f02ad003e10e81eb00260114372807904d24a3412685ad0e862a8c0ab920d001e005c19080e3071a2c5a0abc0130b86158c2e84037a23e4d3c86d40138026132401b856919b500de03c83f30aca055c1b3803682af0fcc2b2821d180d01e603c8357031235ec0ca84d50b8608741ab804504461b940ab8399280642e400c82dd0f8e34121c0c5ad1e523ccc3308efa86af15a40c4c15700f2062451596e521e24aec560879682af055c1a2c56907e5055e03c81570313171c3728045043a004ca10415780f228acbd890f1005a57741fa40d38dbe400203cc223053e1b7c30f8b370736221411186df053e187c59b839b003e0e5c28280790faa0d5c98483c1186e4a0416e407984461b7c14f861f166e0e6c00b800f072e14142e1859b005a01e432092a919824824022834503122f7c1c04079805a166c2e186bb04461b7c14f861f166e0e6c03c801f002e003ca9483970a0a192c47e80d3052a14240ab88490312481c52241579272125413740d3853e187c3258b3701a60e0c23a92e52d3e0b140ab854929060c82284ce0d1f82115499e88091f8d141610e889d0a0a1b7c59b4505843a13d61cd8017280628ac64f44c9832a28ac9df836d1bb601120f5c1ed0bb207aa01bc21d032a14f467b80368963519437294390926290a203d5ab25c10e3688f838d21b50f5636f82991d110e362b98e0b19ae40ca191c6df043a150c17ec7550c3e135432742b3802a0f52156c38d080d0a2600a9660815b057c0564107820e34da143c2550f2d046613180fc81d357a49a792bd100a17e478b40a581d20a1c10c86e30c3e00b408c84ad05120d3c26a82b905960bec68d85071aa60104b1980a525362402144c0e9050e0b44169802d05720b2c9588508823303a408c82878446111a08cc1192abe004401697b928ce187c6db82cb05f90466197887281d30b2c0748119031a389a08cc1b701d245ac11182b91b6e57446a9834f12f903a611181b70dd204649fd82cb01d20a1c2588289030e58cc1569477056613c41088c770a2e00341914289836e088c16580e9050e12c4144811927f61ba40cb898f178a083c35d84ed0a2e0f04008832386461822258c34f0a7a58cc5e2819681d3086421c84ad05a20b2c08c93fb096247ac5bf80e9015112c610c86e9065e346a08cc1b70dd20b2c97681190c5212c415785e71b9a350c9ea44b1a5da046431486c3131e589c1568c04895b0b4416580fc890334542588e42884f07ec87e437980560164ad740758b26024c17281ab2cb608bc51c86210fca1fc402c805f26524d642e9857300e2109c03a83db06f1109e4c986ff295a041c3a243db81260494090854487b3113452443d5affa0c6c80b424f849e018c56c4091891a4d5c3f3881d26461f943b687f107be1b3c17094f329b20494a21865f256601fc34185cf0dee10b404886fe861b02f454483db07aa0f7c5408a851a9a2a2a04fc0150db2585a048c09119dd000e16d8003150202f40338a508007027c16d80152bf64e1c23d8e69061a0f64001409f85b62a5c032809e84df0b5c2138ae505a609bc27a80670479109e13782d705a613d416d96ed058e005433c853109025ff423d9387084e2d9c26481250fce4c8c2568150890319a428284812a724e1c033824e8a632a3471880d68a0b00cc7188b7689eb0b6c00a86d91b2629b45c3847b09021a643348b8484df0b5c169826e89bf0faca06833c895b24ecafd934884df0b1c16d81b909be13d423d868f2a7209bc2828569043a12b46d7868f002a1b641df8a43016e24a2282c2270b520eea27ac2db01fa112c00a86d90d320c6ca0897cd10ee089c27a83ba89bf0b6c07e844b002a1b646b883bf09be11ec5438b130d3257eca08893b17524ce45d244dfa20e137c9c38063047909be00a97fd133611ec13743fb96ca2ea470f8ba4861b14ac43c401589aa0b4c34685fb0bfe18141fd80150d2e1be200ac505061a17ec36c868d0a6221a400a85e5199231d411345e58db21a342988869002a141418686250bf61a5c3178b3707520f2c30390048a63141418685fb06e20b648e3853109dd14162fd85ff0c0a18b42f28990861b0c346bc830d0bf617fc30286d90d1a) (ReplayFast.packedGroup 6 0x1aec3608019001e005472f8003013e1ad417340358b3e16642cd86bb0032009c007817b030a061c03d803505b6323416384fd013e0a7c6878db12fb2583201ac0270b32003c010803505ba050466f926a806b061c0c2800f027205747ba40198b860084029803526fa00642af856326fa1c141928cb70522003a00cc4d5006a157c02980190ac61c1465b8325004e0084007928f074e0eb4b7d888509fe2cb201ac02700a6031401a855f0ac61c141928cb709aa01e413482d51406008425540358dbe087401a8985001a5fb201ac027004200b41e6801900a6031465b83430da2091417987830ef21dfc3b3855f0ac61c1419282e719321354208800f0b5a087c0a284b71d16037c1d483751a4e265c2798a4501b603dc4018ca704b6146401a868522d103de01082e7068603dc376868108fe372c08040f7a312501c1aa85b681bf11ec2fc81d4818b0084016841106465dca029c079004e14ac3188851061e03140108649032a00b420885631ab6157c19286310c7a1b7c94680530e8e265c126856d166e04ea062c5630dbe031410e9569130903162af856310a20c94318830f0c9214ac0628997043a10e2062c6310dbe199400740798dbe003c2f0830b00f203143188664818b01e436f85e10616003c06280df0329031636f85e10616003c06280df8c661992062c6df043a0bf203cc6df0bc2158c2af800f2fda0044156405384e2094c12240198ac6157c01386df1ffa0cfc00c861d0d860c9442d981f067e157c482853516f9009e36f859d25f2157c2b180270e0a0c940298079018a009c02986df25f21924319855f0b3a037c220915281bf1b7c00792f90c9213541d092cd1405031601380530dbe003c97c855f0ac616743828325196e19241c8863309aa348c1e483f90d6e0e840c6830b132e0a5414f85e104d2280a029c6df001e4be42af85630b3a009c3828325196e0e443198021074e0eb41c4899700a60f2435b818d052a060c14f40538b3a1b7c00792f9074e0e2418585e1004e32dc1c8855f0ac61c141928997075a19243198021087a1ef497180c500a6045c14f80f72689014e010950500a60532062d2e11cf9009e36f800f25f2158c2af859d018a14ac42884e7064a009c1d3819507121adc1518997086a081a013c6df25f2157c2b1859d018a21441928079004d031636f800f25f213542b182ab0a660e240c940278dbe003c97c97ed0022157c2b1859d10a20c94273863102b614ac26a8021089e0e5421a8027040e10fc1c48996804f212c13882530855008600786e50aba5194013859d25f213542af802107120c9c185839f0d86178c11180c51b2e056c13882dc818b003c37280270b3a4be42af802107120c2c2f08c9709aa152ca32864930964b5c1d0817f260a5414248840c80f32174bf64027801e1b94013800d002e03146f485c70b3223a4a1b8ebb00f20a740c44079801e1b9406285c70b3616640c48cdd269a01e4013801711d20064224800d256e13c49bc81070752134c0a18db9087650dca32802d0aba06f4285832b01be5b1429d41bd81ea00b20c4c00f018a01e401380170dca171c2cc88e90032112400692b709e24de4a1b97cd10765194248855d0312080421585f902a601a429d4189801e51945ef8c61082a5eaa0a1c079001e009c00b80c50dca171c2cc88e90032112400692b709e24de408383a909a610ec6f494371d765194248859b2f9a20ec9a68185030e050c02b82a1049654cc016842b1cca1154706936d0269041e00797cd0dca0e8473b9665287103160138017001a01e400786e50c625fb41d38b3711d1009e03c8449001e0314013863d0c92056c3188271080a4a34126946504460c1c2b1855f005a157437284e70f32195c1928997043a15b459b8985075211ec09d850b020e14ec06f41078b5a50d436893a705ee1e0c3be872b103a1a0c41a8583101a1c4c08384151db2169c4ad413b8b5a15d4bd085150b064e9c4068713020e10543cb4107a136548c78040c580f2009c111800f28ca157427382dc804f01e4372934d130a009c062813b0c82041a09dc00f28ca0eaa083c00f28ca03f45ef802d0aba080407a828e818b009c00786e50b8e16642cd934d130a01e4224802d28ca157419a8cdd2cde2eec06280f5a23e381c03640c58a16294c59186d1018901b62d68929123e436a013c6e5269a26146f480792852377c8f58f8d01ea50dc75d8027049a003c2d68269251a4e9c66b84e30ae2436c1b28def07424542013c6e5001e01e4a14934d130a03d41118de923d650dc75d8ddf1f1a1464be68449005a51942ae85ad053e03f494682dd05425acc09d8405004e5eac0368309020e080c86d4107837a142c29d81d115821b44083873c81eb003c8f58f8d1bbe37a403c8449002200a401f831d01ea3aec111800f0dca171c5c185991bd25f342d68189049a4e9c66b84e321b609741b285eb207a37ba0c4c00f28ca157414f9499001e13cc2f5817d0806124ca1c40f58c822e6a03cc6e501ea0714006818901ea003c01681c5001a0d54008984b092601e47fe881b08064b3426a81f0838b03d401681c500f20cfcbf691ec838b4824a1b8f4a83135f345cf921e81eb003cc258493268600b4a32855d01be4d0c07a815780c6060207ac00f28ca1574071c4e92d8a054a06fc50b14a6))) (q (ReplayFast.packedGroup 6 0x66c36e84db0616125422480a905b248541518b7f184a308c181829701160af45ea42d98602020c4b797ab05460b646128c2307d616e212cc0f304b10cc61ba8ca48657164c34d4327abd20b2c18243239fb63f92190d4b909dd0c760ce824507ba0f3c0d7430f878e00d2185c49f04cd0a0614094f0860b081401a430381de110a17ec63d0c92094a176c13b091e05ca10bc21700690bae0ce86cd09de4f9c1e38b0f06ea4632174c19d14ba0f7c11842e7a97200d216cc0a901e62dfa001c0030be5088600182208297000c0a542ad800617da0f4c00303d10aae00186028547000c26c42a180060bb2148c0030b650a3e00182ea8513000c2d742158006085213dc0030b0d092e0018584848b000c2a6419d8006067211cc0030b8908b60018516844f000c174422380061b1210fc0030a0d08760018500840f000c1e8420380062f8a0f8c003180507be00184e083d7000ca3341dd800611ca0e8c00308c90716001845c837b000c22b41bb800653520dcc003088d065600184448327000c4224189800610ca0c2c00307c9060e001927e82e7000c1f1416d80060d3a0adc0031fc1053600183ca8287000c1dd414180060eca09dc003076104e600183a2822f000c1af41078006268207dc00305b103de001939081eb000c2b540df800629e206ac00316d9034e00180fa8177000c05d40c580062f4a05fc003182d02d60018bb2815b000c609407b80062ada03cc003158501b60018c1e806b000c113402d8b161a52015c7c10f1a1e743c887150f124af428a84171b525444a89958d004f02d4b544019800615ba007c3af2a6d00260018b6d051a0f7c5b540058006067411c83df1679000e013800f00060314be68005002a5ff423d86db013e006400484fb0af2501411182c7148615740168d4d01ea2c442608224804f03140078003000a088c36d800905ae13ec14f97cd013e50146f4844b1756006475180150aba06ec18997fd08f615e41638a43005a24649c3877f12761f2407a841f167a0fac59f4009818a00146468878800b088c0078003018a5f3400c802d069616b400484c5269a009ca10803500da001401580b702fa14fc1f382bf287212c43df87b707421c5440385772f4e55046ca913a80db03141c04005801e000c06280090dca171c2cd8599004e4d34a10831703be1314be68019005a0d2c2d6802b016e14fc1f3969b0f7e3a243858715010a00148789832806b009c062800300124d340369420804f00243728003018a171c2be9661004e260a004c00f000600d41d683a7018a00646a6887b095606e4234800906d900d600c8003001e0c5c062833100f22624a4d80c5000600d400c8079131205ccbe6802d1a9a39741ea80f507d901e6007800310f600d400c8317066218045358e5c806b003c0018317018a5f346f480191a9a0ea401a86df10f60cc43008b3714d61774236884880db0d841454035806a000c0078319003235340b981b908ed00d60078003062e031400c89890662526c0078003018a26246f486df12c20d8400c81b9062e0cc42e483a90fbe5f340168d4d195203540b6810707da447c01a850d00d9016e19284750742102200cc0030ad2016c00780032f9a006403c831728ca00b42d686df02e621ec6f68989017e0054744859b128e0d8487881dd070202dc03d847880b70064007800300f20c5c0b9887b13120cc453586228033088c0628079003209ac013c0032f9a190406f8370803303dc062800f00065f3416a80d30b3e01e418c81451a9a16b400c80ad00b6447c494802721b5016e062800f00065f3416a80d300f238541b0831717061724b5f859f0b160a7ca3284b7005a35340eb827d020e016c12782f10f061fb4b33823d2a762d2a083c5ad1f823f1c7068455060a14b491b88c281ef031400780032f9a0b5406986b300f238541b0859f053e51940168d4d093a03dc13e89852aa23f047e38e0d1012115207bc0031a9a003ca32802d05aa127470a80c52f9a034cb5f859b0d660a7c6f48079062e0c642d6809901ee11ec522829508620ef463d8e230ce208b207bc003005a353423c89b106a1037e069829f14d607bc63740c58ad2000a03dc47b08a604e42d04079800615a40078003075a126c1d38d4d0dbe21ec73b80171981014eab590f0806b447c703928d0b5a24a488f90db19ae2e7434240038446000a013ce070d09006601480ad2519000e00c8003193d008601095fb00ca03c2010c0650449000e013802100061044016401fa08607ec5274003800600641c9859b0b321aec2cf83d5005a0cd407a4003804e008401683cd0d76006436f80350006007c15082c510920084016841100a624a488f936d21b5014e010802d0822167c35d81d7303e25e45cd932d016e0fda00fc027004200b41e6824500060d0c20886d105e61df440e80350d76006400785ad05ba051402983ad003e575c6b08839128e4a347e384551c1a381c0fd86850269007e0018019004e00840168411079a0d0c16e800f006a1b44179877d103a014c1d483ad028a1dec3b686c10dbe0b9c73b8017003e2fac49490f1223e436c14f94b7251a291427596df0529014e0a2802700420f3436884110b3e1aec00c86df001e16b423d816502c6126c9468d6505ce24a488f90db0cba20d43424003804e008401683cd048a) (q (ReplayFast.packedGroup 6 0xce001844d004a093c370801b04c2129c06c803280a7014c06e897280a74d5c3f3932303560244073939e8017163c40b400380a6093c035800300124f44005405380b6014c168821914c501ae029800b09120294169806a814b002c24480530006093c052888d01ad02960058003049e0b6c446826080b70c1416983050016016c244805300d70b4453d405b840a00d4029805b05a2035a02dc00300161b4c0049357287a0b44526405380a6002c245800300b606843698009305a50f42c987eb102a04743f293290ba614bc62d848b034260b43f587190d5e020440a86d329f61f9499493590ae601c40e085930fd21f24075806a80b7016c005848b0342000c004982d0fce4c8c0a281b70519016e005848b0572016a035c48b12e6107c18483da80b7002c001800927a2093a029c05b00a60864127800b0342000c004848b305a1fc43c29415049e57bc130405385a6014a02dc1cf00c62b12029c24f2746002a001c00b0006093c02982db058e037c9d280d480a702d400580032716093a001c00b05720b4c168800280970e1c9f783bf0932109409e8b452ac900a600a83be801708f40318ae4801301ac1ef8053032a06f40a1800b078e08545a58ba505ca164c014826f17621b340048b65009608ac05284b9282e016c1f483290c7a159c25f83c280b72d945d283390972505c1f48329078a0db40c3831700b5029603583df00a606f40a1800b042a0f1c5a582e50b2600a41378bb10d9a00240258ba516ca185c3e787f70cbe34145b5404b974a2d9430b8ba907f619743e8400980a6002c01480090536012c0a1814128ea43c2025c1bd11c60652014c053037a050c0058dbb06720f1c004802905361f84555801517fa1484a018376805301ac02983df0286002c1e38b4b0b2606f410a8ba516ca185c087814103b22062005c00900a6050c0ca806b07be0f5c1ee838b070e04c43eb87d90fba1f3c3ac800b005201ac1ee83d707be014c004819502860e2c1c381310fba1f5c3e787d90eb2002c0de97fb2f662d2c0a08c5916c900a61fd87e109aa2aaa005cba91216243c0a181bd08960fec5d2829b021a1a440d183eb0d52029419494b91696174c21681d71a4a012c097812b115e1e6c014800a8263014c03583df028606541c38ba906ea06f4098826f08962ec45d28f712b2d04c603583df00a600240a18195070e2ea41ba82ef037a04c47b8805300d60f7c0a18195070e2ea41ba81bd00120bbc0988bb10cba088c22c4131856621ac23d9406801304c43c181550ef2014c00481c500d60f7c1278143037a06541ba8387175228fc2428bb108b609bc111415580d60f7c0298009127604c43bf8721049e06a40a181bd042a4cd45d2413180a600240e293dd049d0026029806b07be093c0d48143037a06541eb8155078e2d2c16d8bb1075211ec24d8ba90cba0024111823f08b25a4c41194b2801306541d4849b175206f423d8143078e2d2c2258ba5021a0b140048825026206620aac05300d60f7c0a181bd032a0f5c1ee8375070e2ea416d8bb11ee219740aa8b4b0b2609042258ba507d6116403187d70fb21f3c3ac8e1f014a078c2e9424180a606f403583df028606541c38ba905b62ec432e8f7106ea093c1118459047f1f743c2887484470fa41f5837d17490556029806b07be050c0ca838717520b6c5d8865d1ee20dd40de94b92ff60ca45d283eb08b21f5c3e780a5af162e92029c06b004a014c127406b80d60294130801b002a1b6413782b3032a050c11e83bf094a1b4c01981c502aa08fc1b481052761055600d823d27261fa43f287cf0fa612f2052c06b014a00cc0aa86e1089a036664980d8842b0da40c693de82ab08f42448155042a0ae41464215847a12240aa82d1038a068477c87e7264606de1a0939e82ab4e1c12740a5814a08f40a184830cba01ac71287e50fa605540cd823f202220940e282bb0519066e225836906fa0cdc0c683e9069a0f120aac0a5047a38943f8878527e6093a052c06b004a535c12784a701ad01ae14881bd00361b8401280d904c24f941278eb301ae129c0194053814a006c0cd97f108f6014c5cb80a92bde1e0c3958267016e0552029c05303365fc423d80a50daa006c0358a7b175a03ac0938dd480d7014c052806a833702941ee801b16fe29b40a98053094e2e12052c3dd29ae0c42035c06b094e018c526406b94ea57bc3c1872b016e144a029ceb309265fc4bf0402596c64d0c256805302da18f4012882105f206dc3748511014a28c4202840118da1eac17e827109262f140358adc814b0094029863d05f228ba029c2f9036e1ba42888821004a006c2568219045a0b2c15c8053092635ac304405385f22ed2012d343095a208423d82f9036e1ba4288801b05a20b2c10c82b9004a124c1d08d6b042a014c2928223185a3e14a3a862321e22e6c12040538d2619346cf887321e218641e18471063a0a02012c2f9057206dc37482190596144441080a50ab22a3c04180250486014c18f4199885a1f7207fd2e30031029614d80ff089a029200dc55d05ae066425180fd0df20cb49a180a901160c2c0cd80d90d6a006a0cdd005016e3bb20ccc19b09a606dc0cc84a301520b5c00a97f112065ff485c84d10cd601945ea889f16fd066e22682d70946066c32482a883370b5c25180fd0152) (ReplayFast.packedGroup 6 0x1f9c001821b264634b2000c0a70136041c00980012dda014c68984cb0fce4c8c03b801d017a049c34f400180a6026c009800100ce077402d83df00da02fc0c184d70fd21f943e487d3033602b407b838f084202e4062405b875e041c0698077003a12cc32e805b037e164c25b84cb0fca4ca43e9819b013a184c1c78459277a208c0b8820a80b7007432e83c729725fec1ba8329013a184c214845902d6016a033c001028a014c04d81070026002c0538077003a12cc26387e50fa6022c03383752d3a0172037c3c709dd019e32e834b27ea05a4037400180a6026c60c80e100a6002c00080670039000604d81a70026005c07081450002004c00b84608003002c000806701a5000604d8107098e1fac40a87e50fa6002c2a997492ea2164403382c1056a01dc00080d70e1a4b1465d95a707e2453a070c013002e0514029809b020e002c0c081a302a649c45f9865d00dd035e2a885810b7501be02e84610a1e1d4c0378073171d014e04d80130016039c06b8053014e02f401a84b70116034c24d93e703ba06b42c897510a961224782405380a6002a06bc00b00a600d404d80e701c2123400980d7020e07746b68171022503860a2808b006a4f9c07040e7806a035c073800b00c6038600981dd2dda026c00580d3017a106c0d685911a920384add40e788a2026c08380130016051403184b705820ad40698077058a086c170865f01164f9c00081dd035a1c3426785911a921e4c96287e52ea21fd42c0857f19161ea42a787f31c360ed2070c0d30a9e01dc2c082051df21fa43b382c101c2086c15f8d05000608a42fc825881c34acc1fe84190bde20ca04dc013014e026a00bc2ad0c2a08e2009c0170016055c0058067002502ce01a814b03d232ac2ea8b4081634d3c8a2405f8b224aaa00bc017014e034a00bc08b002e3acc1ff805f014e027400e865d021a59fc4fa80bd01d64044a0787d6814f018c0054017889a002c00b80630359005e00b80b101165f7402f83d7017a02742478ab3003a19740939011060e1f740759398802f002c02e831301620dac045800b00ba0c4c277938510ae005c05385a311d102c60458ab32fba017c366800b2fe25f1464b897508f60c1c0be83e90162197407080e707ae2a1409387ad1a821f74001872d2336053c5dc80b31325039e05e81270f5a1f74396869e81c3002cbf8805d062614441b984d500ba0c4c7618cec8163018c00e405f8016006c029c06300ed002e584800b2cfe16ac588819d044a22d445880e115ee002c0a280ed162a38940738053272e000c3f8810f02ea02c402f8f2a821f06740768b150d9a038457b82e1044a068c4c9931515d62c3414c844b0515039e0b88129025a0de43104053844a06741ef80e71621002e0708af701da2c5432f88b1116a08940ce8a51024a014c588800b07ba0f5c5838b0b07fe3acc34f8b0d09be2c3a005c19d044a22d445880e115ee03b458a8a5100a62c4437081250cbe1b3417081a301d6123c34f83850bde17d45528f4f0e4a1ca43e9881500ca2c1c2268c93056e13bc58785bf040a002c22f4053824a1b341ef848d192a014a076c225033a006c36c8b1105b61b4c1ef8a51011600a40c88b0e81c303841638b1481c30384076810f16122c4433a8225033a50b4b4083311615043e0ce822501da2c441ef86cd01c21144528943f091a1f943f587a90e32205404582eb16161ebcc038e391d06517c64585810f3e4ae4acf40ed8b560384370844d19262c22070c5ab021e0384162819d044a2c441ef86d32c0e1f943e987e90f9e2c3c23e8a51095612f40769254821f067411280e116220f7c58786d32c0e1f9c99182d70592000c6058a5081db112c58640e181c20b1452840e7844a06741ee94d7160d0386587801b162a19740ce86cd044a068c0938d4101730afc001408f866e0c8202fc22507be1b4cb0387cb0fd21f943f580ef01c21da440a80030532016402f88b1116a06ac57582e3011e02c437f806f0df61d1440080b9147203b451940b985c6016402f93290da601941ef81ab0172164c073822f0d4209e42b9850d14f902e6076810e811f016402f86d300ca0f7c0d586210172023c37d8745100203b4ba8810f8b7a143471783ef0ab503b6354858f03c1039e768909681bf190486440dd81da0d2206cc9b102e5035e9f3808a81ab5b140b940c1808e03040e1851a816b41e414391e8814b13b427b853d0b2d02561388253000502460d8837a80971c9c019c2cb0005002624c94910095000e0018009004a093a004c42b000603540528009089a2604019811b200900ce00180b501aa10acbf8847b0dc211346498033014a00243c187790ef61b5404881a905be006c06b8a7b110e222c53a80d90dfe4fd4049809506ea298c1e38a7081b305c4095812f06f24f1a06bc003016a035421586e1089a324c4c080a5001200cc3c1872b0036035c5d68909067603ac28981210246018c04080591afe3e1a06bc003016a10acbf8847b0f061cac3bd803303520b7c09386ff0162053a05ac0a50daa02d206ac03300c62b7205ad7db00650296001809101be006cb6280b48123000ca6b842a80d702542c886d505be1e0c3bd87810f6220541dc980700b214b42c0857f2902156c32c87fb0fea1e4c308833280b75ce43eb40338856000c01994d701ad)))) (q (q (ReplayFast.packedGroup 6 0x40ce86d500360bd49ed87830fda00a436b82e92c0d00a636c801b0052000452e86b5167d01de10c801c80d70674118888310fe0ba403a402185a20b2c15c82d30dc6086417d90f10d262b8c010821f00d62aac05281ec80d718b44999786804343c4012877109010076010801c80a301ac02f40398516005c3cb402180c600d401281b5034e0b4c01c82d10042123471280eb0fce4c8c9cf82b90585011e165803480873e3c0fa8fa48073018c0e3402180c6076a00ec035003a0094568401d806a08dc0ce83df03561b4c1688a4b091613343f393230596000c69682b9158d004e1558034801f003c08882f9001e0004189801300ba067436a836309de52e410286330ac2148c2a5805127e620c4230877b0f021db440a85bf0b1616442c68705059e06bc59c837f064a06a457e8b33281200449b5401385f2003c1b18367006a52e4000801d0c7e008414f8013008606a417887830e5601dc01c804680ef006c16d82b3051e04ec101847b2741011e16e8cb302e5004e322800f0a460dfc3828cab0025010e007836300420a7c9028003006a52e4000801d0c7e00e4021801b05b60c6c0a6813b013e1ad436b8aed18f9010e576807c807326c40014021808600e4007836306ce00d4a5c8001003a18fc291856105ae0a64010818f03be1c1469385a311f60c9416a8087060e011c17883e10f0611ec03b872b036601e4033c0b72d05008614c82d7049a00d4a5c80010b920afc01082d5008e0f8423d807700ce124c0d9807b01d601e64d9807880f74a341008d8b016e3b6203bc30700e7000423d86d105ee1df440e877f0ed21e1416f807300ee01ec05780bb0142197c6948ec10b621daca4b8275139d01ee03194e1033901de04b807b07ae2aa2039c6d105ee1dfc39080eb0d7a4cd4104806315fd011e0b985490276065c08f833a804305f4be284b702e61b44179877f0f061c843f6872b05aa0082021c00f06c60d9c01a94b900020b5c8ff817d057e5f140b982d505da1b449c5828f02761af41104039801e0d8c0c6804323fe00e2021c01d001e0d9c1b18035042605fca5c863f0a46000c2b086332f8a0b3c06c4039801e0d9c1b1803502fe52e400082d5057e0b5c18389190efe1e0c39087ed0e565f14010c28f027605cc17693351c4a4e845f3401d84d200fc17c8035003a03f4107808714290046af787830ef21cac247865d03aa373c20a833c801f1354007828b001e4b3401080031176191429180f50f564adc0088abc8043191400792cd0a460b5c07a822705421eac15f87f90042119c23183c31af6124c07d8860804300e414c80430626011c00c82ab00ba0082023c00f07c1010e1518039001e152c14582270002010c09f95b7163252e400c4043a59a003c01c828b0546000436a82270c8a148c15086330626018c00c8043053210dc0858d37008e0404a5c805d07a604da023c3f32fba03ac2744043800622ec3b183c08073003c29184d500e5003e324863d001e3cdc31e8649001e41ec0f5863d00ee09349668649012a0afc448800f040215d494681cd0e7a1c4c01c916326a2494a01cc1cd0e7a1c4c39a803921ba4d44889403981860c240238667227d003e03b824d259a4a340f586490c7a025415f889101160b2c114854b0132003c3cb8415226a1474975873d0e261cd495e803919ae4d3ca8895131e3a19ec33f82e50b263704a6c81470292024c3ba87730ede05e43ac8815105e04142e994eb0c1e0a4c13b8bb6804f147497587390f3a1cf43898735257a010c4b895112a26561c013400f813235ec03b824d259a4a340f586490c7a025415f8891011614749758735258a026c76d8edd1dd6010c2b985cd0d02062c7778ee5074238240078ee681371054796409980ee4b340f586490c7a025415f889101323bcc20a8f628133192431e92cd03d65e8403b8095057e2244045851d01323ee4a53900a8133192431e92cd03d65e8403b8095057e2244045851d082a4584a5392508117192477d92cd251a19240f5879720e20c2406190472062011c47f80b720dd01de29180f50c924b3431e809509f214dc03b82af10a101de29c87b90a0501ce17c815b0b2901b607d84a1040d019e0dd8048802f4ecc07e806d00ce0eb400b81b905a2022c02295fb0975005e1a5806700da0eb40a28017110a01dc19b842f029a21b412484610a1e1d4c039923f081648f203bc06d01b60b6c168808b03e234dc086851f049657ea036c44d0b82019e00b808306c2356c27693b300ce03f4a5b83a903621ef43634067a766005c1b08d5b09da020c01f83a90f7a182c42c4053a09242148448fa91df9005e07e8053002e036c1168219089a0a7c323863500ce285402d82130af5019e00084b705e21dfc390810526fd016e2d28a1480a7005c07e93b302be08b4226805306260d9c01f805110b252e4107828880a711341688001075a0694178877f0e4208b406d937f0a3e0414afd8a150156053200bc0fd002e0c4c01f8d5b27523584a5b84ed0192031c6b381b105a2065c01a80ab178a0074878831d00a1007604c829e802f4ecc2e04013ad72063a005d1bb29c9002610c8ad28003026c009800b00020b6cb768053002e07740e8830d0012018c069801d0da60b5c9c994b10005014e009800105b65bb404d80a701a602f4b2d82d7058e) (q (ReplayFast.packedGroup 6 0x9f4005800f00f201ac032829f04fa000c005800f04aa01ba03ac00b00d601940018487007a003c03a825500f3007c0024075801e01be015800480d70194001800b0bae019e00780b50f2e53c412a8f370be2479a032c00b04ba09340078061859600d4102800500874cb40fd91e5269e44ea008c1fb002100ee0fa8426805707ec021400b8016098c0158e8b00560be401a800b01962af4131801704fe09f49718061058a28546ff896d080e084c27c870526660dbc01d40618232002a01dd0550dc2001407d910e8057002c13180170515009e0178005267e22fcbd0802b21a1002e01d800b04ca3a2c01d800b0c7e009c13e805198e2001201dc00b09aa009c7488004804f002c320800b0c7a0994001802700424cb401d8035040a1e5c0fd91e5227601362b980f326d5009e02680272e850136005863d27920012013c00b0c7a37aa005c0270016097400182f900a20d2c026854b006a000410282df2e8607d4558806080a3002c17c802704ba000c028804d0a9600d40008005040a0b7c0fa80611afa064a030c06104023b6c7d380e91f29018612a8f192246039486e404d80a2002c013804d00aa5d0a026c05100160974001803d00c207ec0264061ae86009a028c00b004e0974001805100bf192402cc055000901461ae835b2ab101360218255003d009e0058027000900f617c803c804f0be412e800303f607d401a83231562009a01ec14b0aae266a013d10104aa3e6a005c02700160d2c72c9425016a07ec3cb82551e6e381401e4027804e000c55c918300971cd495e8048804f0a1c8d8400b804e1e5c05a825504763cdc005828a807b039489f400b9c0a1e5c00581fb227e01a4072400bae86002c1ae8a2f0bd2479a013c28b004e000c01d8ab923061cd439e92bd0f1e01243cb841d062a00f402640499e4e46bc193912e804f009caa680271572092402488951e4d01267a294a7228d009e013803b1572074c39e878f009600f490785e900b100f655c841d08d617a401e912d0825009e013805100762ae40e9873d0e26000c11482490372006c41082bf05aa09ec0f880a9033e0bdc3bd876d00923c9a013c22900be009c7f3405f8006014401d8ab903a61cf43898735257a08a412483550372006c23d82bf05960b5413d81f10152067c17b877b0eda012478d8f392e96104c2aa93651e75012605b935100920a9c046405180a20eb2013c03b004d014601d8ab903a61cf43c78051074e1cc402cc03d225a317a028c03b045209240c484932e420144bbd802784023b8c0138fae80a3485c7f384152405012e6f5954d235a37ac15182490b6a46ba014c015128d009612a84b480133c8400481f711f1004690980b11e85002686781f7225500160048005004a004403b82d100d50026002802500220b4452e4005804a00a40028b47019e06741ef88dd11c2004403a8008800b00940028029028a1504078819d0d9a0bd4008939301d61f9c991939f00bd00160128011033a012c1ef8219003a01bc049802500a2012c08b82f505ca1a7c39286ff020a04341b480048097009402880110052012c032801d00ce01e446a82f5033a0ae45818d2b0126164c17286cd00b201ec3ad877510560184106883503fd01ee395817902364e7a03cc025002201be09282b91605019e0a28c5c80cb0864008404b869606740258077287e1fac40a87190fca4ca4366859306561abc049935929f60834286852f2a22363c3a64025804a0042028c011004a0144008802900ca062458f815314a6012c57c406580ca00440c480510052033c07882310096017e15c81f280a30b44008c06f0dc201e400894d727ca019458b401180fa00d403c806f000200a403d801100a201945294051833a06949ed8781102a1e0c3bc877f0f9e1dec37086d505be1134bf88c9308f6296c32e895728660adc02883d714ae0f1c1ff837528c62962028c19d00be16fc52b86a907fe1a4452c401180520004037807900fa01ec0ce81a527b600d4370801106961134bf88c9308f6019c02883c707420924ba190a680a3129c3c08815033a233c46580511665019e0ce81a527b61e0c3958066802300a4000806f00f201f403d819d034a4f6c01a807f07ba09147598011163901fe000807f1d660f1c1ba8a3f00ca2c7203fc781102a00040ce8065117222f40288b1880f7298403d8065164501ee0ce81a527b61e0c39586e1089a01ecbf8407d80522cbc0ce8001034a4f6c3bf8721006a01e403e818507ba52e458b8337164e099c99a407d8002069403c80a9118a23040ce93db0f061cac3bf87670daa01f4043931700fe020402c80eb1baa373c9cf812116522bec37582bf1a0a1cd400182292f7a095a043c029279d01f600081a5033a00a49e786a480f7324c23d8109168501e603780792cfe08ca03cc0010052033cb62823080df0004014819d00de01e41ef938b019d01e6037811700522d1c0ce8001034a4f6c3be881d0f061de43bf872100f20c3c0ce8375070e2cfc32e94bf0906117c22c816f28b501be0ce8001034a4f6c3bf87cf00f200a4afd84231aee0194667807b00de023c1908387167a0ca4a358b3e80f7108c0ce800100ca57ec46888d5034a4f6c3c0881500a22cd203cc001005204e45958cd927a100a600d802905a6000416d93d280530b5c16982db0006) (ReplayFast.packedGroup 6 0xdb2005c00b0009004e00490a68017000c1348047040a4a340058011002601c4af487510e26018c042401380124142008c009217d002e7818009800a002400581fb049a0064145400b8016003c26a802f15724bac39a92bd0006011c102801100365092008c00900ce3c9a005c00900c2000a004c00b0c92002400182690016003c002826b00a9002e17c8035040a00240018269251a09ac00282a525d61cd495e802b0016004414c929704d9002e17c8035000a0814004800304d24a3413582a525d61cd495e802b0422083c16a82d700260c4c00580830532005402e93ff040d00561898001089a4ffc039400b8012000c17c8035000a0814134928d04d60a949758735257a00ac0098299252e0dc41f94009849a001400582f9006a002400b80150c7e0a7c3198645004a059402d94d30506008a012cea30011008e102801325c60534230804f263203a4a224015849a002400b82f9006a081400281c90396002c00a8023053e18bc751805b0506482401d4023849a002400b82f90002001414f91171f7a0e9430f84b7203e0bc43c1872b01b60be401a82050026002c024828300b60b7442480a91a0a047c38d8150802b093400482f9006a00fc0374009801218fc0114009800a009400a8145000a00dc17c8641049a0a7c0208035040a004c004820f03ce0a0c099815d02ce48241b980450001005601b8015049a0be4009800b05ba34141ce807503f64672012c005006e0be401a8205049a149414f80150c7618bc01281450012009e29285db195500260e4800b223e24a424b8008804b0be401a800b05ba02ccb59935d0ba9008e17c8035040a009200cc003002e01aa009c043005e0064009834b000a008c12694252792135455c804b25d5008e00c800503f6010c009834b0016000c03580db002e009c026820506e61354294802327360194833840e809b07ec001806b002e08b46da88372805009e2ba8251004d010e00c8013001e0c6400281fb21e2008401a8205041e010c126806b12c603f200cc01903de0814002829900260d2c126942504d601e455c899d0e6a4af400881f50c92013203cc01904d24a3413581ef040a001414c824d0026003c15292eb0e6a4af4015929700f211341b84079802600640f78299000a08140078269251a093413582a525d61cd495e802b252e52e4108820f05aa0a7400082d706965094039c05d01aa0872026d303113643fcaf48f108057436c88f95e912510066001801305f20064102804d0c7e18cc32285670ac20094745802b0b12083c1088cab142a0b3c1bf82dc80573a2c015804d0016004c319864901fe31a414a811510ad0136015800500260134320837280b30be42a482b08077436c01d911f0caa24a2026c00300b200da015c00500260c6418b800f0006072417c8019040a01bc01b80150c76183441e814b21b6447c494804d005501be0058e8b1d46221430f82cd00b5016600b8372809f002c894825122b9009600580251c1a1154100825101d23b7a024d0db223e24a4074801e806f002c0fd8fc6802700dc1268013059600d410280050086003c26a802f15724bac39a873d257a1e3c024801b062900de01b80030026002c027800500b2135429480232736103c3c8871500ca018c78e4065801644fc128912480b307ec0e5802f27924cb40108315006a1e2410292bd00de4792027c0370006004c005800503f601ac00b8dab0bda13542ba9685154e4a5a01bc013000601ec007806b2a5e0192009c013001e18fc324805905f2004c0b686490c7e003c00c800300e6013c00c8013001e18fc3248037000601cc17c800105464fcc3c088150f061ec43bc86d50c66152c005802d85460eb4a5c898102ca03ec046802d0b7d01ce00588ba806f003c31f8649006e01661348058806f05b4324863f001e006417c800b000622ec01b804f809e4d1cb4c403780162a7a009c019040a01fc009824d006e021c1268019040a4dbc663897f05324a5c9a790db000900de00982d7057e09ac16a824d00fe006410282f900360a640028073252e00dc494407386260204a5c84e5060e00140a983e100e6017200dc0690009004e00c807f0026013c03c82f90002022c15193f30efa20743c1877900160eb41d3847b06ea006c0b1816509363a2c03e80d125c1006e00d815305461b5416e8d0505fe505404797c509ca05ec2f681031091023e54b93f7187d022e00c8013009e01fc90480799d164b846b0802900f9006e00a9546802701fc00c82f901164dbc009800105464fcc3c187b10ef2000c00583ad29720014046806d02ca07ec12f40138006006c00a82db0db201e472f9055106e186c00989350009023616e8d0502a60a8c1d394b906ea0bfc77b8a9127ee30ba045c019010201fcbee86e105f2002c4c083e12f8a01f474583a102fa149431780b30985020618994b9000a03ec02e407f80fe0b5416b8080810f5094008800481030be4000800500d2038a03fc0170c8201f6001800b1f8e01ee0fd800480f3002c7324075895e006c254406fabd244ea035c00b04a6135488a4067a25e57a48d740659796002e00585df00ca01ba005c06b00ca000c00582f900ce0b44764406b80ca01ac2ef806f80160054616406b80d60194005800f006a01d414f827d00de00fc06583a5014501be0358065053e))) (q (ReplayFast.packedGroup 5 0x5e12680168073093401c403d849a101a004c009019900ee971801c806f0934745400384d2000a01ac00920d100be0048efa805700248374029801241e2012c009208d008e00481fc803f002412b40198012096a00ac0092121004e004904a8023002484a400b800e002a006c009006a081483c90471df641a4af4874b103d002e004907720f2411c77d876520de143448f400785f2002400989650012001c320800b049a005c009801f00320c4c006844f058a00446c0802f216603fc0364011849a005c41c842f2ce900360048b5d0942020c7c640078026007c00c800b0022002412689fb0112009465982db251a003401580071f0a0cbc014814b2c9e0e841d78015004642740bb90a68057002412689fb0112009445d933101fe00aa012c8852aa2356c01f8d6125b213b411a8346801b002404489fb05b609346698a45004a18ec2929437156a2ff4014800d048e0d1a012c00901120e9445d9331042d008e004903a8027007c00c82db001609340a98013002e19044d8401380320a8c01180110b6a004a00fc00b049a03f400d80090032002c1268bdf1f1e3e440048bdf054616d47c3401985f2002c126801f002e00641a5803706da0094005824d002e052c94b85471332112c320899b0506057429383251a3221da01bc00b049a007c00b801906260d84017803b05b60c64320803d089600dc17380d8807b12845228cd300ae024201dc01f0c82002c126801f06c2005c225844d006e0b9c0a640378012462c20290b2805f00241268017006a1904002803d040a017470684552f3a04d2015c00901b2429a013c00900a6422a00fc01f06e500960778024803f014400c800b049a00d414f82050c3e09f4141805b003e18ec013401985f20062012c009193a3de47c88f8f1db23e040fc87c08033006401a8005040a447c494910f2f3a436a011c00921790066005801900460be4126814b006a0a7c1078285050615e434a86470561008e0058e2905f2052c00c800b049a5604011800706e5008e01a8205003e002a00cc2f90012002c1268023002e00d414f820504fa190400c40238012002c12682f9000224643bf87670566008c06d825704b608a42f68fbd1092537407c40238016093417c82b3006a083c102814b1d1609f430f8283003e18ecbf88058803f002400cc13508aa3834bce918a80170be40058004802b00247838f8f207e418c060909e8017000c16b82d5001601a427481532d8a0002005c00900060b540008269251a002c16b80df04d6097401a82050532005488f892921b6058400f85732bd2173c3a7936b10225b142fe4015806a4a5c1078211002a) (q (ReplayFast.packedGroup 3 0xc14000800f0a9600b406d81a505e21dfc3c187810e921d9c3bc87b1102a008c00f801b07e6075c11482a3007631a436a8d630039000e00384d50c92003c00180088017002c006801101b600e2005c00b00ee0b94009400d8066002e0058011001e0d2c01484d5076e0032009c00b0022003c2a5834b0f2e00a401a802501ca00ba008c2f9005a000c00b800b001e18fc55c80db0a960d2c1828001006200fc0a2815902ca0b140af8037000a536c1398561096e009c17883150efe1e243c687490ece1d043ce8023003207940eb803b007a037400880152b0e004a01fcea3005b002c31f800f00bd0076126802d0039) (ReplayFast.packedGroup 1 0x600040028021001e135455c806900c600bc0128da90069000e1828001005200bc012979d00550006003800b05f2000ca9a80050c66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38409 : (runProg 6 (evenMask 217) (s38409,get4 s38409 0) p38409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h44 h76 h84 h86 h88 h94 h104 h106 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38409 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z7151,(R u1 Z4 1)⟩,⟨(R Z1046 u22 22),Z4845,Z7756,(R Z1046 u22 22)⟩,⟨(R Z2130 u106 106),(R Z5722 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z2995 124),(R (R Z6486 u28 28) u118 118),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z258,(R Z4122 u84 84),(R Z7251 u82 82),Z258⟩,⟨Z1371,Z5138,(R Z7847 u44 44),Z1371⟩,⟨Z2352,Z5856,Z2352,Z2352⟩,⟨Z3194,(R Z6643 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z510 u106 106),(R Z4386 u38 38),Z7361,(R Z510 u106 106)⟩,⟨(R u88 Z1652 88),(R Z5253 u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2536 113),Z6130,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R (R Z6911 u70 70) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z745 79),Z4636,(R Z7592 u44 44),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z5543,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R Z6248 u28 28),Z2764,Z2764⟩,⟨Z3617,(R Z7043 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z7167,(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4867,(R Z7778 u104 104),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R u42 Z2159 42) u44 44),(R Z5753 u38 38),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u127 Z3056 127),(R Z6552 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4176,(R (R Z7270 u82 82) u118 118),(R u79 Z335 79)⟩,⟨Z1447,(R Z5160 u38 38),Z1447,Z1447⟩,⟨Z2389,(R Z6030 u70 70),Z2389,Z2389⟩,⟨(R u63 Z3235 63),(R Z6667 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4432,Z7396,(R u15 Z619 15)⟩,⟨(R Z1760 u106 106),(R Z5274 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2569 113),Z6156,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,(R (R Z6959 u28 28) u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z762 15),Z4728,(R Z7632 u118 118),(R u15 Z762 15)⟩,⟨Z1955,Z5565,Z1955,Z1955⟩,⟨(R u127 Z2846 127),(R Z6288 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7063 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z3923,(R (R Z7186 u82 82) u118 118),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1274,Z4895,(R Z7800 u104 104),Z1274⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,⟨(R u124 Z3113 124),(R Z6583 u44 44),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4217 u38 38) u84 84),(R (R Z7286 u44 44) u82 82),(R u1 Z414 1)⟩,⟨(R u94 Z1532 94),Z5189,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6068 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6691,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4534,(R Z7445 u85 85),(R u79 Z660 79)⟩,⟨Z1812,(R Z5304 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2633 113),(R Z6194 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R (R Z6996 u44 44) u70 70),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4772 u84 84),(R Z7664 u28 28),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2022,(R Z5619 u38 38),Z2022,Z2022⟩,⟨(R Z2885 u24 24),(R Z6347 u85 85),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3697,Z7098,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z4006,(R (R Z7222 u44 44) u82 82),(R u12 (R u4 Z156 4) 12)⟩,⟨Z1318,(R Z5072 u84 84),(R Z7829 u104 104),Z1318⟩,⟨Z2326,(R Z5810 u38 38),Z2326,Z2326⟩,⟨(R u63 Z3136 63),Z6619,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z4251 u84 84),Z7328,(R u42 (R u12 Z463 12) 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5229 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z6889 u28 28) u70 70),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z710,Z4580,(R (R Z7477 u85 85) u118 118),Z710⟩,⟨Z1846,Z5495,Z1846,Z1846⟩,⟨(R u124 Z2681 124),(R (R Z6215 u44 44) u82 82),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3559,(R Z7024 u70 70),Z3559,Z3559⟩⟩,⟨⟨Z940,Z4814,(R (R Z7683 u28 28) u118 118),Z940⟩,⟨(R Z2051 u38 38),(R Z5676 u38 38),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6454 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3749,(R Z7132 u44 44),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R Z7155 u104 104),(R u1 Z12 1)⟩,⟨(R Z1151 u24 24),Z4851,(R Z7760 u44 44),(R Z1151 u24 24)⟩,⟨Z2135,Z5728,Z2135,Z2135⟩,⟨(R u124 Z3006 124),(R Z6491 u28 28),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4134,(R (R Z7255 u82 82) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1382,Z5144,(R Z7852 u118 118),Z1382⟩,⟨(R u42 Z2360 42),Z5863,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3203 u30 30),(R (R Z6647 u104 104) u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4403,(R Z7377 u104 104),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5259 u38 38) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),Z6136,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),Z4678,Z7601,(R u79 Z749 79)⟩,⟨Z1900,Z5548,Z1900,Z1900⟩,⟨(R (R Z2779 u22 22) u38 38),Z6260,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3632,(R Z7047 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7171,Z35⟩,⟨Z1235,(R Z4872 u38 38),(R Z7782 u44 44),Z1235⟩,⟨(R Z2211 u44 44),(R Z5758 u38 38),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3063 127),Z6560,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4194 u84 84),(R (R Z7274 u82 82) u104 104),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),Z5166,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2396 u106 106),(R (R Z6035 u70 70) u82 82),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6674 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4456,(R (R Z7416 u85 85) u104 104),(R u15 Z630 15)⟩,⟨Z1765,(R (R Z5280 u38 38) u84 84),Z1765,Z1765⟩,⟨Z2594,(R Z6163 u118 118),Z2594,Z2594⟩,⟨Z3455,(R (R Z6973 u28 28) u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z766 15),Z4755,(R (R Z7647 u28 28) u44 44),(R u15 Z766 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5577,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R (R Z6304 u28 28) u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3680,Z7067,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3959,(R (R Z7192 u82 82) u85 85),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1286,Z4902,(R Z7815 u118 118),Z1286⟩,⟨(R u124 Z2274 124),Z5787,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3117 124),Z6591,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4230 u84 84),(R (R Z7290 u82 82) u118 118),(R u65 Z437 65)⟩,⟨(R u94 Z1536 94),(R Z5211 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2476 u44 44),(R Z6078 u70 70),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3261 127),Z6699,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z682,(R Z4553 u38 38),(R Z7453 u85 85),Z682⟩,⟨Z1817,(R Z5311 u84 84),Z1817,Z1817⟩,⟨Z2645,(R Z6199 u82 82),Z2645,Z2645⟩,⟨Z3510,(R (R Z7002 u70 70) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z878,(R Z4776 u84 84),(R (R Z7669 u28 28) u104 104),Z878⟩,⟨(R Z2028 u104 104),Z5640,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6411,Z2912,Z2912⟩,⟨Z3710,(R Z7105 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4012,(R (R Z7228 u28 28) u82 82),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u94 Z1326 94),Z5099,(R Z7833 u44 44),(R u94 Z1326 94)⟩,⟨Z2330,Z5823,Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z6624 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u12 Z471 12),Z4322,(R (R Z7336 u28 28) u104 104),(R u12 Z471 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5234 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2520 49),(R Z6100 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3300 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4592 u38 38),(R (R Z7482 u44 44) u85 85),(R u15 Z726 15)⟩,⟨(R Z1865 u104 104),Z5522,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u124 Z2690 124),(R Z6220 u82 82),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3575,(R (R Z7028 u44 44) u70 70),Z3575,Z3575⟩⟩,⟨⟨Z961,Z4818,(R (R Z7687 u28 28) u118 118),Z961⟩,⟨Z2083,Z5698,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6460 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3760,Z7136,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7159,(R u65 Z21 65)⟩,⟨(R u88 Z1162 88),Z4856,Z7765,(R u88 Z1162 88)⟩,⟨(R u42 Z2144 42),Z5739,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3030 63),Z6539,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4146,(R Z7261 u82 82),(R u15 Z305 15)⟩,⟨Z1390,Z5149,Z1390,Z1390⟩,⟨(R Z2372 u38 38),Z5883,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3215,(R Z6652 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),Z4408,(R (R Z7381 u104 104) u118 118),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6143 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R Z6922 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),Z4696,(R (R Z7613 u44 44) u104 104),(R u79 Z753 79)⟩,⟨Z1907,(R Z5554 u38 38),Z1907,Z1907⟩,⟨(R u63 Z2814 63),(R Z6274 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R (R Z7051 u82 82) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R (R Z7176 u28 28) u82 82),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1247,Z4878,(R (R Z7789 u44 44) u118 118),Z1247⟩,⟨Z2218,Z5764,Z2218,Z2218⟩,⟨(R u124 Z3105 124),Z6566,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u4 Z354 4),(R Z4209 u84 84),(R (R Z7278 u44 44) u82 82),(R u4 Z354 4)⟩,⟨(R u94 Z1483 94),Z5171,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2400 u106 106),(R Z6050 u70 70),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3249 127),(R Z6679 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4478 u38 38),(R (R Z7426 u28 28) u85 85),(R u15 Z634 15)⟩,⟨Z1788,(R Z5286 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2608 49),(R Z6170 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R (R Z6978 u28 28) u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),(R Z4759 u38 38),(R Z7651 u28 28),(R u79 Z788 79)⟩,⟨Z1978,Z5583,Z1978,Z1978⟩,⟨Z2862,(R (R Z6322 u85 85) u104 104),Z2862,Z2862⟩,⟨Z3686,(R Z7074 u85 85),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3982 u84 84),(R (R (R Z7197 u44 44) u82 82) u85 85),(R u65 Z128 65)⟩,⟨Z1297,(R Z5062 u84 84),(R (R Z7821 u104 104) u118 118),Z1297⟩,⟨Z2295,(R Z5793 u38 38),Z2295,Z2295⟩,⟨(R u124 Z3121 124),Z6599,(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4237 u84 84),(R (R Z7295 u28 28) u85 85),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5218 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2492,(R (R Z6083 u44 44) u70 70),Z2492,Z2492⟩,⟨(R u63 Z3268 63),Z6707,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4558,(R Z7465 u85 85),(R Z694 u30 30)⟩,⟨(R u4 Z1822 4),Z5460,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,(R (R Z6205 u82 82) u104 104),Z2660,Z2660⟩,⟨Z3524,(R (R Z7016 u70 70) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z887 u22 22),(R Z4783 u84 84),(R (R Z7673 u28 28) u44 44),(R Z887 u22 22)⟩,⟨Z2037,Z5659,Z2037,Z2037⟩,⟨(R u49 Z2926 49),(R Z6431 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3722,(R Z7112 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4028,(R (R Z7232 u28 28) u82 82),(R u1 Z200 1)⟩,⟨(R Z1338 u82 82),Z5107,Z7839,(R Z1338 u82 82)⟩,⟨Z2342,Z5828,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6631 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z476,Z4350,(R Z7340 u28 28),Z476⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5241 u84 84),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2527 113),Z6106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z6898 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),(R Z4606 u38 38),(R Z7569 u28 28),(R u15 Z732 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5533 u38 38),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2706 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,(R Z7033 u70 70),Z3593,Z3593⟩⟩,⟨⟨(R Z967 u84 84),Z4823,Z7740,(R Z967 u84 84)⟩,⟨(R u42 Z2089 42),Z5711,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2972,(R (R Z6468 u28 28) u104 104),Z2972,Z2972⟩,⟨Z3764,Z7141,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R Z7163 u44 44),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4862,(R Z7774 u118 118),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2154 42),Z5746,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6546,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4160,(R (R Z7265 u82 82) u104 104),(R u15 Z320 15)⟩,⟨(R u124 Z1424 124),Z5154,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2382,Z5938,Z2382,Z2382⟩,⟨(R Z3224 u118 118),Z6660,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4412,(R (R Z7390 u44 44) u118 118),(R u79 Z557 79)⟩,⟨Z1751,(R Z5269 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2548 49),(R Z6150 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R Z6931 u70 70),Z3395,Z3395⟩⟩,⟨⟨Z758,Z4712,(R Z7617 u104 104),Z758⟩,⟨Z1919,Z5560,Z1919,Z1919⟩,⟨(R u127 Z2834 127),Z6282,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3649,(R Z7056 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R Z7182 u82 82),(R u1 Z43 1)⟩,⟨Z1264,Z4889,(R Z7794 u118 118),Z1264⟩,⟨Z2230,Z5775,Z2230,Z2230⟩,⟨(R u124 Z3109 124),Z6572,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4213 u84 84),(R Z7282 u82 82),(R Z377 u24 24)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5183,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6062 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4514,(R (R Z7430 u28 28) u85 85),(R u79 Z648 79)⟩,⟨Z1797,(R Z5291 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2622 113),(R Z6182 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z6992 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R Z810 u76 76),Z4764,(R (R Z7658 u28 28) u118 118),(R Z810 u76 76)⟩,⟨Z2002,Z5600,Z2002,Z2002⟩,⟨(R Z2881 u24 24),(R Z6334 u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3691,(R (R Z7080 u85 85) u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z146 4) 12),Z3996,(R Z7217 u82 82),(R u12 (R u4 Z146 4) 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5067 u84 84),(R (R (R Z7825 u44 44) u104 104) u118 118),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,(R Z5804 u38 38),Z2316,Z2316⟩,⟨(R u63 Z3125 63),Z6608,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,(R Z4242 u84 84),(R (R Z7302 u44 44) u85 85),Z455⟩,⟨(R u94 Z1545 94),(R Z5224 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2503,(R Z6088 u70 70),Z2503,Z2503⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z6884 u70 70) u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4572,(R (R Z7471 u85 85) u104 104),(R u94 Z703 94)⟩,⟨Z1830,(R Z5477 u38 38),Z1830,Z1830⟩,⟨Z2670,(R Z6210 u82 82),Z2670,Z2670⟩,⟨Z3540,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z922,Z4803,(R (R Z7679 u28 28) u44 44),Z922⟩,⟨Z2047,Z5668,Z2047,Z2047⟩,⟨(R u113 Z2940 113),Z6440,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3738,(R (R Z7116 u28 28) u118 118),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4036,(R (R (R Z7236 u28 28) u82 82) u118 118),(R u65 Z233 65)⟩,⟨(R Z1364 u28 28),Z5112,(R Z7843 u44 44),(R Z1364 u28 28)⟩,⟨Z2347,Z5834,Z2347,Z2347⟩,⟨Z3177,(R Z6638 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z506 u76 76),Z4370,Z7356,(R Z506 u76 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5248 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2531 113),(R Z6121 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R (R Z6904 u70 70) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4626,(R Z7575 u28 28),(R u15 Z741 15)⟩,⟨Z1886,Z5538,Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R Z6234 u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z7037 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z980 4),Z4838,(R (R Z7752 u104 104) u118 118),(R u4 Z980 4)⟩,⟨Z2109,Z5716,Z2109,Z2109⟩,⟨(R u42 Z2984 42),(R (R Z6476 u28 28) u44 44),(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3774,(R Z7145 u104 104),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R Z7152 u104 104),(R u1 Z5 1)⟩,⟨(R Z1048 u22 22),Z4848,(R Z7757 u118 118),(R Z1048 u22 22)⟩,⟨(R Z2131 u106 106),(R Z5724 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2998,(R (R Z6488 u28 28) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z268 u22 22),(R Z4123 u84 84),(R (R Z7252 u44 44) u82 82),(R Z268 u22 22)⟩,⟨Z1375,(R Z5139 u38 38),(R (R Z7848 u44 44) u118 118),Z1375⟩,⟨(R u42 Z2354 42),Z5857,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3200 u30 30),(R Z6644 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4390,(R Z7363 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6131,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z4638,Z7596,(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z5545,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6254,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3618,(R Z7044 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7168 u118 118),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4868 u38 38),(R Z7779 u104 104),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u42 Z2160 42) u44 44),(R Z5755 u38 38),(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨(R u127 Z3057 127),Z6555,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4178,(R Z7271 u82 82),(R u79 Z340 79)⟩,⟨Z1464,(R Z5161 u38 38),Z1464,Z1464⟩,⟨Z2390,(R Z6031 u70 70),Z2390,Z2390⟩,⟨(R u63 Z3237 63),(R Z6668 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4438,(R Z7397 u118 118),(R u15 Z620 15)⟩,⟨Z1761,(R Z5276 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2570 113),Z6159,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,(R (R Z6964 u70 70) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4751 u84 84),(R Z7643 u28 28),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5572,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6290,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3666,Z7064,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z3931,(R Z7187 u82 82),Z88⟩,⟨Z1282,Z4897,(R (R Z7801 u104 104) u118 118),Z1282⟩,⟨Z2240,Z5782,Z2240,Z2240⟩,⟨(R u124 Z3114 124),(R Z6584 u44 44),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4218 u38 38) u84 84),(R Z7287 u82 82),(R u1 Z415 1)⟩,⟨(R u94 Z1533 94),Z5191,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6070 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6692,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,Z4538,(R (R Z7446 u85 85) u104 104),Z669⟩,⟨Z1813,(R Z5306 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2634 113),(R Z6195 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z6998 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4773 u84 84),(R (R Z7665 u28 28) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2024 u104 104),(R Z5621 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2892 88),(R Z6348 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3701,(R Z7100 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4007,(R Z7224 u82 82),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u94 Z1320 94),Z5088,(R (R Z7830 u104 104) u118 118),(R u94 Z1320 94)⟩,⟨Z2327,(R Z5811 u38 38),Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6620,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z465,Z4314,(R Z7330 u118 118),Z465⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5230 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6891 u70 70),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4586,(R Z7478 u85 85),(R u94 Z713 94)⟩,⟨Z1847,Z5499,Z1847,Z1847⟩,⟨(R u124 Z2684 124),(R (R Z6216 u44 44) u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3560,(R (R Z7025 u70 70) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z941,Z4815,(R Z7684 u28 28),Z941⟩,⟨(R Z2052 u38 38),Z5683,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6455 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,Z7133,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R (R Z7156 u104 104) u118 118),(R u1 Z18 1)⟩,⟨(R Z1153 u24 24),Z4853,(R (R Z7761 u44 44) u118 118),(R Z1153 u24 24)⟩,⟨(R u42 Z2141 42),Z5729,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3009,(R Z6492 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4135,(R Z7256 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1387,Z5145,Z1387,Z1387⟩,⟨(R u42 Z2361 42),Z5865,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3209,(R (R Z6648 u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4405,(R (R Z7378 u44 44) u104 104),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z6139,Z2541,Z2541⟩,⟨Z3359,(R (R Z6916 u70 70) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),Z4680,Z7604,(R u79 Z750 79)⟩,⟨Z1901,Z5550,Z1901,Z1901⟩,⟨Z2806,Z6262,Z2806,Z2806⟩,⟨Z3633,(R (R Z7048 u44 44) u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R Z7172 u118 118),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1236,(R Z4873 u38 38),Z7783,Z1236⟩,⟨(R Z2212 u44 44),(R Z5760 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3099 124),(R Z6562 u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4198 u84 84),(R (R Z7275 u82 82) u104 104),(R u79 Z346 79)⟩,⟨(R Z1471 u30 30),Z5167,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2397 u106 106),(R (R Z6036 u70 70) u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3242 63),(R Z6675 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4458,(R Z7420 u85 85),(R u15 Z631 15)⟩,⟨Z1770,(R (R Z5281 u38 38) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2596 49),(R Z6164 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R (R (R Z6975 u28 28) u70 70) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z767 15),Z4756,(R Z7648 u28 28),(R u15 Z767 15)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5578,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2855,(R Z6310 u85 85),Z2855,Z2855⟩,⟨Z3682,(R Z7069 u85 85),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R (R Z7193 u82 82) u85 85),(R u1 Z104 1)⟩,⟨Z1287,(R Z5058 u84 84),(R (R Z7818 u44 44) u104 104),Z1287⟩,⟨(R u124 Z2276 124),(R Z5790 u38 38),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3118 124),Z6592,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4233 u84 84),(R Z7291 u82 82),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5213 u38 38) u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R Z2477 u44 44),(R Z6079 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z6700,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z689,(R Z4554 u38 38),(R (R Z7454 u85 85) u104 104),Z689⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨Z2647,(R Z6200 u82 82),Z2647,Z2647⟩,⟨Z3517,(R Z7008 u70 70),Z3517,Z3517⟩⟩,⟨⟨Z879,(R Z4778 u84 84),(R (R Z7670 u28 28) u104 104),Z879⟩,⟨Z2029,Z5643,Z2029,Z2029⟩,⟨(R u49 Z2914 49),Z6416,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3716,(R Z7108 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),(R Z4014 u38 38),(R (R Z7229 u28 28) u82 82),(R u4 Z164 4)⟩,⟨(R u94 Z1327 94),Z5104,(R Z7836 u44 44),(R u94 Z1327 94)⟩,⟨Z2338,Z5824,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6627,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4326,(R Z7337 u28 28),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5236 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6102 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z6895 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R Z4598 u38 38),(R Z7483 u85 85),(R u15 Z727 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5528,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2696 u84 84),(R Z6222 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3579,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R Z964 u84 84),Z4820,(R Z7734 u104 104),(R Z964 u84 84)⟩,⟨(R u42 Z2084 42),Z5702,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2961,(R Z6464 u28 28),Z2961,Z2961⟩,⟨Z3761,(R Z7138 u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z7160,(R u65 Z22 65)⟩,⟨(R u88 Z1165 88),Z4858,(R Z7766 u118 118),(R u88 Z1165 88)⟩,⟨(R u42 Z2145 42),Z5740,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3031 63),Z6540,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4152,(R Z7262 u82 82),(R u15 Z308 15)⟩,⟨Z1392,Z5151,Z1392,Z1392⟩,⟨Z2376,(R Z5907 u28 28),Z2376,Z2376⟩,⟨(R u94 Z3216 94),(R Z6655 u44 44),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4409,(R Z7382 u104 104),(R u79 Z551 79)⟩,⟨Z1712,(R Z5265 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R Z6144 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R (R Z6925 u70 70) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4700,(R Z7614 u104 104),(R u79 Z754 79)⟩,⟨Z1911,(R Z5555 u38 38),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z6276 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,(R Z7052 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7178 u82 82),(R u1 Z40 1)⟩,⟨Z1259,Z4879,(R Z7790 u44 44),Z1259⟩,⟨Z2223,Z5765,Z2223,Z2223⟩,⟨(R u124 Z3106 124),Z6567,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z357,(R Z4210 u84 84),(R Z7279 u82 82),Z357⟩,⟨Z1492,Z5178,Z1492,Z1492⟩,⟨Z2401,(R Z6051 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z6680 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4482,(R (R (R Z7427 u28 28) u85 85) u104 104),(R u79 Z645 79)⟩,⟨Z1789,(R Z5287 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2609 49),(R Z6172 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,(R (R Z6979 u28 28) u70 70),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z792 79),Z4760,(R (R Z7653 u28 28) u104 104),(R u79 Z792 79)⟩,⟨Z1981,Z5585,Z1981,Z1981⟩,⟨Z2870,(R (R Z6324 u85 85) u104 104),Z2870,Z2870⟩,⟨Z3688,(R (R Z7075 u85 85) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3984 u84 84),(R (R Z7199 u82 82) u85 85),(R u65 Z129 65)⟩,⟨Z1298,(R Z5063 u84 84),(R Z7822 u104 104),Z1298⟩,⟨Z2300,(R Z5795 u38 38),Z2300,Z2300⟩,⟨(R u124 Z3122 124),Z6600,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4238 u84 84),(R Z7297 u85 85),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5221 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2493,(R (R Z6084 u44 44) u70 70),Z2493,Z2493⟩,⟨(R u63 Z3272 63),Z6708,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4560,(R Z7467 u85 85),(R Z695 u30 30)⟩,⟨Z1824,(R Z5464 u38 38),Z1824,Z1824⟩,⟨Z2666,(R (R Z6206 u82 82) u104 104),Z2666,Z2666⟩,⟨Z3525,(R (R (R Z7017 u44 44) u70 70) u104 104),Z3525,Z3525⟩⟩,⟨⟨Z888,Z4799,(R Z7674 u28 28),Z888⟩,⟨Z2038,Z5660,Z2038,Z2038⟩,⟨(R u49 Z2927 49),(R Z6432 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3733,(R (R Z7113 u28 28) u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4030,(R (R (R Z7233 u28 28) u44 44) u82 82),(R u1 Z201 1)⟩,⟨Z1341,Z5109,(R Z7840 u118 118),Z1341⟩,⟨Z2343,Z5829,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6632 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4354,(R (R Z7341 u28 28) u118 118),(R u42 Z478 42)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5243 u84 84),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2528 113),Z6108,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,(R (R Z6899 u70 70) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),(R Z4610 u38 38),(R (R Z7571 u28 28) u104 104),(R u15 Z734 15)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5534,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2707 49),(R Z6230 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3594,(R (R Z7034 u70 70) u118 118),Z3594,Z3594⟩⟩,⟨⟨Z969,Z4825,(R (R Z7749 u44 44) u104 104),Z969⟩,⟨(R u42 Z2090 42),Z5712,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u42 Z2975 42),(R Z6472 u28 28),(R u42 Z2975 42),(R u42 Z2975 42)⟩,⟨Z3765,Z7142,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R Z7164 u44 44),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4863,Z7775,(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2155 42),Z5747,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6547,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4166,(R Z7266 u82 82),(R u79 Z328 79)⟩,⟨(R u124 Z1427 124),Z5156,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2383,Z5939,Z2383,Z2383⟩,⟨(R u63 Z3232 63),Z6663,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u12 (R u4 Z567 4) 12),Z4418,(R Z7391 u44 44),(R u12 (R u4 Z567 4) 12)⟩,⟨Z1754,(R Z5271 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2549 49),(R Z6151 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z6936 u70 70) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4718,(R Z7626 u44 44),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1920,Z5561,Z1920,Z1920⟩,⟨(R u127 Z2837 127),Z6283,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3651,Z7058,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3895,(R (R Z7183 u44 44) u82 82),(R u1 Z44 1)⟩,⟨Z1265,Z4890,Z7795,Z1265⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨(R u124 Z3110 124),(R Z6575 u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4214 u84 84),(R (R Z7283 u44 44) u82 82),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u94 Z1529 94),Z5184,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6063 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6686 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4518 u38 38),(R (R Z7431 u28 28) u85 85),(R u79 Z656 79)⟩,⟨Z1798,(R Z5298 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2623 113),(R Z6184 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R Z6993 u70 70),Z3493,Z3493⟩⟩,⟨⟨Z811,Z4765,(R Z7659 u28 28),Z811⟩,⟨Z2003,Z5611,Z2003,Z2003⟩,⟨(R Z2882 u24 24),(R Z6336 u85 85),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3692,(R Z7081 u85 85),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3998,(R Z7218 u82 82),(R u4 Z148 4)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5068 u84 84),(R (R Z7826 u44 44) u104 104),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2317,(R Z5806 u38 38),Z2317,Z2317⟩,⟨(R u63 Z3126 63),(R Z6611 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,(R Z4244 u84 84),(R Z7304 u85 85),Z459⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5225 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2504 u104 104),(R Z6090 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),(R Z6885 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,Z4574,(R (R (R Z7472 u85 85) u104 104) u118 118),Z704⟩,⟨(R u4 Z1831 4),(R Z5480 u38 38),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2671 u60 60),(R Z6211 u82 82),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3542,(R (R Z7021 u70 70) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z925,(R Z4804 u38 38),(R (R (R Z7680 u28 28) u44 44) u118 118),Z925⟩,⟨Z2048,Z5669,Z2048,Z2048⟩,⟨(R u113 Z2943 113),(R Z6443 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,(R Z7117 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4038,(R (R Z7237 u28 28) u82 82),(R u65 Z238 65)⟩,⟨(R Z1366 u28 28),Z5114,(R (R Z7844 u44 44) u118 118),(R Z1366 u28 28)⟩,⟨Z2348,Z5836,Z2348,Z2348⟩,⟨Z3182,(R Z6639 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4378,(R Z7357 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5249 u38 38) u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2532 113),(R Z6122 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R (R (R Z6905 u28 28) u70 70) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4628,(R (R Z7576 u28 28) u118 118),(R u79 Z742 79)⟩,⟨Z1887,Z5539,Z1887,Z1887⟩,⟨(R u113 Z2743 113),Z6242,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R (R Z7038 u82 82) u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u4 Z986 4),Z4839,(R Z7753 u104 104),(R u4 Z986 4)⟩,⟨Z2121,(R Z5717 u38 38),Z2121,Z2121⟩,⟨(R u42 Z2985 42),(R Z6480 u28 28),(R u42 Z2985 42),(R u42 Z2985 42)⟩,⟨Z3793,(R Z7147 u44 44),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R (R Z7153 u44 44) u104 104),(R u1 Z8 1)⟩,⟨Z1129,Z4849,Z7758,Z1129⟩,⟨(R Z2133 u106 106),Z5726,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3002 124),(R Z6489 u28 28),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4130,(R Z7253 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1376,Z5140,(R Z7849 u118 118),Z1376⟩,⟨(R u42 Z2355 42),Z5859,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3201 u30 30),(R (R Z6645 u104 104) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z512,Z4400,Z7374,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6132,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R (R Z6913 u70 70) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),Z4646,(R Z7598 u104 104),(R u79 Z747 79)⟩,⟨Z1897,Z5546,Z1897,Z1897⟩,⟨(R (R Z2777 u22 22) u38 38),Z6255,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3619,(R Z7045 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7169,(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4870 u38 38),(R (R Z7780 u104 104) u118 118),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2189,(R Z5756 u38 38),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6556,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4180,(R (R Z7272 u82 82) u104 104),(R u79 Z341 79)⟩,⟨(R Z1468 u30 30),(R Z5162 u38 38),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2394,(R Z6032 u70 70),Z2394,Z2394⟩,⟨(R u63 Z3238 63),Z6671,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4446,(R (R Z7411 u28 28) u85 85),(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),(R (R Z5277 u38 38) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2575 113),Z6160,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R Z6970 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4753,(R (R Z7645 u28 28) u104 104),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5573,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2849 127),Z6292,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3668,Z7065,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3939 u38 38),(R (R Z7189 u82 82) u85 85),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1283,Z4898,(R Z7802 u104 104),Z1283⟩,⟨Z2241,Z5783,Z2241,Z2241⟩,⟨(R u124 Z3115 124),Z6587,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4219 u38 38) u84 84),(R (R Z7288 u82 82) u118 118),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5208 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2454,(R (R Z6074 u70 70) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z6695 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4542,(R Z7450 u85 85),Z671⟩,⟨Z1814,(R Z5307 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2635 113),(R Z6196 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R (R Z6999 u70 70) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4774 u84 84),(R (R Z7667 u28 28) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),Z5628,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2903 88),(R Z6404 u28 28),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3703,(R Z7102 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4008,(R (R Z7225 u82 82) u118 118),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u94 Z1321 94),Z5092,(R Z7831 u104 104),(R u94 Z1321 94)⟩,⟨Z2328,(R Z5813 u38 38),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z6622 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u42 Z466 42),Z4316,Z7331,(R u42 Z466 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5231 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6098 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R Z6892 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4588,(R (R Z7479 u44 44) u85 85),(R u94 Z716 94)⟩,⟨Z1852,Z5517,Z1852,Z1852⟩,⟨Z2685,(R Z6218 u82 82),Z2685,Z2685⟩,⟨Z3561,(R Z7026 u70 70),Z3561,Z3561⟩⟩,⟨⟨Z943,Z4816,(R (R Z7685 u28 28) u118 118),Z943⟩,⟨(R Z2053 u38 38),Z5684,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6456 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3758,Z7134,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z7157 u104 104),(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),Z4854,(R Z7762 u44 44),(R Z1154 u24 24)⟩,⟨(R u42 Z2142 42),Z5731,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3016 u106 106),Z6535,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z300,Z4136,(R (R Z7258 u82 82) u104 104),Z300⟩,⟨Z1388,Z5147,Z1388,Z1388⟩,⟨Z2364,Z5867,Z2364,Z2364⟩,⟨(R u94 Z3210 94),(R Z6650 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4406,(R Z7379 u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5262 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z6140,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R Z6919 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4684,Z7611,(R u79 Z751 79)⟩,⟨Z1905,(R Z5551 u38 38),Z1905,Z1905⟩,⟨(R u63 Z2808 63),(R Z6266 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3635,(R Z7049 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R (R Z7173 u82 82) u85 85),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1241,(R Z4875 u38 38),Z7784,Z1241⟩,⟨(R Z2214 u44 44),Z5762,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3100 124),(R Z6563 u118 118),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z349,(R Z4202 u84 84),(R (R (R Z7276 u82 82) u104 104) u118 118),Z349⟩,⟨(R u94 Z1479 94),Z5168,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2398,(R Z6038 u70 70),Z2398,Z2398⟩,⟨(R u63 Z3247 63),(R Z6676 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4466,(R Z7422 u85 85),(R u15 Z632 15)⟩,⟨Z1786,(R (R Z5282 u38 38) u84 84),Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6167,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z6976 u28 28) u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z768 15),Z4757,(R Z7649 u28 28),(R u15 Z768 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5580,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2859,(R Z6311 u85 85),Z2859,Z2859⟩,⟨Z3683,(R (R Z7070 u28 28) u85 85),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R (R Z7194 u82 82) u85 85),(R u65 Z126 65)⟩,⟨Z1288,(R Z5059 u84 84),(R Z7819 u104 104),Z1288⟩,⟨(R u124 Z2285 124),(R Z5791 u38 38),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3119 124),(R Z6595 u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4234 u84 84),(R (R Z7292 u82 82) u118 118),(R u65 Z441 65)⟩,⟨(R u94 Z1538 94),(R Z5214 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2478,(R Z6080 u70 70),Z2478,Z2478⟩,⟨(R u63 Z3266 63),(R Z6703 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4555 u38 38),(R (R Z7461 u85 85) u104 104),(R Z692 u30 30)⟩,⟨Z1819,(R Z5445 u38 38),Z1819,Z1819⟩,⟨Z2653,(R Z6203 u82 82),Z2653,Z2653⟩,⟨Z3519,(R (R Z7009 u70 70) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z885 u22 22),(R Z4780 u84 84),(R (R (R Z7671 u28 28) u104 104) u118 118),(R Z885 u22 22)⟩,⟨Z2035,Z5653,Z2035,Z2035⟩,⟨(R u49 Z2920 49),(R Z6423 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3718,(R Z7109 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,Z4018,(R (R Z7230 u28 28) u82 82),Z194⟩,⟨Z1330,Z5105,Z7837,Z1330⟩,⟨Z2339,Z5825,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6628,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z4334 u38 38),(R (R Z7338 u28 28) u44 44),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5237 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6103 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z6896 u44 44) u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R Z4601 u38 38),(R Z7487 u85 85),(R u15 Z730 15)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5529,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2700,(R Z6223 u82 82),Z2700,Z2700⟩,⟨Z3589,(R (R Z7030 u44 44) u70 70),Z3589,Z3589⟩⟩,⟨⟨(R Z965 u84 84),Z4821,(R Z7736 u44 44),(R Z965 u84 84)⟩,⟨(R u42 Z2086 42),(R Z5708 u38 38),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2965,(R (R Z6466 u28 28) u104 104),Z2965,Z2965⟩,⟨Z3762,Z7139,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R Z7161 u118 118),(R u65 Z23 65)⟩,⟨Z1174,(R Z4859 u38 38),Z7767,Z1174⟩,⟨(R u42 Z2146 42),Z5743,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3036 63),(R Z6543 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4154 u38 38),(R (R Z7263 u82 82) u118 118),(R u15 Z309 15)⟩,⟨Z1393,Z5152,Z1393,Z1393⟩,⟨Z2377,Z5915,Z2377,Z2377⟩,⟨(R u94 Z3219 94),(R Z6656 u44 44),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4410,Z7387,(R u79 Z555 79)⟩,⟨(R Z1735 u38 38),(R Z5267 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2546 49),Z6147,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R (R Z6927 u44 44) u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),Z4706,(R Z7615 u104 104),(R u79 Z755 79)⟩,⟨Z1917,(R Z5556 u38 38),Z1917,Z1917⟩,⟨(R u63 Z2824 63),Z6278,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3644,(R Z7053 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R Z7180 u82 82),(R u1 Z41 1)⟩,⟨Z1261,Z4880,(R Z7792 u118 118),Z1261⟩,⟨Z2224,Z5767,Z2224,Z2224⟩,⟨(R u124 Z3107 124),Z6568,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u4 Z364 4),(R Z4211 u84 84),(R Z7280 u82 82),(R u4 Z364 4)⟩,⟨(R Z1499 u85 85),Z5179,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6054 u28 28) u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6682 u44 44) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4498,(R (R Z7428 u28 28) u85 85),(R u79 Z646 79)⟩,⟨Z1791,(R Z5288 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z793 79),Z4762,(R (R Z7655 u28 28) u44 44),(R u79 Z793 79)⟩,⟨Z1998,Z5587,Z1998,Z1998⟩,⟨Z2871,(R (R Z6330 u44 44) u85 85),Z2871,Z2871⟩,⟨Z3689,(R Z7078 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R (R Z7201 u82 82) u85 85),(R u65 Z130 65)⟩,⟨Z1308,(R (R Z5064 u38 38) u84 84),(R (R Z7823 u44 44) u104 104),Z1308⟩,⟨Z2303,(R Z5802 u38 38),Z2303,Z2303⟩,⟨(R u124 Z3123 124),(R Z6602 u104 104),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4239 u84 84),(R Z7299 u85 85),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5222 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R Z2501 u104 104),(R Z6086 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3273 63),(R Z6710 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4568,(R (R (R Z7469 u44 44) u85 85) u104 104),(R Z696 u30 30)⟩,⟨(R u4 Z1825 4),Z5465,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2668 u60 60),(R (R Z6207 u82 82) u104 104),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3536,(R (R Z7018 u70 70) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R Z889 u22 22),Z4801,(R Z7677 u28 28),(R Z889 u22 22)⟩,⟨Z2039,(R Z5663 u38 38),Z2039,Z2039⟩,⟨(R u49 Z2930 49),Z6436,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3735,(R Z7114 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4032,(R (R Z7234 u28 28) u82 82),(R u1 Z211 1)⟩,⟨Z1356,Z5110,Z7841,Z1356⟩,⟨Z2344,Z5831,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z491,Z4358,(R Z7342 u28 28),Z491⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5244 u84 84),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2529 113),(R Z6112 u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,(R Z6900 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z735 15),(R Z4612 u38 38),(R (R Z7573 u28 28) u44 44),(R u15 Z735 15)⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨(R u49 Z2718 49),(R Z6231 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3595,(R Z7035 u70 70),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z973 4),Z4828,(R Z7750 u104 104),(R u4 Z973 4)⟩,⟨Z2099,Z5713,Z2099,Z2099⟩,⟨(R u42 Z2982 42),(R (R Z6474 u28 28) u44 44),(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3767,(R Z7143 u118 118),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R (R Z7165 u44 44) u118 118),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4864,(R Z7776 u104 104),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2156 42),Z5749,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6548,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4170,(R (R Z7267 u44 44) u82 82),(R u79 Z331 79)⟩,⟨(R u124 Z1433 124),(R Z5157 u38 38),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2384,Z5943,Z2384,Z2384⟩,⟨(R u63 Z3233 63),Z6664,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4422,Z7392,(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨Z1757,(R Z5272 u84 84),Z1757,Z1757⟩,⟨(R u49 Z2550 49),(R Z6152 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,(R (R Z6938 u70 70) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),Z4720,Z7627,(R u15 Z760 15)⟩,⟨Z1922,Z5562,Z1922,Z1922⟩,⟨(R u127 Z2840 127),(R Z6286 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R Z7061 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3907 u84 84),(R Z7184 u82 82),(R u1 Z45 1)⟩,⟨Z1268,Z4893,(R Z7797 u104 104),Z1268⟩,⟨Z2236,Z5778,Z2236,Z2236⟩,⟨(R u124 Z3111 124),Z6579,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z406,(R Z4215 u84 84),(R (R Z7284 u44 44) u82 82),Z406⟩,⟨(R u94 Z1530 94),Z5186,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6066 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6687 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4520 u38 38),(R (R (R Z7432 u28 28) u85 85) u118 118),(R u79 Z657 79)⟩,⟨Z1799,(R Z5299 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2624 113),(R (R Z6186 u28 28) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R (R Z6994 u70 70) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4769 u84 84),(R (R Z7660 u28 28) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2015,Z5613,Z2015,Z2015⟩,⟨(R Z2883 u24 24),(R Z6339 u85 85),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3694,(R Z7095 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z149 4) 12),Z4002,(R (R Z7220 u82 82) u104 104),(R u12 (R u4 Z149 4) 12)⟩,⟨(R u94 Z1315 94),(R Z5069 u84 84),(R Z7827 u104 104),(R u94 Z1315 94)⟩,⟨Z2318,(R Z5807 u38 38),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z6612 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4249 u84 84),(R Z7306 u85 85),(R u12 Z460 12)⟩,⟨(R u94 Z1549 94),(R (R Z5226 u38 38) u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2505 u104 104),(R Z6091 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3293 127),(R (R Z6886 u70 70) u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4576,(R (R Z7473 u85 85) u104 104),(R u94 Z707 94)⟩,⟨(R u4 Z1834 4),Z5484,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2673 u60 60),(R Z6212 u82 82),(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3543,(R (R Z7022 u44 44) u70 70),Z3543,Z3543⟩⟩,⟨⟨Z926,Z4809,(R (R Z7681 u28 28) u44 44),Z926⟩,⟨Z2049,Z5671,Z2049,Z2049⟩,⟨(R u113 Z2946 113),(R Z6444 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3741,(R Z7130 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4046,(R Z7248 u82 82),(R (R Z244 u70 70) u85 85)⟩,⟨Z1369,(R Z5118 u38 38),(R Z7845 u44 44),Z1369⟩,⟨(R u42 Z2349 42),Z5853,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3185,(R Z6640 u104 104),Z3185,Z3185⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4382,Z7359,(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5250 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2533 113),(R Z6123 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R (R Z6907 u70 70) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),Z4630,(R Z7577 u28 28),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),Z5541,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6244,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3615,(R Z7040 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z4840 u38 38),(R Z7754 u44 44),(R (R Z992 u24 24) u28 28)⟩,⟨Z2122,(R Z5719 u38 38),Z2122,Z2122⟩,⟨(R Z2987 u60 60),(R Z6483 u28 28),(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z3794,Z7149,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R Z7154 u104 104),(R u1 Z9 1)⟩,⟨Z1142,(R Z4850 u38 38),(R Z7759 u44 44),Z1142⟩,⟨(R Z2134 u106 106),Z5727,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3004 124),(R Z6490 u28 28),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4133,(R Z7254 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1381,Z5143,Z7850,Z1381⟩,⟨Z2358,Z5861,Z2358,Z2358⟩,⟨(R Z3202 u30 30),(R (R Z6646 u104 104) u118 118),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4402,Z7376,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5258 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),Z6135,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3353,(R (R Z6914 u70 70) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),Z4648,(R Z7600 u44 44),(R u79 Z748 79)⟩,⟨Z1899,Z5547,Z1899,Z1899⟩,⟨(R (R Z2778 u22 22) u38 38),Z6256,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3620,(R (R Z7046 u82 82) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R Z7170 u118 118),(R u65 Z34 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4871 u38 38),(R Z7781 u104 104),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2203,(R Z5757 u38 38),Z2203,Z2203⟩,⟨(R u127 Z3062 127),Z6559,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4186,(R (R (R Z7273 u44 44) u82 82) u104 104),(R u79 Z343 79)⟩,⟨(R Z1469 u30 30),(R Z5164 u38 38),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2395 u106 106),(R (R Z6034 u70 70) u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3239 63),Z6672,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4454,(R Z7415 u85 85),(R u15 Z622 15)⟩,⟨(R Z1763 u106 106),(R (R Z5279 u38 38) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6162 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3452,(R (R Z6972 u28 28) u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4754,(R Z7646 u28 28),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5576,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R (R Z6302 u28 28) u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3670,(R Z7066 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3943,(R (R (R Z7190 u28 28) u82 82) u85 85),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1285,Z4900,Z7805,Z1285⟩,⟨Z2273,Z5785,Z2273,Z2273⟩,⟨(R u124 Z3116 124),Z6588,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4222 u84 84),(R Z7289 u82 82),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5210 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2475 u44 44),(R (R Z6075 u70 70) u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3260 127),(R Z6696 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,Z4550,(R (R Z7451 u85 85) u118 118),Z676⟩,⟨Z1815,(R Z5309 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2636 113),(R Z6198 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z7000 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4775 u38 38) u84 84),(R (R (R Z7668 u28 28) u44 44) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),Z5639,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6410,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3708,Z7104,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4010,(R Z7226 u82 82),(R u4 Z160 4)⟩,⟨Z1324,(R Z5093 u38 38),(R (R Z7832 u104 104) u118 118),Z1324⟩,⟨Z2329,(R Z5815 u38 38),Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R Z6623 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u12 Z470 12),Z4318,(R Z7333 u28 28),(R u12 Z470 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5232 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2519 49),(R Z6099 u70 70),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3299 127),(R Z6893 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4590 u38 38),(R (R Z7480 u44 44) u85 85),(R Z719 u70 70)⟩,⟨Z1858,Z5521,Z1858,Z1858⟩,⟨(R u124 Z2687 124),(R Z6219 u82 82),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3566,(R (R Z7027 u44 44) u70 70),Z3566,Z3566⟩⟩,⟨⟨Z960,(R Z4817 u38 38),(R Z7686 u28 28),Z960⟩,⟨(R Z2056 u38 38),Z5694,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6459 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3759,(R Z7135 u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R Z7158 u44 44),(R u65 Z20 65)⟩,⟨(R u88 Z1161 88),Z4855,Z7763,(R u88 Z1161 88)⟩,⟨(R u42 Z2143 42),Z5738,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),Z4138,(R (R Z7260 u44 44) u82 82),(R u15 Z302 15)⟩,⟨Z1389,(R Z5148 u38 38),Z1389,Z1389⟩,⟨(R u42 Z2367 42),Z5870,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u94 Z3213 94),(R Z6651 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4407,(R Z7380 u104 104),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5263 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6142 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3373,(R (R Z6920 u28 28) u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z752 79),Z4694,(R Z7612 u104 104),(R u79 Z752 79)⟩,⟨Z1906,(R Z5553 u38 38),Z1906,Z1906⟩,⟨(R u63 Z2811 63),Z6272,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3639,(R Z7050 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R Z7175 u82 82),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1242,Z4877,(R Z7788 u44 44),Z1242⟩,⟨Z2217,Z5763,Z2217,Z2217⟩,⟨(R u124 Z3101 124),(R Z6564 u118 118),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z353,(R Z4206 u84 84),(R (R Z7277 u82 82) u104 104),Z353⟩,⟨(R u94 Z1480 94),Z5169,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2399 u106 106),(R Z6040 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3248 127),(R Z6678 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4470,(R (R Z7424 u28 28) u85 85),(R u15 Z633 15)⟩,⟨Z1787,(R (R Z5284 u38 38) u84 84),Z1787,Z1787⟩,⟨(R u49 Z2598 49),Z6168,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R (R (R Z6977 u28 28) u44 44) u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),Z4758,(R (R Z7650 u28 28) u118 118),(R u79 Z786 79)⟩,⟨Z1977,Z5581,Z1977,Z1977⟩,⟨Z2860,(R Z6316 u85 85),Z2860,Z2860⟩,⟨Z3684,(R Z7072 u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R (R (R Z7195 u82 82) u85 85) u104 104),(R u65 Z127 65)⟩,⟨Z1296,(R Z5060 u84 84),(R Z7820 u104 104),Z1296⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5792 u38 38),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z3120 124),(R Z6596 u118 118),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4235 u84 84),(R Z7294 u85 85),(R u65 Z446 65)⟩,⟨(R u94 Z1539 94),(R Z5217 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2479 u44 44),(R (R Z6082 u44 44) u70 70),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6704 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,(R Z4556 u38 38),(R (R Z7463 u44 44) u85 85),Z693⟩,⟨Z1821,Z5454,Z1821,Z1821⟩,⟨Z2654,(R Z6204 u82 82),Z2654,Z2654⟩,⟨Z3522,(R Z7015 u70 70),Z3522,Z3522⟩⟩,⟨⟨(R Z886 u22 22),(R Z4781 u84 84),(R (R Z7672 u28 28) u104 104),(R Z886 u22 22)⟩,⟨Z2036,Z5655,Z2036,Z2036⟩,⟨(R u49 Z2921 49),(R Z6430 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,(R (R Z7111 u28 28) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4026,(R (R (R Z7231 u28 28) u82 82) u104 104),(R u1 Z199 1)⟩,⟨(R u94 Z1333 94),(R Z5106 u38 38),(R Z7838 u118 118),(R u94 Z1333 94)⟩,⟨Z2340,Z5827,Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R Z6629 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4346,(R Z7339 u28 28),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1606,(R Z5239 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2526 113),(R Z6104 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R Z6897 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),(R Z4602 u38 38),(R Z7568 u28 28),(R u15 Z731 15)⟩,⟨(R Z1868 u68 68),Z5532,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2705 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3591,(R Z7031 u70 70),Z3591,Z3591⟩⟩,⟨⟨(R Z966 u84 84),Z4822,Z7738,(R Z966 u84 84)⟩,⟨(R u42 Z2087 42),Z5709,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u42 Z2971 42),(R (R Z6467 u28 28) u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3763,(R Z7140 u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7162,(R u65 Z24 65)⟩,⟨(R Z1181 u85 85),Z4860,(R Z7768 u118 118),(R Z1181 u85 85)⟩,⟨(R u42 Z2153 42),Z5744,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3037 63),(R Z6544 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4158,(R Z7264 u82 82),(R u15 Z317 15)⟩,⟨Z1421,Z5153,Z1421,Z1421⟩,⟨Z2378,Z5931,Z2378,Z2378⟩,⟨(R u94 Z3222 94),Z6659,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4411,(R Z7389 u44 44),(R u79 Z556 79)⟩,⟨Z1750,(R (R Z5268 u38 38) u84 84),Z1750,Z1750⟩,⟨(R u49 Z2547 49),Z6148,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z6929 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z4710,(R (R Z7616 u104 104) u118 118),(R u79 Z757 79)⟩,⟨Z1918,(R Z5558 u38 38),Z1918,Z1918⟩,⟨(R u63 Z2826 63),Z6280,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7055,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R (R Z7181 u82 82) u104 104),(R u1 Z42 1)⟩,⟨Z1262,Z4882,Z7793,Z1262⟩,⟨Z2229,Z5774,Z2229,Z2229⟩,⟨(R u124 Z3108 124),Z6570,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u4 Z366 4),(R Z4212 u84 84),(R (R Z7281 u82 82) u118 118),(R u4 Z366 4)⟩,⟨(R u94 Z1527 94),Z5180,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6056 u28 28) u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6683 u44 44) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4502,(R (R (R Z7429 u28 28) u44 44) u85 85),(R u79 Z647 79)⟩,⟨Z1796,(R Z5289 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2621 113),(R (R Z6176 u82 82) u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R (R Z6981 u28 28) u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z794 79),Z4763,(R Z7657 u28 28),(R u79 Z794 79)⟩,⟨Z2001,Z5598,Z2001,Z2001⟩,⟨Z2873,(R (R Z6331 u44 44) u85 85),Z2873,Z2873⟩,⟨Z3690,(R Z7079 u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3994,(R (R Z7215 u28 28) u82 82),(R Z139 u68 68)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5065 u84 84),(R (R Z7824 u44 44) u104 104),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2304,(R Z5803 u38 38),Z2304,Z2304⟩,⟨Z3124,(R Z6603 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4240 u84 84),(R (R Z7300 u85 85) u104 104),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5223 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R Z2502 u104 104),(R Z6087 u70 70),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6711 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4570,(R (R Z7470 u85 85) u104 104),(R Z697 u30 30)⟩,⟨(R u4 Z1828 4),Z5469,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2669 u60 60),(R (R Z6208 u82 82) u104 104),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3539,(R (R Z7019 u70 70) u104 104),Z3539,Z3539⟩⟩,⟨⟨Z917,Z4802,(R (R Z7678 u28 28) u44 44),Z917⟩,⟨Z2040,Z5664,Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z6439,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3737,(R Z7115 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R (R Z7235 u28 28) u82 82),(R u1 Z213 1)⟩,⟨Z1361,Z5111,(R Z7842 u118 118),Z1361⟩,⟨Z2345,Z5832,Z2345,Z2345⟩,⟨Z3175,(R (R Z6636 u44 44) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z502,Z4366,(R Z7355 u104 104),Z502⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5247 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),Z6120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R (R Z6901 u70 70) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),(R Z4618 u38 38),(R Z7574 u28 28),(R u15 Z737 15)⟩,⟨Z1885,Z5537,Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6232 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R (R Z7036 u70 70) u118 118),Z3596,Z3596⟩⟩,⟨⟨Z974,Z4837,(R Z7751 u104 104),Z974⟩,⟨Z2102,Z5714,Z2102,Z2102⟩,⟨Z2983,(R (R Z6475 u28 28) u44 44),Z2983,Z2983⟩,⟨Z3773,Z7144,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7166 u44 44),(R u65 Z28 65)⟩,⟨(R u88 Z1218 88),Z4865,(R (R Z7777 u44 44) u104 104),(R u88 Z1218 88)⟩,⟨(R (R u42 Z2158 42) u44 44),Z5751,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6551 u44 44),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4174,(R Z7269 u82 82),(R u79 Z334 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5159 u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2388,Z5951,Z2388,Z2388⟩,⟨(R u63 Z3234 63),(R Z6666 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,Z4426,(R Z7395 u118 118),Z618⟩,⟨(R Z1759 u106 106),(R Z5273 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2551 49),Z6155,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),Z4726,Z7631,(R u15 Z761 15)⟩,⟨Z1923,Z5563,Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z6287 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3663,Z7062,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3919,(R Z7185 u82 82),(R u65 Z70 65)⟩,⟨Z1273,Z4894,(R Z7799 u104 104),Z1273⟩,⟨Z2237,Z5779,Z2237,Z2237⟩,⟨(R u124 Z3112 124),Z6580,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4216 u84 84),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u1 Z408 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5187,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6067 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6688 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4522,(R (R Z7433 u28 28) u85 85),(R u79 Z659 79)⟩,⟨Z1808,(R Z5303 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R (R Z6188 u28 28) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z6995 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4770 u84 84),(R (R Z7662 u28 28) u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,Z5614,Z2016,Z2016⟩,⟨(R Z2884 u24 24),(R (R Z6344 u85 85) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3696,Z7097,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),Z4005,(R Z7221 u82 82),(R u12 (R u4 Z152 4) 12)⟩,⟨Z1317,(R Z5070 u84 84),(R (R Z7828 u104 104) u118 118),Z1317⟩,⟨Z2319,(R Z5808 u38 38),Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6616,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4250 u84 84),(R Z7320 u28 28),(R u12 Z462 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5227 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6092 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6888 u70 70),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4578,(R Z7476 u85 85),(R u94 Z709 94)⟩,⟨(R u4 Z1837 4),Z5487,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2678 124),(R (R Z6214 u44 44) u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3553,(R Z7023 u70 70),Z3553,Z3553⟩⟩,⟨⟨Z934,Z4812,(R Z7682 u28 28),Z934⟩,⟨Z2050,(R Z5674 u38 38),Z2050,Z2050⟩,⟨(R u113 Z2947 113),Z6448,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3746,Z7131,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z249,(R Z4121 u84 84),(R (R Z7250 u82 82) u104 104),Z249⟩,⟨Z1370,Z5128,(R (R Z7846 u44 44) u118 118),Z1370⟩,⟨Z2351,Z5854,Z2351,Z2351⟩,⟨Z3188,(R Z6642 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4384,(R Z7360 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨(R u88 Z1649 88),(R Z5252 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2534 113),(R Z6124 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),Z4634,(R Z7590 u104 104),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),(R Z5542 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,(R Z6246 u28 28),Z2755,Z2755⟩,⟨Z3616,(R (R Z7041 u28 28) u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1038,Z4843,Z7755,Z1038⟩,⟨Z2128,(R Z5721 u38 38),Z2128,Z2128⟩,⟨(R u124 Z2992 124),(R Z6484 u28 28),(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z3795,(R Z7150 u118 118),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38409 ok38409)
