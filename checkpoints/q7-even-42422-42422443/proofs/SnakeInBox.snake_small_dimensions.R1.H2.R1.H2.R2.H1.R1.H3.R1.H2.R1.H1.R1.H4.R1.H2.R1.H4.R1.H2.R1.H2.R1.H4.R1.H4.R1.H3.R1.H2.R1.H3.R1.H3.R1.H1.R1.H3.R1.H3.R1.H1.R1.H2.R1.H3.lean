import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119857706909740) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 105558753935404) (lf 12282290311) (lf 12282290311)) (node (lf 22549217296) (lf 945857083193573432) (lf 22549217296) (lf 22549217296)) (node (lf 2056315) (lf 8117450199120411656248) (lf 2056315) (lf 2056315))) (node (node (lf 900799099506311300) (lf 113260637093966) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 499769) (lf 864793388674187322) (lf 499769) (lf 499769)) (node (lf 16711885015) (lf 6936723444023752441864) (lf 16711885015) (lf 16711885015)) (lf 3326217)) (node (node (lf 10134659219) (lf 1117004867438575632) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 13691224148) (lf 4094124077) (lf 4094124077)) (node (lf 1925283) (lf 8117414146134136815628) (lf 1925283) (lf 1925283)) (lf 3342663)) (node (node (lf 103914386186381) (lf 136347764326424) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 945832893937762316) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 8117540251321749930004) (lf 16040714415) (lf 16040714415)) (lf 3359103))) (node (node (node (lf 1597579) (lf 109964250497078) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 119860458373164) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 891820484734795844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227422780) (lf 7969903270327254335548) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1155085) (lf 117660831416406) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 963882483328925760) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 7748479262460251439112) (lf 138003407855819) (lf 138003407855819)) (lf 3473695)) (node (node (lf 85771907383428) (lf 95660598984728) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557187741) (lf 981902372551442516) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986815079) (lf 7748380189865518874644) (lf 7986815079) (lf 7986815079)) (lf 3375445)) (node (node (lf 8117414155484147122316) (lf 918834390011133980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119310502125765) (lf 909832138022010900) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846315699) (lf 9002956955159259398182) (lf 16846315699) (lf 16846315699)) (lf 107212852920344))) (node (node (node (lf 13221568645) (lf 107214866972730) (lf 13221568645) (lf 13221568645)) (node (lf 11745419407) (lf 131949717749804) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610133) (lf 1098987173548294214) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105535) (lf 9002956971651933814852) (lf 2105535) (lf 2105535))) (node (node (lf 918813498284261508) (lf 900805697044971536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279136281) (lf 119860459274330) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853197) (lf 6936642381429482881036) (lf 14832853197) (lf 14832853197)) (lf 3408175)) (node (node (lf 48929945329673) (lf 100061195714584) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806208975238779568160) (lf 860268901815189512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 7305739396888977145876) (lf 1925227) (lf 1925227)) (lf 3473755)) (node (node (lf 1564827) (lf 1080973872201596956) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 945847187588923430) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 909820590197129258) (lf 8121147447) (lf 8121147447)) (lf 85766403620892))) (node (node (node (lf 11208417415) (lf 113263121031246) (lf 11208417415) (lf 11208417415)) (node (lf 3959873587) (lf 1116988373421981742) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1098997064119607384) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105593) (lf 9003002018643323879512) (lf 2105593) (lf 2105593))) (node (node (lf 13892968591) (lf 900822189719633936) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393267) (lf 1080981571735781462) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 9002776796880513089548) (lf 876645) (lf 876645)) (lf 3408193)) (node (node (lf 14698111123) (lf 13422788632) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 105012488110088) (lf 1614019) (lf 1614019)) (node (lf 16107995340) (lf 7453367392674450538516) (lf 16107995340) (lf 16107995340)) (lf 3539313)) (node (node (lf 1319057) (lf 95663149137964) (lf 1319057) (lf 1319057)) (node (lf 13758931085) (lf 1098971775352168490) (lf 13758931085) (lf 13758931085)) (node (lf 66527500640313) (lf 9002893911361545863218) (lf 66527500640313) (lf 66527500640313)) (lf 1116999920441557020)))) (node (node (node (node (lf 9518817189505810874372) (lf 864786796906020910) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1368201) (lf 1116998268757737516) (lf 1368201) (lf 1368201)) (node (lf 1728595) (lf 1098983324787834936) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 7969939296925250109496) (lf 8389615675) (lf 8389615675))) (node (node (lf 2885902347) (lf 1117005970372755534) (lf 2885902347) (lf 2885902347)) (node (lf 958525) (lf 963882482926272570) (lf 958525) (lf 958525)) (node (lf 1794139) (lf 7453250292487068925960) (lf 1794139) (lf 1794139)) (lf 3490065)) (node (node (lf 12013723795) (lf 1080943082922999824) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 1117012568046501978) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 7969876222341210996748) (lf 1876069) (lf 1876069)) (lf 3260747)) (node (node (lf 121506840682645) (lf 109961632120860) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 76972794044428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657395039200723048) (lf 1098959680724336660) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539327))) (node (node (node (lf 1089541) (lf 100066497888310) (lf 1089541) (lf 1089541)) (node (lf 1053944578863022218) (lf 113255335444524) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972369429) (lf 972885278027612228) (lf 48933972369429) (lf 48933972369429)) (node (lf 1056887) (lf 990895279094595644) (lf 1056887) (lf 1056887))) (node (node (lf 9887652997286160605194) (lf 119859854671962) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135801968320663) (lf 7896134310629814681664) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241050) (lf 7748515291257270468616) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3195173)) (node (node (lf 10470203524) (lf 13690568728) (lf 10470203524) (lf 10470203524)) (node (lf 105565801365660) (lf 1080983764853276756) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911047) (lf 6936741465019331723284) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 778273) (lf 918836589034422300) (lf 778273) (lf 778273)) (node (lf 118760746303684) (lf 972882532805312532) (lf 118760746303684) (lf 118760746303684)) (node (lf 68727597867123) (lf 6936804527508742930474) (lf 68727597867123) (lf 68727597867123)) (lf 107215269134360))) (node (node (node (lf 882786900221427845) (lf 927848738507571264) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8781505959233624260750) (lf 900825490267832366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 990902975072010314) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023663) (lf 9003002007648207601732) (lf 2023663) (lf 2023663))) (node (node (lf 1171471) (lf 702640715028725776) (lf 1171471) (lf 1171471)) (node (lf 66524816023577) (lf 113263120121934) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510666272924) (lf 9002677717688710758412) (lf 121510666272924) (lf 121510666272924)) (lf 3391797)) (node (node (lf 84628054252200188107210772) (lf 109964048203800) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705568800) (lf 860288693024784392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925323) (lf 8117396136133673811988) (lf 1925323) (lf 1925323)) (lf 3277149)) (node (node (lf 855771900466610318) (lf 112160655704092) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 120410282221707) (lf 860285396771553322) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712130791) (lf 7231952437086679138354) (lf 16712130791) (lf 16712130791)) (lf 878304192388087836))) (node (node (node (lf 1122313) (lf 119860190797914) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 9150449851752004452406) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108004270019068054) (lf 134148204068959) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2105537)) (node (node (lf 1140957193) (lf 9150449830861283524624) (lf 1140957193) (lf 1140957193)) (node (lf 138001260109995) (lf 1117012567778066522) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976194) (lf 6936804511016068513804) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 119860458373144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 860268902083624972) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 882786897804951572) (lf 7584211023) (lf 7584211023)) (lf 3424633)) (node (node (lf 1466531) (lf 109963377033260) (lf 1466531) (lf 1466531)) (node (lf 5302214727) (lf 882803389875388466) (lf 5302214727) (lf 5302214727)) (node (lf 136905775554745) (lf 9002956961756329164850) (lf 136905775554745) (lf 136905775554745)) (lf 100066497314860)))) (node (node (node (node (lf 1335429) (lf 95668451049518) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 13422460972) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 891817742196850748) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846250203) (lf 972878681561825336) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476770955) (lf 119859854393428) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 927851487286640704) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 9002812823478508863496) (lf 50033349713947) (lf 50033349713947)) (lf 3522841)) (node (node (lf 14161436819) (lf 85764859985944) (lf 14161436819) (lf 14161436819)) (node (lf 8389140541) (lf 981897974504915022) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 8117513225325939146764) (lf 7852564549) (lf 7852564549)) (lf 3244369)) (node (node (lf 103914386137229) (lf 963856087935975452) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 765693306889125908) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679251) (lf 9002812839971183280166) (lf 7852679251) (lf 7852679251)) (lf 783715955024183312))) (node (node (node (lf 4630585349) (lf 109964250529850) (lf 4630585349) (lf 4630585349)) (node (lf 4094009357) (lf 117653516222508) (lf 4094009357) (lf 4094009357)) (node (lf 64327135158341) (lf 1098986074036666436) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007711) (lf 8117459212916736180292) (lf 1007711) (lf 1007711))) (node (node (lf 112709673787531) (lf 819734300642705424) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651826838) (lf 1080969471202066496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 7969885227341442498568) (lf 68725718605909) (lf 68725718605909)) (lf 3162407)) (node (node (lf 5838921751) (lf 119852807585816) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 136347764326484) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 6936777493816350752788) (lf 15503777959) (lf 15503777959)) (lf 3539287)) (node (node (lf 778263) (lf 864776895999770652) (lf 778263) (lf 778263)) (node (lf 118760746287240) (lf 105013293416468) (lf 118760746287240) (lf 118760746287240)) (node (lf 8389566549) (lf 828755796904312874) (lf 8389566549) (lf 8389566549)) (lf 113262784528408))) (node (node (node (lf 2617319431) (lf 981891934036115520) (lf 2617319431) (lf 2617319431)) (node (lf 16174817455) (lf 109962840735790) (lf 16174817455) (lf 16174817455)) (node (lf 48934106587207) (lf 972892974609006674) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105473) (lf 8117513259410799607882) (lf 2105473) (lf 2105473))) (node (node (lf 5301985295) (lf 79170474704912) (lf 5301985295) (lf 5301985295)) (node (lf 136352328261814) (lf 1117005970708299854) (lf 136352328261814) (lf 136352328261814)) (node (lf 17248788697) (lf 9002758782482003574796) (lf 17248788697) (lf 17248788697)) (lf 3522871)) (node (node (lf 6107144219) (lf 981890277923356696) (lf 6107144219) (lf 6107144219)) (node (lf 12953526433) (lf 891817738707189768) (lf 12953526433) (lf 12953526433)) (node (lf 15772246187) (lf 7305757411287486660628) (lf 15772246187) (lf 15772246187)) (lf 3195235)) (node (node (lf 4362346525) (lf 112160656031772) (lf 4362346525) (lf 4362346525)) (node (lf 8634004080183119200394) (lf 882798991828877354) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880247) (lf 9002839868166017318962) (lf 16577880247) (lf 16577880247)) (lf 112163273539612))) (node (node (node (lf 1188963496369373188) (lf 113263389466702) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1089971177395601554) (lf 1117002670965456950) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882133) (lf 7231754255613330292744) (lf 66526426882133) (lf 66526426882133)) (lf 3219847)) (node (node (lf 9731956873) (lf 981894679593959440) (lf 9731956873) (lf 9731956873)) (node (lf 9224227824150620029082) (lf 136352864632952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 7969822179145682452492) (lf 1876163) (lf 1876163)) (lf 3260741)) (node (node (lf 85835946946058649289785356) (lf 113255335444504) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 765688908842614796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 9002902902068126203924) (lf 16175194347) (lf 16175194347)) (lf 3187075)) (node (node (lf 1368103) (lf 864793387331960876) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 105015306682418) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641107641) (lf 7305757431078695960632) (lf 136905641107641) (lf 136905641107641)) (lf 105564055535660)))) (node (node (node (node (lf 1335431) (lf 95668451377198) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 13422788652) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 972882535489667132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329235005) (lf 8117450201319434911804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11476885643) (lf 13087244372) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 1117002671636545600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 7748461248061741924360) (lf 121510733439179) (lf 121510733439179)) (lf 3522845)) (node (node (lf 46731190542357) (lf 112160655245336) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9150548944137946316878) (lf 4094009373) (lf 4094009373)) (node (lf 1876165) (lf 1098955282677825548) (lf 1876165) (lf 1876165)) (lf 3195219)) (node (node (lf 6936696433977169445004) (lf 85770228826140) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7896134315035445444742) (lf 860290892853379092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443662515) (lf 9002857875967457067046) (lf 16443662515) (lf 16443662515)) (lf 109964250185744))) (node (node (node (lf 4630683653) (lf 107214866645050) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 8322187308) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672078421) (lf 972886377539240006) (lf 64327672078421) (lf 64327672078421)) (node (lf 115457138689183988937637950) (lf 9002920942854914785348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 112710479126669) (lf 79170474541072) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 1116998269026631744) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846287716436) (lf 9002956938666584981512) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3162411)) (node (node (lf 14429642887) (lf 95663149137944) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 107764958093380) (lf 1564859) (lf 1564859)) (node (lf 1621357445551800420) (lf 801722104512135188) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3277145)) (node (node (lf 1319055) (lf 112163609083932) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 860285396503117862) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355885498596) (lf 8117414162626811232298) (lf 136355885498596) (lf 136355885498596)) (lf 119859854393368))) (node (node (node (lf 10134560903) (lf 105564056027200) (lf 10134560903) (lf 10134560903)) (node (lf 1974417) (lf 981880382318870574) (lf 1974417) (lf 1974417)) (node (lf 119311441748167) (lf 1098993770618060882) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658034801) (lf 8117540285406610391122) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222795) (lf 783705505637187600) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 131954818023508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752254075040) (lf 7453250294686092181516) (lf 140752254075040) (lf 140752254075040)) (lf 3506491)) (node (node (lf 10537361547) (lf 13422460952) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 945830694914506760) (lf 565315) (lf 565315)) (node (lf 16108044516) (lf 8117414150532183326740) (lf 16108044516) (lf 16108044516)) (lf 3342697)) (node (node (lf 10805813393) (lf 1116978477548601372) (lf 10805813393) (lf 10805813393)) (node (lf 14832738507) (lf 972870984376451114) (lf 14832738507) (lf 14832738507)) (node (lf 9150697582724241866934) (lf 846774593460338738) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963877533110681628))) (node (node (node (lf 13490004103) (lf 119860459233370) (lf 13490004103) (lf 13490004103)) (node (lf 3825623061) (lf 1116992771199762486) (lf 3825623061) (lf 3825623061)) (node (lf 1549304248486510676) (lf 7231790284410349322248) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3350935)) (node (node (lf 10805715081) (lf 927853683088670736) (lf 10805715081) (lf 10805715081)) (node (lf 4362575931) (lf 113263388885070) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 7305757406889440149516) (lf 1892547) (lf 1892547)) (lf 3211591)) (node (node (lf 85837127663781805736230924) (lf 131948912214040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026932878649893058) (lf 882810539720867852) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040943823) (lf 7969939277134040809492) (lf 16040943823) (lf 16040943823)) (lf 3416479)) (node (node (lf 1324114368627269638) (lf 102262903357484) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 130855776862350) (lf 882810542673657912) (lf 130855776862350) (lf 130855776862350)) (node (lf 9445854497302812229816) (lf 846777891995222072) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 13691805740))))) (node (node (node (node (node (lf 90117) (lf 136350381572140) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 963875879145439276) (lf 15503646887) (lf 15503646887)) (node (lf 184725470298128) (lf 972882535221231672) (lf 184725470298128) (lf 184725470298128)) (node (lf 8389615731) (lf 9002893914660080746552) (lf 8389615731) (lf 8389615731))) (node (node (lf 1138699) (lf 113262784577614) (lf 1138699) (lf 1138699)) (node (lf 466965) (lf 864793391358541882) (lf 466965) (lf 466965)) (node (lf 136903762043081) (lf 7969741112153366380552) (lf 136903762043081) (lf 136903762043081)) (lf 3244301)) (node (node (lf 10403094675) (lf 112159850725392) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 981902380201885782) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 846753702739410956) (lf 1990851) (lf 1990851)) (lf 3162443)) (node (node (lf 121506572230797) (lf 783712100156801052) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 972854491702034444) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8855513644349823500462) (lf 972858890352525332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3383707))) (node (node (node (lf 1335443) (lf 112163273752630) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 131955086458924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133264076883) (lf 909834889686761540) (lf 51133264076883) (lf 51133264076883)) (node (lf 14020088513050675216444) (lf 9002920938456868274236) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 24740957921293) (lf 1080983770423492698) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669463) (lf 1117004870659801152) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 8117414143935113560072) (lf 120410684874907) (lf 120410684874907)) (lf 3490079)) (node (node (lf 10470203538) (lf 100059182366744) (lf 10470203538) (lf 10470203538)) (node (lf 105565801365660) (lf 1080981565829988436) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047274567) (lf 9002758786880050085908) (lf 7047274567) (lf 7047274567)) (lf 3391829)) (node (node (lf 8117414157133615890572) (lf 9150404801462079504412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 110514274869385) (lf 909808494965243924) (lf 110514274869385) (lf 110514274869385)) (node (lf 16309182643) (lf 6936777505910978658346) (lf 16309182643) (lf 16309182643)) (lf 10939105304))) (node (node (node (lf 10000375941) (lf 109964250579008) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 136347764326444) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045637) (lf 1098987168514957382) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056439) (lf 8117540277710028996676) (lf 2056439) (lf 2056439))) (node (node (lf 918820095555379338) (lf 918820095554453520) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4362543129) (lf 131955087179888) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 7231790286609372577804) (lf 14832853149) (lf 14832853149)) (lf 3440943)) (node (node (lf 48932092846101) (lf 1116992771199516696) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705601592) (lf 666607518017028104) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 7453313349478921994260) (lf 7181262891) (lf 7181262891)) (lf 3490139)) (node (node (lf 1237135) (lf 1117002669220626460) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 972868785353195558) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986798679) (lf 9002920928561263624234) (lf 7986798679) (lf 7986798679)) (lf 783715955829489692))) (node (node (node (lf 13355901063) (lf 13423370324) (lf 13355901063) (lf 13355901063)) (node (lf 3691405331) (lf 900825490804703286) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164807) (lf 120953259155548) (lf 135804116164807) (lf 135804116164807)) (lf 17249018049)) (node (node (lf 7600842263877932630150) (lf 900825488254566416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399583387) (lf 1117010368754810966) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 6789203536828359393292) (lf 876647) (lf 876647)) (lf 3440961)) (node (node (lf 12550627467) (lf 113263388508184) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 74773770788872) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 7748515297854340235284) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 1581217) (lf 1080959575597105196) (lf 1581217) (lf 1581217)) (node (lf 14832738445) (lf 860288695843356722) (lf 14832738445) (lf 14832738445)) (node (lf 113643749955258445950812216) (lf 9002902918560800620594) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 89620667662364)))) (node (node (node (node (lf 1106053) (lf 878307492130979886) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 105561438289964) (lf 12416508041) (lf 12416508041)) (node (lf 50033618231379) (lf 1098979471933562936) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255135803) (lf 8117513249515194957880) (lf 8255135803) (lf 8255135803))) (node (node (lf 5033517067) (lf 113262784905294) (lf 5033517067) (lf 5033517067)) (node (lf 958485) (lf 112162669297722) (lf 958485) (lf 958485)) (node (lf 51133398278219) (lf 6789203534629336137736) (lf 51133398278219) (lf 51133398278219)) (lf 3375385)) (node (node (lf 14161207443) (lf 1116971880478834704) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 119860458651738) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 8117450174931155845132) (lf 7852597349) (lf 7852597349)) (lf 3293515)) (node (node (lf 103914654638221) (lf 112160655376412) (lf 103914654638221) (lf 103914654638221)) (node (lf 118211393167559) (lf 1098983321835044876) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974511) (lf 6936741474914936373286) (lf 1974511) (lf 1974511)) (lf 10939293740))) (node (node (node (lf 872488965) (lf 107214598537270) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 963883575726948396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 990899676537126980) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056863) (lf 9003002003250161090620) (lf 1056863) (lf 1056863))) (node (node (lf 9887652997285959254020) (lf 131954482577520) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7010591510958326464662) (lf 8043708263219759530048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820175514) (lf 7969876220142187741192) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227941)) (node (node (lf 1237015) (lf 113254932512792) (lf 1237015) (lf 1237015)) (node (lf 12685099164) (lf 1117012562409111636) (lf 12685099164) (lf 12685099164)) (node (lf 16040911015) (lf 7453250299084138692628) (lf 16040911015) (lf 16040911015)) (lf 3408215)) (node (node (lf 221207) (lf 837755300919853084) (lf 221207) (lf 221207)) (node (lf 972888033719779464) (lf 972858889748545556) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727597867093) (lf 7231952432688632627242) (lf 68727597867093) (lf 68727597867093)) (lf 13423370264))) (node (node (node (lf 1105927) (lf 107215269298240) (lf 1105927) (lf 1105927)) (node (lf 1581231) (lf 864786791604420654) (lf 1581231) (lf 1581231)) (node (lf 102762974726248130400632852) (lf 111063493050442) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023615) (lf 1098986069003403332) (lf 2023615) (lf 2023615))) (node (node (lf 1140973575) (lf 819734300642869264) (lf 1140973575) (lf 1140973575)) (node (lf 12953526455) (lf 963883583377424462) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 6272640659568023879692) (lf 778331) (lf 778331)) (lf 3424565)) (node (node (lf 84628054252200188107210760) (lf 112163071459352) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559225) (lf 860290892048072712) (lf 12953559225) (lf 12953559225)) (node (lf 1925291) (lf 828743702276407316) (lf 1925291) (lf 1925291)) (lf 3318163)) (node (node (lf 1318945) (lf 963882480913006620) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 860288695306485802) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130775) (lf 7305739413381651562546) (lf 16712130775) (lf 16712130775)) (lf 864780749122306076))) (node (node (node (lf 13745036271623) (lf 131954818703472) (lf 13745036271623) (lf 13745036271623)) (node (lf 133603213598867) (lf 864791192335286326) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108004270018969750) (lf 6272523563778688778248) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162371)) (node (node (lf 2214731789) (lf 112163608985616) (lf 2214731789) (lf 2214731789)) (node (lf 138001260109979) (lf 119860190216282) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 7231952416195958210572) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 1286173) (lf 131955086458904) (lf 1286173) (lf 1286173)) (node (lf 1459221260487139394) (lf 666609717040283660) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584210991) (lf 9002893894868871446548) (lf 7584210991) (lf 7584210991)) (lf 3449251)) (node (node (lf 368645) (lf 100061195714604) (lf 368645) (lf 368645)) (node (lf 7449731147) (lf 891817741525762098) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 9002983983354093436978) (lf 136905775325369) (lf 136905775325369)) (lf 100060054863916)))) (node (node (node (node (lf 1597573) (lf 95663149309998) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 119860189937708) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222074355730) (lf 891816086688284732) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250171) (lf 9002983986652628320312) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624254603) (lf 131948912214083) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 109964048367680) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 6936804508817045258248) (lf 67626072694811) (lf 67626072694811)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 819740897712504856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221912093) (lf 1117005965339295822) (lf 35738221912093) (lf 35738221912093)) (node (lf 958565) (lf 9002956940865608237068) (lf 958565) (lf 958565)) (lf 3293521)) (node (node (lf 121506572181645) (lf 981870486713892892) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 860285395295158292) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577896691) (lf 6936804525309719674918) (lf 16577896691) (lf 16577896691)) (lf 837759150552727568))) (node (node (node (lf 106501) (lf 112163273785402) (lf 106501) (lf 106501)) (node (lf 1351112876580225036) (lf 119852807913516) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 46734814781461) (lf 1098986069003329604) (lf 46734814781461) (lf 46734814781461)) (node (lf 974959) (lf 9002902928456405270596) (lf 974959) (lf 974959))) (node (node (lf 112710479093899) (lf 864770297587499024) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 1116998268757901376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 7969903241739952013320) (lf 51133398294557) (lf 51133398294557)) (lf 3211559)) (node (node (lf 12282159251) (lf 131948911886360) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 9150566962934502342742) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 7231925398996240449556) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178841)) (node (node (lf 86441664369572614215221262) (lf 7896071240443822080028) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 81370840555540) (lf 1663051) (lf 1663051)) (node (lf 136355885498596) (lf 9002839863767970807850) (lf 136355885498596) (lf 136355885498596)) (lf 13086916632))) (node (node (node (lf 4764803079) (lf 1080969474624847936) (lf 4764803079) (lf 4764803079)) (node (lf 16174669969) (lf 112161863663662) (lf 16174669969) (lf 16174669969)) (node (lf 65426780905495) (lf 990907373118521426) (lf 65426780905495) (lf 65426780905495)) (node (lf 8658067577) (lf 9002956974950468698186) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956875) (lf 963849490866208784) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 113263120449614) (lf 1531963) (lf 1531963)) (node (lf 14832836769) (lf 6789167508031340363788) (lf 14832836769) (lf 14832836769)) (lf 3359035)) (node (node (lf 3959644179) (lf 1116998268757737496) (lf 3959644179) (lf 3959644179)) (node (lf 17248559289) (lf 891787499385962504) (lf 17248559289) (lf 17248559289)) (node (lf 16175161549) (lf 7453331363877431509012) (lf 16175161549) (lf 16175161549)) (lf 3178857)) (node (node (lf 2214797329) (lf 7896134290838605381660) (lf 2214797329) (lf 2214797329)) (node (lf 8634058123378647646346) (lf 891806191083634730) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781975) (lf 7231970451485188653106) (lf 16577781975) (lf 16577781975)) (lf 927831143905607708))) (node (node (node (lf 1188963496839159814) (lf 13691543636) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1089973376418857106) (lf 963882482657837110) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106603545) (lf 6567707497755597504520) (lf 48934106603545) (lf 48934106603545)) (lf 3252619)) (node (node (lf 88520417976457) (lf 1080973871396290576) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150619963546) (lf 113263388557390) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 828739304229896204) (lf 1876131) (lf 1876131)) (lf 3293509)) (node (node (lf 85837127663781805736280084) (lf 963883575726948376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 860285394758287372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 7748542319452104507412) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 30239724199943) (lf 109963645501484) (lf 30239724199943) (lf 30239724199943)) (node (lf 130855776895174) (lf 1098983324385181746) (lf 130855776895174) (lf 130855776895174)) (node (lf 141303956054201) (lf 7453331383668640809016) (lf 141303956054201) (lf 141303956054201)) (lf 107215269134380)))) (node (node (node (node (lf 1597575) (lf 107214061666350) (lf 1597575) (lf 1597575)) (node (lf 10994736874783114616842) (lf 113263388508204) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 981902380672499858) (lf 972880879981101116) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020102025499227619420) (lf 882808888037507132) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13624369291) (lf 981902379597906006) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 109964048695360) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 7969822176946659196936) (lf 138003542139091) (lf 138003542139091)) (lf 3359007)) (node (node (lf 5704458261) (lf 85767544340504) (lf 5704458261) (lf 5704458261)) (node (lf 8389107757) (lf 963883578277150798) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 6789149498030877360148) (lf 16443547845) (lf 16443547845)) (lf 3227987)) (node (node (lf 8117288054694580748428) (lf 918829991964557340) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 882810540257738772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577880275) (lf 7748515307749944885286) (lf 16577880275) (lf 16577880275)) (lf 107212048072720))) (node (node (node (lf 565253) (lf 981886984287633466) (lf 565253) (lf 565253)) (node (lf 11745452199) (lf 1080981565829988396) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076821) (lf 990900776048754758) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105595) (lf 7969939303522319876164) (lf 2105595) (lf 2105595))) (node (node (lf 112710479093893) (lf 1116971880478343184) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639543) (lf 113263389507662) (lf 8120639543) (lf 8120639543)) (node (lf 1567303803656110108) (lf 9002983960264349253640) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3309867)) (node (node (lf 14429905047) (lf 864791188308672536) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 134153237332063) (lf 1564855) (lf 1564855)) (node (lf 1621361843598311524) (lf 9002812830075578630164) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3293529)) (node (node (lf 1564833) (lf 927851484870721564) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 860290894061338662) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443654372) (lf 846770195413827626) (lf 16443654372) (lf 16443654372)) (lf 136352529055768))) (node (node (node (lf 13355786375) (lf 107215269625920) (lf 13355786375) (lf 13355786375)) (node (lf 16174817425) (lf 1080959575597416494) (lf 16174817425) (lf 16174817425)) (node (lf 135804250415315) (lf 1098993765584724050) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658034753) (lf 9002984000946279481426) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892706443) (lf 7084369458605781860368) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550600218) (lf 136352864600148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17181671584) (lf 7748398199865981878284) (lf 17181671584) (lf 17181671584)) (lf 3522875)) (node (node (lf 12550643867) (lf 117661166649368) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 972882532000006152) (lf 581699) (lf 581699)) (node (lf 131957100675276) (lf 846758100785922068) (lf 131957100675276) (lf 131957100675276)) (lf 3285391)) (node (node (lf 12953329821) (lf 85770229153820) (lf 12953329821) (lf 12953329821)) (node (lf 13758980237) (lf 990885382885965866) (lf 13758980237) (lf 13758980237)) (node (lf 2039929) (lf 9002857882564526833714) (lf 2039929) (lf 2039929)) (lf 981874339434151964))) (node (node (node (lf 9731907717) (lf 131955087138928) (lf 9731907717) (lf 9731907717)) (node (lf 499763) (lf 1116992771468492854) (lf 499763) (lf 499763)) (node (lf 1549287205854937112) (lf 7748299118475156291592) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3178761)) (node (node (lf 720655664502898824) (lf 112159850397712) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738222026797) (lf 117661435084884) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 7453331359479384997900) (lf 1892515) (lf 1892515)) (lf 3227975)) (node (node (lf 86322065875085) (lf 136347495596056) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 882782499154460684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040943791) (lf 8117513229723985657876) (lf 16040943791) (lf 16040943791)) (lf 3441021)) (node (node (lf 1324114369164140550) (lf 109964048203820) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1071970524325265550) (lf 882806688410271800) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1121531563521802424) (lf 9002857885863061717048) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 10939433004))))) (node (node (node (node (node (lf 90119) (lf 10939760684) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 981890277923356716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 184725470298128) (lf 972878680957845560) (lf 184725470298128) (lf 184725470298128)) (node (lf 8389615723) (lf 7969885253729721565240) (lf 8389615723) (lf 8389615723))) (node (node (lf 2885787659) (lf 963883583041880142) (lf 2885787659) (lf 2885787659)) (node (lf 958521) (lf 1080973874214862906) (lf 958521) (lf 958521)) (node (lf 16711885001) (lf 6789167505832317108232) (lf 16711885001) (lf 16711885001)) (lf 3293453)) (node (node (lf 12013707411) (lf 7896134284241535614992) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 1117010369023246422) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 9002857861673805905932) (lf 1990819) (lf 1990819)) (lf 3195211)) (node (node (lf 88521223348365) (lf 819740897712635932) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 990868890211549196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 9002983966861419020308) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 1597587) (lf 927848737836482614) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422562) (lf 136353133035564) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972369477) (lf 909834883244310596) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020102025498824769596) (lf 9002956967253887303740) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 9887580933094851559428) (lf 1117012567442522202) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 112163071950912) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820241098) (lf 846751503716155400) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522847)) (node (node (lf 10000416900) (lf 105557411594264) (lf 10000416900) (lf 10000416900)) (node (lf 12886450362) (lf 1117010363385823316) (lf 12886450362) (lf 12886450362)) (node (lf 7047274535) (lf 6567806583544469602324) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 270363) (lf 7084387479601361141788) (lf 270363) (lf 270363)) (node (lf 119310502125705) (lf 945860935041040404) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224480056519836713138) (lf 7453286339975785627690) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 95668450738200))) (node (node (node (lf 13221601413) (lf 112163273834560) (lf 13221601413) (lf 13221601413)) (node (lf 16040452239) (lf 819750795330633774) (lf 16040452239) (lf 16040452239)) (node (lf 51132995510293) (lf 945866978798223434) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056431) (lf 972885278631592004) (lf 2056431) (lf 2056431))) (node (node (lf 918820095354028164) (lf 702640712344371216) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8120705081) (lf 136353133691000) (lf 8120705081) (lf 8120705081)) (node (lf 121510733389981) (lf 7748299120674179547148) (lf 121510733389981) (lf 121510733389981)) (lf 3457327)) (node (node (lf 31338296188937) (lf 100063880069144) (lf 31338296188937) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 860280996443275272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958123) (lf 7748461254658811691028) (lf 1958123) (lf 1958123)) (lf 3539291)) (node (node (lf 1564823) (lf 109961632776220) (lf 1564823) (lf 1564823)) (node (lf 113813212455051) (lf 1098983323579875366) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986667575) (lf 1098971775352242218) (lf 7986667575) (lf 7986667575)) (lf 878301993364799516))) (node (node (node (lf 13356032135) (lf 117661167542358) (lf 13356032135) (lf 13356032135)) (node (lf 3959840787) (lf 918839889314185270) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068102) (lf 1098999263142862940) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2105585)) (node (node (lf 1187857) (lf 918839886764048400) (lf 1187857) (lf 1187857)) (node (lf 138001394393259) (lf 117661166960726) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 6936777489418304241676) (lf 942187) (lf 942187)) (lf 3506497)) (node (node (lf 14698111115) (lf 13690896408) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 1098983321566609416) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 7969876226739257507860) (lf 7584211051) (lf 7584211051)) (lf 3375481)) (node (node (lf 1368227) (lf 837769590141796396) (lf 1368227) (lf 1368227)) (node (lf 990904631520952460) (lf 860290894866645042) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 113643749955258445145505848) (lf 9002920932959310135346) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107212853706780)))) (node (node (node (node (lf 1138821) (lf 109964250431534) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 13691846700) (lf 1515657) (lf 1515657)) (node (lf 50033618214931) (lf 882810542942093372) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315739) (lf 9002956965054864048184) (lf 16846315739) (lf 16846315739))) (node (node (lf 9597722763) (lf 117660831105108) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950966112276) (lf 1080966172667183162) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626206978123) (lf 6936777487219280986120) (lf 67626206978123) (lf 67626206978123)) (lf 3424537)) (node (node (lf 12013756563) (lf 79173159387152) (lf 12013756563) (lf 12013756563)) (node (lf 4362575917) (lf 136353133068408) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 9002893890470824935436) (lf 7047258181) (lf 7047258181)) (lf 3178833)) (node (node (lf 121506840682637) (lf 927827290380140572) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486189767) (lf 1098955282677751820) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105585) (lf 7453250308979743342630) (lf 2105585) (lf 2105585)) (lf 734172510832263184))) (node (node (node (lf 1409359877) (lf 864793393975787578) (lf 1409359877) (lf 1409359877)) (node (lf 4094009387) (lf 1117005965339246636) (lf 4094009387) (lf 4094009387)) (node (lf 64327672045651) (lf 107764958167108) (lf 64327672045651) (lf 64327672045651)) (node (lf 1007735) (lf 1098981670956892220) (lf 1007735) (lf 1007735))) (node (node (lf 9887652997286160605188) (lf 702640708586242064) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9076653869361651925158) (lf 963875879145603136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 8117450172732132589576) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309861)) (node (node (lf 3691192343) (lf 5637505048) (lf 3691192343) (lf 3691192343)) (node (lf 12886450332) (lf 1117024657037197396) (lf 12886450332) (lf 12886450332)) (node (lf 16577781959) (lf 9002776801278559600660) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 221199) (lf 900825489059872796) (lf 221199) (lf 221199)) (node (lf 110514207752328) (lf 990896931314827284) (lf 110514207752328) (lf 110514207752328)) (node (lf 8389599349) (lf 7453313361573549899818) (lf 8389599349) (lf 8389599349)) (lf 13691543576))) (node (node (node (lf 1006706695) (lf 963877535526600768) (lf 1006706695) (lf 1006706695)) (node (lf 1433745) (lf 109962840408110) (lf 1433745) (lf 1433745)) (node (lf 102762974708232082422267924) (lf 111057654505546) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1958079) (lf 7748542346939895201862) (lf 1958079) (lf 1958079))) (node (node (lf 3154255887) (lf 864770297587662864) (lf 3154255887) (lf 3154255887)) (node (lf 16711622839) (lf 981897981886939214) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 6936723446222775697420) (lf 778327) (lf 778327)) (lf 3506485)) (node (node (lf 1269787) (lf 105558753935384) (lf 1269787) (lf 1269787)) (node (lf 12953559201) (lf 882810539452432392) (lf 12953559201) (lf 12953559201)) (node (lf 16040943787) (lf 9002839851673342902292) (lf 16040943787) (lf 16040943787)) (lf 3514795)) (node (node (lf 2214830105) (lf 1080976071224852508) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 860290894329774122) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712130743) (lf 7969822200036403380274) (lf 16712130743) (lf 16712130743)) (lf 878307490923020316))) (node (node (node (lf 13745036271621) (lf 136352865214584) (lf 13745036271621) (lf 13745036271621)) (node (lf 837769598262853778) (lf 963880283634581558) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108003719927611542) (lf 6789032397843495747592) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3187075)) (node (node (lf 10035172900632860393480) (lf 927851484065415184) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010609527555859234970) (lf 1117024662405972080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 7305739392490930634764) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 51129237020685) (lf 136353133035544) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459212463387459588) (lf 747674510333100044) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960527) (lf 7748524305053594992660) (lf 7449960527) (lf 7449960527)) (lf 3506553)) (node (node (lf 827437) (lf 1080963973643681836) (lf 827437) (lf 827437)) (node (lf 131405532717255) (lf 909832140035276850) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303956283609) (lf 1098976173398753330) (lf 141303956283609) (lf 141303956283609)) (lf 102265520603180)))) (node (node (node (node (lf 1138823) (lf 107214061338670) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 131954818023468) (lf 58827026571307) (lf 58827026571307)) (node (lf 133605361377491) (lf 945860937725395004) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 9003002001051137835064) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476787339) (lf 131954482479188) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 981894682815184960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 7231952413996934955016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773)) (node (node (lf 1220629) (lf 864776894657298456) (lf 1220629) (lf 1220629)) (node (lf 68723839311917) (lf 113258019848270) (lf 68723839311917) (lf 68723839311917)) (node (lf 827461) (lf 9002983962463372509196) (lf 827461) (lf 827461)) (lf 3342673)) (node (node (lf 121508719730837) (lf 1080949679992438812) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 860288693830090772) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846332147) (lf 7969822193439333613606) (lf 16846332147) (lf 16846332147)) (lf 864780748316999696))) (node (node (node (lf 4630618117) (lf 927848738104918074) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 131948912214060) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 909835982755938374) (lf 64327135158293) (lf 64327135158293)) (node (lf 974943) (lf 7748542345840383574084) (lf 974943) (lf 974943))) (node (node (lf 86321394720901) (lf 109960826650640) (lf 86321394720901) (lf 86321394720901)) (node (lf 1515577) (lf 105561438453824) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 7969939270536971042824) (lf 68725718605853) (lf 68725718605853)) (lf 3309863)) (node (node (lf 14429642899) (lf 136347495268376) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 981902374833176662) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 7305712375291212873748) (lf 66528037642343) (lf 66528037642343)) (lf 3211609)) (node (node (lf 1319067) (lf 9150449837458353291292) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 1098983322371915796) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355885498596) (lf 7453331375972059414570) (lf 136355885498596) (lf 136355885498596)) (lf 117658683621400))) (node (node (node (lf 4765048839) (lf 1080971125838446656) (lf 4765048839) (lf 4765048839)) (node (lf 1581201) (lf 927837186387722286) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215151126) (lf 115455701016658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658067569) (lf 9002983996548232970314) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745239183) (lf 1116971880478507024) (lf 11745239183) (lf 11745239183)) (node (lf 33539064487979) (lf 117661166649428) (lf 33539064487979) (lf 33539064487979)) (node (lf 17181671640) (lf 6936741460621285212172) (lf 17181671640) (lf 17181671640)) (lf 3391803)) (node (node (lf 6107389979) (lf 105561438289944) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 909801897895477256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175112397) (lf 7748479269057321205780) (lf 16175112397) (lf 16175112397)) (lf 3211625)) (node (node (lf 4362346521) (lf 8043708243428550230044) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 909832139498405930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 7453331380370105925682) (lf 16577781943) (lf 16577781943)) (lf 927848736091652124))) (node (node (node (lf 1188963496839159812) (lf 13691805780) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 8929061901273685835922) (lf 1117004869988712502) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882073) (lf 6789068426640514777096) (lf 66526426882073) (lf 66526426882073)) (lf 3285391)) (node (node (lf 9731940489) (lf 1117002668415320080) (lf 9731940489) (lf 9731940489)) (node (lf 9224227823600260169882) (lf 981897982155374670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 9002839847275296391180) (lf 1925351) (lf 1925351)) (lf 3342661)) (node (node (lf 85837127663781805736280076) (lf 981897974504865816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 860288693293219852) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175194319) (lf 7969903248337021779988) (lf 16175194319) (lf 16175194319)) (lf 3375485)) (node (node (lf 1324087980348203014) (lf 112162668757036) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 113813011087502) (lf 1098976173398679602) (lf 113813011087502) (lf 113813011087502)) (node (lf 1153058410315284696) (lf 7748479288848530505784) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 13423108140)))) (node (node (node (node (lf 1204363) (lf 864791194952532022) (lf 1204363) (lf 1204363)) (node (lf 10994736881380184383498) (lf 13690896428) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089988771729391762) (lf 105015977771068) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020102025499227619388) (lf 9002893916859104002108) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13624500363) (lf 1080981571400237142) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 927853686309896256) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 9002839845076273135624) (lf 138003542139083) (lf 138003542139083)) (lf 3408159)) (node (node (lf 5704491029) (lf 1080949679992307736) (lf 5704491029) (lf 5704491029)) (node (lf 8389107741) (lf 9150566958536455831630) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 6936723450620822208532) (lf 1892455) (lf 1892455)) (lf 3277139)) (node (node (lf 8117414157133615939732) (lf 783712102706954268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466154191170060422) (lf 882786897200971796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577880243) (lf 9002893904764476096550) (lf 16577880243) (lf 16577880243)) (lf 89619862355984))) (node (node (node (lf 9463472261) (lf 981891933633462330) (lf 9463472261) (lf 9463472261)) (node (lf 11745452175) (lf 1080983764853276716) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610181) (lf 108864469794886) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105591) (lf 8117513256112264724548) (lf 2105591) (lf 2105591))) (node (node (lf 702640716170477700) (lf 702640709660016656) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953558553) (lf 13691846740) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567320846287716380) (lf 9003001974662858768392) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3391789)) (node (node (lf 963870385950048390) (lf 109963377033240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 860264503768612872) (lf 1564847) (lf 1564847)) (node (lf 1621361844068098150) (lf 6936804515414115024916) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3359067)) (node (node (lf 1269911) (lf 109961632448540) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 882796792805621798) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16645005540) (lf 9002857878166480322602) (lf 16645005540) (lf 16645005540)) (lf 13087244312))) (node (node (node (lf 11208351879) (lf 13691846819) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660560) (lf 1116988373153251374) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748119) (lf 990910671653404760) (lf 119311441748119) (lf 119311441748119)) (node (lf 8657969217) (lf 9003002015344788996178) (lf 8657969217) (lf 8657969217))) (node (node (lf 11745222791) (lf 900819990696345616) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648939) (lf 13422788692) (lf 103916399648939) (lf 103916399648939)) (node (lf 17181638816) (lf 7969759128750899150860) (lf 17181638816) (lf 17181638816)) (lf 3350935)) (node (node (lf 14698127515) (lf 131954818023448) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 972852292678778888) (lf 614467) (lf 614467)) (node (lf 16108044492) (lf 9002857866071852417044) (lf 16108044492) (lf 16108044492)) (lf 3482023)) (node (node (lf 1319069) (lf 8043744272225569259548) (lf 1319069) (lf 1319069)) (node (lf 14832738501) (lf 105014769811498) (lf 14832738501) (lf 14832738501)) (node (lf 70926621122665) (lf 7969876243231931924530) (lf 70926621122665) (lf 70926621122665)) (lf 981891931620196380))) (node (node (node (lf 13490004101) (lf 136353133650040) (lf 13490004101) (lf 13490004101)) (node (lf 417813) (lf 900825491073138746) (lf 417813) (lf 417813)) (node (lf 1549304248486510616) (lf 8117233999950018412552) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3211529)) (node (node (lf 1812111379) (lf 963882480107700240) (lf 1812111379) (lf 1812111379)) (node (lf 35738222026781) (lf 131955086458964) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 7748479264659274694668) (lf 1990891) (lf 1990891)) (lf 3260743)) (node (node (lf 103914386186389) (lf 8322187288) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 891789698409218060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911055) (lf 945837292588253204) (lf 16040911055) (lf 16040911055)) (lf 3506557)) (node (node (lf 12282355879) (lf 112163071459372) (lf 12282355879) (lf 12282355879)) (node (lf 7583948817) (lf 891817741928415288) (lf 7583948817) (lf 7583948817)) (node (lf 1153058410315055288) (lf 7748515317645549535288) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 13086916652))))) (node (node (node (node (node (lf 155655) (lf 13087244332) (lf 155655) (lf 155655)) (node (lf 1515687) (lf 1080969471201902636) (lf 1515687) (lf 1515687)) (node (lf 22549495824) (lf 105015709335608) (lf 22549495824) (lf 22549495824)) (node (lf 8389615707) (lf 7969903268128231079992) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033271307) (lf 981897981551394894) (lf 5033271307) (lf 5033271307)) (node (lf 499733) (lf 112162668970042) (lf 499733) (lf 499733)) (node (lf 136354006221000) (lf 6936741458422261956616) (lf 136354006221000) (lf 136354006221000)) (lf 3326221)) (node (node (lf 14161191059) (lf 981863889644453904) (lf 14161191059) (lf 14161191059)) (node (lf 33539064438813) (lf 117661435396182) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 7748515293456293724172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363)) (node (node (lf 103914654638229) (lf 864776894657429532) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736546106338197510) (lf 105012756545548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8657969257) (lf 9003001981259928535060) (lf 8657969257) (lf 8657969257)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 107214598209590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 13691224108) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610195) (lf 945863680263340100) (lf 64327403610195) (lf 64327403610195)) (node (lf 1056891) (lf 9002983988851651575868) (lf 1056891) (lf 1056891))) (node (node (lf 9887652990688889487364) (lf 119857707188314) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135801968418983) (lf 927847081992372288) (lf 135801968418983) (lf 135801968418983)) (node (lf 990912328639266970) (lf 9002857859474782650376) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178789)) (node (node (lf 85771907383428) (lf 13422133272) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565801365660) (lf 117656066375764) (lf 105565801365660) (lf 105565801365660)) (node (lf 6912794663) (lf 6789167512429386874900) (lf 6912794663) (lf 6912794663)) (lf 3490133)) (node (node (lf 270351) (lf 900822190524940316) (lf 270351) (lf 270351)) (node (lf 119310502109321) (lf 945837291984273428) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007157) (lf 9002812842170206535722) (lf 2007157) (lf 2007157)) (lf 107214866432024))) (node (node (node (lf 13221666949) (lf 927847087293972544) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 837765193840148526) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 972888576562495562) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056383) (lf 9002983993249698086980) (lf 2056383) (lf 2056383))) (node (node (lf 918820095555379332) (lf 8043483056850111528976) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639513) (lf 13691846780) (lf 8120639513) (lf 8120639513)) (node (lf 14832738461) (lf 8117234002149041668108) (lf 14832738461) (lf 14832738461)) (lf 3522863)) (node (node (lf 48932092846089) (lf 102260219002904) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705601568) (lf 860285394489851912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2056427) (lf 7969822183543728963604) (lf 2056427) (lf 2056427)) (lf 3244381)) (node (node (lf 1564815) (lf 927853683893977116) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 1098969576328912934) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130803) (lf 6936804531906789441586) (lf 16712130803) (lf 16712130803)) (lf 837759151358033948))) (node (node (node (lf 7305658333200028598407) (lf 119860190535770) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619585683) (lf 864791189650931766) (lf 102816619585683) (lf 102816619585683)) (node (lf 972895731106496662) (lf 134153237332072) (lf 972895731106496662) (lf 972895731106496662)) (lf 17248952513)) (node (node (lf 1140973581) (lf 864770298930003984) (lf 1140973581) (lf 1140973581)) (node (lf 102816351084699) (lf 1080983770759037018) (lf 102816351084699) (lf 102816351084699)) (node (lf 942147) (lf 9002812825677532119052) (lf 942147) (lf 942147)) (lf 3522881)) (node (node (lf 14698373275) (lf 117661435084824) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 1098953083654496264) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 8117450179329202356244) (lf 7584211047) (lf 7584211047)) (lf 3408249)) (node (node (lf 1400995) (lf 864791188308672556) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 882810542271004722) (lf 1695823) (lf 1695823)) (node (lf 136905775554777) (lf 7969939293626715226162) (lf 136905775554777) (lf 136905775554777)) (lf 95668450738220)))) (node (node (node (node (lf 1204357) (lf 112163273687086) (lf 1204357) (lf 1204357)) (node (lf 12349390984) (lf 113263120072748) (lf 12349390984) (lf 12349390984)) (node (lf 102158438020456222141603906) (lf 882808887433527356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315707) (lf 8117540271112959230008) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403029131) (lf 119857706909780) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 112163609378880) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 7969795155348894924808) (lf 51133398212635) (lf 51133398212635)) (lf 3490073)) (node (node (lf 14161240211) (lf 981863891926204432) (lf 14161240211) (lf 14161240211)) (node (lf 4362575901) (lf 963883575726997582) (lf 4362575901) (lf 4362575901)) (node (lf 860261) (lf 7969939272735994298380) (lf 860261) (lf 860261)) (lf 3211601)) (node (node (lf 121508719763613) (lf 85767544471580) (lf 121508719763613) (lf 121508719763613)) (node (lf 113812943986823) (lf 860278798225293332) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990771) (lf 6936777503711955402790) (lf 1990771) (lf 1990771)) (lf 878287698908119056))) (node (node (node (lf 73733) (lf 878307492936286266) (lf 73733) (lf 73733)) (node (lf 3020251149) (lf 113258019799084) (lf 3020251149) (lf 3020251149)) (node (lf 51132995624981) (lf 107759119622212) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007727) (lf 7969885260326791331908) (lf 1007727) (lf 1007727))) (node (node (lf 86321394720907) (lf 79167790186512) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925142) (lf 981890277923520576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 9002893888271801679880) (lf 1810525) (lf 1810525)) (lf 3326245)) (node (node (lf 5838675991) (lf 117653515894808) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 131949717749844) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 6789203541226405904404) (lf 16577781927) (lf 16577781927)) (lf 3490135)) (node (node (lf 778267) (lf 918839887569354780) (lf 778267) (lf 778267)) (node (lf 118760746303624) (lf 990873288258060308) (lf 118760746303624) (lf 118760746303624)) (node (lf 8121131093) (lf 7969822195638356869162) (lf 8121131093) (lf 8121131093)) (lf 13691805720))) (node (node (node (lf 1543577607) (lf 981890282822516800) (lf 1543577607) (lf 1543577607)) (node (lf 1974447) (lf 1080973873409556526) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 1098989367538212938) (lf 1761367) (lf 1761367)) (node (lf 1153058960071049406) (lf 9002956972751445442630) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 5301739535) (lf 109960826814480) (lf 5301739535) (lf 5301739535)) (node (lf 16711688377) (lf 1080977173689270350) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 7748380185467472363532) (lf 778319) (lf 778319)) (lf 3359031)) (node (node (lf 3959660571) (lf 963875879145439256) (lf 3959660571) (lf 3959660571)) (node (lf 17248559293) (lf 882780300131205128) (lf 17248559293) (lf 17248559293)) (node (lf 16846250155) (lf 7231970434992514236436) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 2214830097) (lf 1117004868243882012) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 882810541734133802) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880279) (lf 828760194950823986) (lf 16577880279) (lf 16577880279)) (lf 109964250284060))) (node (node (node (lf 1188959098322862084) (lf 13423370364) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1089973376620322978) (lf 1080973873946427446) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777753) (lf 6936606350433440595976) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 9731956877) (lf 109960827142160) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029098) (lf 131954818121840) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 7453313345080875483148) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 51131384569869) (lf 13691224088) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 860280996711710732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 7969885233938512265236) (lf 7449731119) (lf 7449731119)) (lf 3539321)) (node (node (lf 160535408902148) (lf 1116992771199516716) (lf 160535408902148) (lf 160535408902148)) (node (lf 113813078204559) (lf 990896933328093234) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956283577) (lf 7231970454783723536440) (lf 141303956283577) (lf 141303956283577)) (lf 102259078152236)))) (node (node (node (node (lf 1204359) (lf 981880387217866798) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 136352864600108) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410953375891) (lf 945859282216828988) (lf 120410953375891) (lf 120410953375891)) (node (lf 1130536563082215610) (lf 7969876248729490063420) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 13624270987) (lf 136352529055828) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 1080973874617516096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 7453313342881852227592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490077)) (node (node (lf 1946361877) (lf 109961631989784) (lf 1946361877) (lf 1946361877)) (node (lf 68723839311901) (lf 8043744299713359953998) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 9003001976861882023948) (lf 2007269) (lf 2007269)) (lf 3162451)) (node (node (lf 121508719730829) (lf 1116978477548273692) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489772093634) (lf 846758098034458644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443662547) (lf 7231970444888118886438) (lf 16443662547) (lf 16443662547)) (lf 878307490117713936))) (node (node (node (lf 172037) (lf 102265520816186) (lf 172037) (lf 172037)) (node (lf 11142328850567594852366) (lf 136347495596076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076869) (lf 945864786217418822) (lf 51133264076869) (lf 51133264076869)) (node (lf 909407) (lf 8117477227315245695044) (lf 909407) (lf 909407))) (node (node (lf 112709673787525) (lf 112159849906192) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362543159) (lf 8043744292016778559552) (lf 4362543159) (lf 4362543159)) (node (lf 68725718556701) (lf 8117513223126915891208) (lf 68725718556701) (lf 68725718556701)) (lf 3326247)) (node (node (lf 12282159239) (lf 8321859608) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 1117010363654537302) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 7969795161945964691476) (lf 66528037642341) (lf 66528037642341)) (lf 3227993)) (node (node (lf 1319063) (lf 864776898684125212) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 1098959680724262932) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16645005554) (lf 7969840210036866383914) (lf 16645005554) (lf 16645005554)) (lf 117660831105048))) (node (node (node (lf 9597689991) (lf 1116999922857476160) (lf 9597689991) (lf 9597689991)) (node (lf 1974465) (lf 963865983540953134) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215052822) (lf 1098993765584617535) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067521) (lf 9003002010946742485066) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892722831) (lf 900815592649768976) (lf 13892722831) (lf 13892722831)) (node (lf 94905178124558541550665770) (lf 119860189937748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14765719712) (lf 7231889365801174908940) (lf 14765719712) (lf 14765719712)) (lf 3473723)) (node (node (lf 10537361555) (lf 13691846680) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 945860934235734024) (lf 1597507) (lf 1597507)) (node (lf 131957100675276) (lf 7969840197942238478356) (lf 131957100675276) (lf 131957100675276)) (lf 3309929)) (node (node (lf 4362346513) (lf 1080949679992766492) (lf 4362346513) (lf 4362346513)) (node (lf 13758980293) (lf 945849386612178986) (lf 13758980293) (lf 13758980293)) (node (lf 16577650871) (lf 7969840214434912895026) (lf 16577650871) (lf 16577650871)) (lf 107212853379100))) (node (node (node (lf 9731907719) (lf 117661435977814) (lf 9731907719) (lf 9731907719)) (node (lf 466995) (lf 1080963973643927606) (lf 466995) (lf 466995)) (node (lf 66526426865689) (lf 6936642379230459625480) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 10805715085) (lf 109960827469840) (lf 10805715085) (lf 10805715085)) (node (lf 1548349) (lf 1117005970976735310) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 7231970430594467725324) (lf 1990887) (lf 1990887)) (lf 3162439)) (node (node (lf 85837127663780156267462668) (lf 119852807913496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 860290892316508172) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194287) (lf 9002920916466635718676) (lf 16175194287) (lf 16175194287)) (lf 3391869)) (node (node (lf 1324114369164197927) (lf 102260219002924) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 130855776895118) (lf 860290895269298232) (lf 130855776895118) (lf 130855776895118)) (node (lf 1153058410315284664) (lf 7969840217733447778360) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13423370284)))) (node (node (node (node (lf 1335435) (lf 878307492667850806) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318601226) (lf 117661435084844) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1089990970752647314) (lf 1098981670956818492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658288700) (lf 7969885255928744820796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7453250302387237781643) (lf 1117010368419266646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 112163071623232) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 7231970428395444469768) (lf 121510733373595) (lf 121510733373595)) (lf 3440927)) (node (node (lf 85771907383428) (lf 1116978477548142616) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570745373) (lf 981897976786665550) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449944167) (lf 7231871355800711905300) (lf 7449944167) (lf 7449944167)) (lf 3342675)) (node (node (lf 8117414157133615939724) (lf 7084369465202851627036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 891794096455729172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315731) (lf 9002902911963730853926) (lf 16846315731) (lf 16846315731)) (lf 107212048400400))) (node (node (node (lf 10000343173) (lf 102265521143866) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 1117024657037197356) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 108858631249990) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105583) (lf 945863680867319876) (lf 2105583) (lf 2105583))) (node (node (lf 7526974222789667537028) (lf 7084252365015470014480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 66524816023607) (lf 117661436018774) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788973043740) (lf 6789068428839538032652) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3359023)) (node (node (lf 31337759285257) (lf 112162400288792) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 630578720997998600) (lf 1581121) (lf 1581121)) (node (lf 1621361844068098148) (lf 7231952420594004721684) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3391835)) (node (node (lf 1269903) (lf 981894680399265820) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 891803992060379174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 7453367404769078444074) (lf 8121147479) (lf 8121147479)) (lf 89620667007004))) (node (node (node (lf 13355835527) (lf 13691846851) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 95665833803822) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 118754235899992) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018097) (lf 1098993765584797778) (lf 17249018097) (lf 17249018097))) (node (node (lf 13892706439) (lf 9150404794865009737744) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 981902379933450326) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 8117333081340843999244) (lf 843877) (lf 843877)) (lf 3375425)) (node (node (lf 12550627475) (lf 136352864600088) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 990866691188293640) (lf 680003) (lf 680003)) (node (lf 15705342156) (lf 7305793440084505690132) (lf 15705342156) (lf 15705342156)) (lf 3506545)) (node (node (lf 12953329809) (lf 837765192095219756) (lf 12953329809) (lf 12953329809)) (node (lf 121509793800333) (lf 1098983323848310826) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528306077785) (lf 8117450195821876772914) (lf 66528306077785) (lf 66528306077785)) (lf 1080953531236483100))) (node (node (node (lf 13490069641) (lf 13691805820) (lf 13490069641) (lf 13490069641)) (node (lf 958515) (lf 918839889582620730) (lf 958515) (lf 958515)) (node (lf 14564384969) (lf 9002677715489687502856) (lf 14564384969) (lf 14564384969)) (lf 3293449)) (node (node (lf 5570207763) (lf 981896878617214992) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 136353133035604) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 7969840193544191967244) (lf 1925315) (lf 1925315)) (lf 3293511)) (node (node (lf 121506572230805) (lf 981902372551442456) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026932878448541828) (lf 909804096918732812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911023) (lf 9002956945263654748180) (lf 16040911023) (lf 16040911023)) (lf 3539325)) (node (node (lf 11745419399) (lf 927847081589604396) (lf 11745419399) (lf 11745419399)) (node (lf 22549495886) (lf 891813887665029176) (lf 22549495886) (lf 22549495886)) (node (lf 1153058410180837560) (lf 7969876246530466807864) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 117658683621420))))))
set_option maxRecDepth 524288 in
private def p24583 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8c1cd439786c60e5a1ccc36307310f461b283d087a70d941e9441f86ce107a1aac33706a939ee2ba8e7a9df70d8c77d4ed983ce3b62341c1e90d053ace19d8eb29d0b011c7424f0387ba157a780c19502451a363b5868c8d3b1a740d9472f8e9a1cba6d0c05d039134866908da09dff08f404a82269dfb14bc2fb4e878a323a1a77dc0650a620e7a06cc0dd01b2009a1b8c35906e1366e6cd8427088210f46b14d9b9b3610d42188d649b3735e42248e3a883b0d9c20e4d219df634842248d9a9df710d42188d1e9df310d471e4ef7889210d471f46998dd21a6277ac1550c16102c24a437d80820df22b8c5730ae2141a3b4c76b0ed13bce11d82249de335ac72384291c813bbe6c38e490866397220ec5a308393bb62e9839108d536866918da108663672712cd5d1c4a10cc70e441d82221072775c0431d410bc619c82f09dd3041c20f4ee78a5e14ac3274ee586ce041c20e4ee386ce1072770c52300a614ec0388edf8eae19fe3a5867e9c6738cc1f48e389dbb033411c42f386720bca76dc15b033d3b662a8809d04513b5e32985ad0c3d3b56286853a8aff15fc2bd850686db0d641b64ed38cca1372768c8eb1372028c5064ecf8a1a0dc235dc35d0a861aec045821c8de71d2c3794ecd8a2e16d265ec1dd0c7632de26384da995b32dc65e843119593b2e7658447085e32e2765ccb7086a32f2764c4ed09de185a763c11d02e53b1606b83f69d870cdc33481e306a93afe33484da9d7715ac19a80cd046d3ad632b83449d5f19a47574eb18116086a757c1e309b93aae06b80fa9d4f0444210429786660a5a74bc5ff0dd9384e018836e9c1f0d8c02f80e1073d1afe3c186be8d2b06ec0e380fa818f1de434a40c381860034063470381260f4235bc0e10d6d1bde04983d28c270ce430985710c9d1aae19c86150c9d1a0e2d1811104e1068e2c985070b9216e20d0c1a1036a068a33ec52700aa0e2233bc1ef0ce301bc336c6a90bff1dcc33e44e59c22146428b8e1309e613bc6ff84e505160a2413f8d471bee3734082827305ba36bc7548cf109cf010c0c8811e89cb139464d8dff005e139c703835d0a121ab433b86f306dd17ee2ff863d0bf5139e27383591d75139e75d84e709e213b475a86f30cee1ab433683d30a2e384c27984ef07b60a2c144827f19e2351c6fb8dcd1d52041413982dd1b5d19b675a86ed0ce219f41b4866d0782139464d83db19e20ec4074806f09e213ac02580531d5519b628b8e130cda13941b483b1157919ce072806e8cdb112422184311a8e383c70481071d5d139e2728c9b012633c4015809d1b5e08bc041850903de1aac3398683005603a405344e59d761bdc2728e0701263a5c67844e58dee145c7098eb10b22382427384e50106007428484f109de3a9c375866d0e060ef4244841e9d5f13c427784311d5d3ac628c8dff06b21bdc28b8e130a123a9c375866d0e9e3a5c67880930122381c6d785431d853a5e28485171c261bdc28c8dff1d4e1bcc33b86ad1d7e007427984ef1d2e36bc0f7823104fe37dc7588dcc9d2f1bcc33b86ad0a323aa46ff46f78a2e384c37b8e969d8713a42928ec18412365274bc4f309e20a2c13f8d471b9a00fc0828026980700f407a80c08def1bdc0198cf11d2e300c6fb4ebf8a3200ec6ff4e978a2e0a2470942e385c6072237bc6f70a323a5c6ff4c0380b2015c0058c031d7d03ce0c580f301793afe07a80bd1d7b062c0c081c89d2f016402b80170016145c70984f309de300c145828904fe351c6fb8dcd04e60b7416f8daf03923aa40c38e9719e11bde00b804b00b6381437b8ebb8a3237fa37bc6ad0cee1bcc353866d0dee148c1ad85171c26142427884ef07120dc42278431083a382275cc6f30cee3ade35681ee9d6b14241b74eb38bae04ec1574eb185ba09ca757ce090932107a756c7030ee21baa755c39b1c093aa601a822f0a2a07ba753c35906e6351c00e800d06d60dbc22180351c1e33c40c9812086e7144401c844906e53a962d0861504e53a8e2eb813b08d11db6347874d0ed904a636787830ec9048e094800f02453a8604880bc9d3b0d9474e4e9f9d2a047a74ec551013a0f4274dc61305dd3a66048823b044d3a5e08f801d1d2a03dc05e4e95820604040e44e8b8a761ac674586b08d6f16041fb437b86c20dea33cc6790d6d1bfe3a586fe9d271dc4381437f86c20dfa748c66d0ded3a3e29281f89d1b1bdc745c7710ea53a161b08e848d731dc435c471d8df21c1233ac6750e393a2629183869d0f0f741bf47558ce21d5237cc6710df11c2e1b0837c8d770eec38586ba8d671dcc3594e858a360dfa741c105024d1c2e33b870a9d031dc43584561820e049a09cc1350272009a2aec56109da157273fc1370266009a73ec15d095139ee1e083f694d31b4c3c18774868f0cbc1a34953820a09c24a1c07700f6009a2dec0a301d916de2de84ef0b6d24ee4a18953058e0aec49d4953928629a415c895292870b1415b82c312852a061808a809cf306dc0de819e831305fc0c481c89cef06e40df819e9ceb110c2158e0c9ce70a6c1684e6f83ca13dc13482049cd339ac7378e689ce3339413f8d049cdf0a1413b8dda9cd70a047354e6d8c8218ec0ad82f09cd339a4735c28904f63742734cdc704fe37ea733c05d00c20722732c043024d398e1ac843f06d9) (q (ReplayFast.packedGroup 6 0xef6045854307793fce1f0837e9fe3165c2d94fef86720cec08885a304e93fb62a485569fd70b044aa46c78d8e18e27f0c339067a3f824f7ca09057a27ba7f4c339067a3cca7f3c19106452eee2cc826e977302140554b8f971e2ee413d8fe317753f9619d83370be20b427f1c339066e0c927f0c09104453f7e2ed82d09fbb14641ee83788713148c02983889fb7146c1be4fd98a463b527ebc33d066e09727eac4591dc93f4e08381249fa3146c7e7c3a706f92f16320864b0bed2e3e19c833b04de3e142cc8b8f05162f127dbc4751f6d3f36188874c9f971b3c36f459d8b4216727e4c6090c413f1e3328f0a9f8b06f42564fc3825e115a7e0c0b903b2067a7dfc38107593ef60b38615095117e633085f89f7719847dd4ebf83c63afa7ddc1dd09b13ee60f084dc9e730c7c1098f389f6f04bc2df845485330b0409685c105313ed609d846c9f6716fc2f14fb1821e042c0e44faf9d2a3eb601f81209f570754188865705860d127d4c33902b607227d3c4c309b53d5e06f85751ead3e960ad82f295a323d457683fd15a13d0e7378f429f4707f41244f61844e15e47b04fa18b0203841fc4f1d85f6084c78e4f9f81660f141f24f9d830e3a527cdcf851cd13e6602381249f2f0b6c1a386d50dc13e560488f929ed73dac1b74f938a96089a2dcc5990b713b1e0a884b31d8d3e4601e80bc9f1f01440fd4f8d8c0e18827c5c2731d4a168c2544f898c8617442eb8ee509513e1e01f8080855704cc1554f85820a09b27c1c13b08d53e063ad86c09eff0d9c1b284a69ef70f047bd4f7d8b6204746c34f7b8c7618fc25581bf07ed3de678f81748d371a3434d4f778a1a0dba7bacf1f0c3d3dce02180bc9ee306fc2554f6f814e3db634386f49ed714ec7b4c7550dd93d9e0ee8f349ecb00fc3c480269c2f389c6ab84491c2d3d8e020837a9ec315441fb4f5f807e04927aec15d0986067a7adc4ed09fa16e27acc2590ab93d5e1c783f89eab095c2ae4f538cd2078c7a8c3e309b53d3e0ee84c71e693d361a381751e971a5c3724f299e520dc27a4c06907593cde0a78f369e8f055c0ac80269e6f0c2c79b4f4582ba067a7a1c2a504e13d062e7864e8b3b16743274f3f8ade08da79ec7550d513c5618b8f149e7719141794f39829e3cde30482da9e6b199426d4f338a960892798c6571e5f0d1c3108f2d8eb61b82795c21305b53ca635786f482970d14347814a9e4f39fc1584f258c2a12b2791c119029109ae307815f04d60bd2790c0c70d393c7e34c877e9e3b055430582da9e37099c1554f198a320de2778cef1068d3c5e097814a9e2b195c1a34cb783ba32da789c15d09553c46298839c9e1f06fc07d4f0d82a212d430384969e17078426d4f0982ce18542554f07823205ca77ac64908d53bce32e83469de31a2437247618dce1d82347c68f0dc93b760cb84da9d9f05443038eb588161252758c56f04713a6633a86f09d13181c24a4e63873e0eb2709c095013a0fda3c4c05700b207223c3c4af09b51e160d9874e8f070e2c23547818222168c13947798016005c09347778eb6189233bc02f0ced1dce6cd8ef08b7b073c2de477189963bd23b5c0311d9d1aee04586ba8ec70794779475d866a3b723a6c32f1d691d2e1ac8e128e87150c758435b86b63a22079c03d01e50efe0f38e9886930cbc1a44237866a08da1aec35d077d0e0e1ad838287130d6c1c4429986660a6211cc33504710eee1ae83ba852b0ccc14a42d786620b5a1a2c32f06890d0e197834286830cbc1a0436f86b20dba374c0391cc50dae1ac836a870b0d6c1c2438786b60e1a207c35f081d104e1af841288230d7c20844978996125a34fc6e90d3d1b9e37486e68db71ba436d46d18dd21b42363c6e90d8d1a46374869083671d340d947278e9a1c9a34bc74d0d2d1b763a687428d131d34344468f8e9a1a3a357c6dd0d5d1a1e36e86868d031b74340473b8e961cea389c74b0e251a163a586848d8b1d7436247258ed61c92365c76b0d951cb63b5872c8eb71de43bb473f8ef21cfa391c7790e451b563bc86d48d931de436446bd8ef21af2352c7830d4919be3c1866e8e7b1e0c39e47298f061ca2369c7830da51b3e3c186ce8e931d6c3a447398eb61ce23a3c7630e8d1c463b187108e0f1d8c38347358ee61cd2387c7730e1d1a8e3b886a28cd71dc433547178ee21c5a31cc7890c711d463c286388e9f1e1c31c46a58f0218e2274c75109d11a8e3a784e883671a8c0d946a18d4206ca34fc6a503651a6e34f81b28cdf1a6c0d940098cde0022335c66b00113c16023837e85b30cc416c42db86620b6a24ac4cb09291156266845488af133422b43b986ba0ee21dec35d07790ede1ae83b69dff079c77f4e8786c23a1a1bec36106f93ba61b38ee89d4f168c75346f786ca1bda1b9c35906e53a960f48ea48e070d94381467d86b619f274dc3391d35092619e82488447079c111422783ce089a112c1e704490de61b0837887ab0d941ea43cf86ca0f3a4a9c1e912a50ab619d82ac85630cec15842b386760aca20cc36708310bd619c82f485df0ce417742ed86720bb2102c1e5040908a60f3822884db07a4136427183d209c2210c3670841106e1b3841a873b0d8c1ce42ab86760aaa157c33b055d09d60f4827484df07a4137427383d209ca115c1e704550e7e1b1839e8737) (ReplayFast.packedGroup 6 0xd2c19650698a9608a2833c5430d4541962cc900aa0c729cc7db448f891e12343c250618a96156282fc03303dd41760828272a0b7015429383869fe7011428c8ff2a0b313bc1bf4c3189d630c282bc3dd20ab14647825053813a15441ea5051802a02f2827c2bb03ed4136276837ea0973cb430e5049820a0492823c5990b753cfe0688f3e8e6b1cd437650458cba0d0a821cf2d0c3d10860838420a08316142ac4ea786ce3a9a81fc549079d40f602d8398a07718540b382f29e5f195c3038f2e9e23019478850398cbe17f281bcf690a7140d62868a889f633ec47714f0f836a3c3a819c05503f140b62a5902ca06313f41144eb78d0a3ada817c2dd1db140b616e8228a057121476950298bbe11e2813c54b0abd40962a5855aa04708ec7c950218a1e07ba79ecf3d03dd407e04380a6a03b149402881f8a037148c029838689c3148c27050198a4a3e3a359c5230a75002635980089f6b175c7da5017872e0e7c02d83b098e300cc0178c7097fb010c5fe8126a02b2dcc13d8fe316ed404e3b785e2a02302e42ae4b939fc62e4a807c66f0dbd3d361d280809d7307447a64be58a2a00ec75c8370972708545c98be4a01b22cc3a74be597ca09f45cc500b8a2e16ea5c9c215172540261ed90058a92157a5c9c27b050e2e4a801c5f10b6d1dbe373876e9ff30b442ed853a9fdf196c2f1876f0dce0d227a8c65b06913ca619c83371fcd319e74081f8842b30645ca821517620a2c5dd8c6698b3003c00e80c0989700f40408c15802a030205fc03d017d2ff600e80c494cf0b041648a6697770ce419d8bba974b0a2c5fe4b9586760ce47c24b5789de2d5a10bc05100e1085619c833b1f0a312c7f78339067608545d28b69042e10c45dd8bb4845707c4034820e842f0d640e3852506760cdc10b8b4100a21dac37586ed1d021d540fd8ed50576176c1688b94842f00ec0e3852506e21bb43aa8c14842b312c01d8359038e14947f7833906760cf4145826d04de00742c784fd0b3208ac5ef8c5908663ca40f783710dd61a8c10a8217148d312e12f833906763e145fe828b17351bde1ed86f6982b14e42c2833d066e03d412e44e180a630520e3c4e1038e19040dd83dd09b530f60378edf0a712e3e5bc822f179d1cc634f87311f6d2a262f0853a89c32e3c270850f151130561f4838689c32e3c10481c70c8206ec7a88b61170e30542708c3c982b2e1c60a81c7171e40147fc8bdd0a86312c1eb8a88982b2e3c1178c1517b930f65c79003187a014c0e384df18320f5c62583e9010e1c741c35005970e2d8401781ef171e400c61e81c70d4e1ab474986f30e9630b41eb8c4b07d2021c1dd4fff8a4614e27fccc15171d1c7638e83ba96b7014c2918b5a9fcb0af44654c2394c60b0454c4b51810a021c5e78b5118453f6601883711d2e01ba620c0310dea1bb4340875500e20b0476a4c378d7208724f3c2c10592279a618c4f50abd305619c833b067a08947ff8222838f071c60a8c198a1e14546164c15838e2a245c74c118b0a15725f5c4f50ab52f8e0978fb30edb1db40a447038a921c0a5abc4fd0abd2a2661b8a8917ce3fe413e8c311736145c6084a8997c62fac13d82771512145c7f18b5698230cec19e85bb09ee0814604c00b002e04925abc03b200630746088bf71fca30641058b4b16ae0dc421285bb0b2e3052544c03b200631046338c090a46082c5b2805315120dba5f5cc3720062fcc5f58bf1200a00ec7ec81eea00b0ce419b8fe9179208b41928be49fb31aa43aa8fd90bb616da5f1cc3704fe0a141038be29ff309fc5f34e858eaa3f6261bc33906760cf4137826d09ee005c1024bfd86720cec6188bbb17cd2fae19c833b17d62eec6204ba9810a029a5d0cff903dd2d6e1ad806f07fa14e25abc02f0a46014c19e83370dea1bb4340875500de14e4072858504b92d4619c833d1693154404e822a95130cec19b86f50dda1a043aa80710a760b1c2ed82d1181129ce397874e838f14640e348fd84fe2d1a0e3cb8f038e23f43259003038a11bc235833b067a0dfc005800f008e01041028b4116a213dc7718b5708a210a457d48fd838e2e3c47e820706f2190432583a7169229cc2fb8e8505062d02539c33b066e24ea47fc543077523f61048b5a91f325b41e8cba914e9071e5c790030c9a071c19d833d07f223e41bf800b001a081427a83d091f32e3c80181c70c9a0fe447e844f00d2191c19c81c106760cf41bf800b001e011c02282050d2a13dc13a8ee3200a12b45d088f9186e03a447d840b11fd23f65398069171e400c19c864d038e0cec19e833706fe0de4005800d001e011c022820507f21a5427a84f707a209d48028ba111fa120c103893b15112ea615e82c115452a260e3864d07f22ff447cc0e907d223e247ec0e911f929ce3258b8f20060714235896714e60dfc57d804702362ea2539cb8f06720cec19e8a7306fe002c007820509ee09d2539c33b0c962e3c80181c508d629cc19c8a8912ce05041bf804704c22e4a336c66d03dd22ce26780d1036522c645882bf1165401e2898c6697432e8413e8beca00b2da413e8b72a0070cec19e90018a6201941024fff89ea005410246f78a921bda7fec51906fd3fee1d1837c817f020400a80be9ff31ab4379836e8157021c356868501550e0e29183829fef11647fac05b0739))) (q (ReplayFast.packedGroup 6 0x46b628a90f2a357143c7bc51a98cba0d228d3c515174124fe15f82c9127d46960f08eaaa3470f8c07d51818cba16227bcc22f1ef129ee0db81c301f50eae1b183610755268e3038151096a125248fc9a3057a247a36dc981057a29ea2dcc5170b711b4619885c10576098431c86d10db644f685a81ab05b143a602a81fa9e0f12dc7834f37a3023cda181c303060a26da789c4c31e253b5e18e8ed69f9b16b432981d7058a3f343b7c76f1f65368689e90e88c9b0e6c23640618c9a01846d08204a343046c2d8844aa1ff0b1c4a448e98222107a46fd18708d9236e87f84dc917700f404048b1917622c416482c111b522ee47488bb057a237a8cfc1b509b543860e6811721c146760ee84dc8cdb19b40384913922a0afc489510b8212442a1a2c65b06890a560968294a3373a0480c51998b3209c28c7c0d707e9404e2df901280c301848c7519788ee11d456a519592b2256c238895ea32714a41cb40198032005400582011cfe019a8c8c65b03aa2f8a536c12f025a29b28a2c9ef228926ae17c830f062226aa8c7c64d0c8a18fc8c1518d85ea0c9a8c5c08f011a07228c4c10d05be09b28c3c05f0735461604c81c8a3073b9c1025171858245c28b5d16b0d1546065348fc8a2ff102c391517d822e073432985ad22513b5e30384b502a23b5a8bdc3671f7a22a28bcc54d044945de39786e4a2eb19e480e5173825e16fc8a5c477058e452a3b6c76d0bc945c632981cd08ee04642d591289e470734791516f83d20aca80bd017075145b60e883170e9a1dbc8a9516b82a219ba78fc1cd1e3e0d1287cc11903aa0c5c25b874d1e3f1b8c372868d0d2e43e276bc1731e3e3b5a894c12d0b8244a28b4c1b708d1459e0a7866ea2cb16d4734501385923eac2d69012a2c712147dc51618a8a15628afc1e503d20ab28aec54d211143e687c81488e4711dc7db844b0e461caa8adc4cd1d9e181c8acc73f0ea1455e2a2855a8ce300bc33890c4a14315f48505155932a0c5c52051538ca616ac2f15151898e3c2a8a7c31d130d453650b892708ee28428a5c11b0b5e44a22ffc02d09d217fc037514993f60af44f449ef86ce0d8c23249e793ce27ba8a3c183018902b6056892d023a24428a2c13908d5450e0ae841ea28316ac30f513f81c6072289ec62d1dad42a623590a908c944ee04a8226a2732bc42d78adca26f16bc58651358c0e054430f8f1f02e544ce36a869ca26301a47df512f8ed21d6c88dc5ad22351dde3298fab062216b43bb512d858a0b1c492512b823205da894c76d0bc5449e16e8224a24b007400b80e2a24711fc769512182760aca88fc1170236275a056c1170159447602983892107420c037511b8c3a18b42f151198816115288bcaed08ee2b62854c135083d056600e8159215144560de82b2a2271a3c3db51118b7e115a887cefb07593b7e0298edf1ffd4436326864905660b9c0e4469b8d360522885c10d03911dde3bb86e0a213059c0af841ea20f00bc86280530ce1441609d82b0a20712042fe4c6798ce1a9a880c01701012e8601d8ba0a067149c81950ff836e11aa87ec1b709b943b608690eca1f7074418b874c9f1b1cfc3704f7980663adc5d440a980663adc054417982a23de47c6417782ee06940bc50f9835605ca87bc957151e0b24562414b8cb607540a5437b87be0dea873c08f21cd43d60b382f49d2f3a5c03a50f380a24352878c525203a1ac63588538a1df121416842998cb6075414c50758b5a41d2230c06308c20e72876c2df04e543ae33d806ea1d3194c2d685e2a0a3002c82850e7830202f286dc04321b5439623a8f16a1c7131c19650cf801a433a14cc2991f960d12491c2bf124543860a481ab02e1437e0cb80c29dbf3b7c03750dd947216b451b50db8322047c86cc01d0179435e0fe82b0815b046c4c740a9815a000c05450d5806201bc74b874a93f31bcc85d49f193e20c4417c89f893e327c41828a0aa1a702440604bfd83262ff2868ca2713ea0bfc4fe50cf802a0202521c5b10b5e290a866c10904e1432e01e80c0a193016c1cd50c7a06e0dba3b2c6a50eca178a7b5c50d1ed52f8e23a8be2a02b085480a4f4380c23d0a76ec1dd1db93df625b8f7ca17310f485c50c38a2e156281ac525206922ce19a88b29d9f12cc76750ab8a2a430a09bc13721554316017902098e300ec6384fa783ba3e9a78ac1d11e293d760ee8f5c8ed70d643b550c380760dba860c1e903ce42fe19290bd865a056c17a50bb8a1a1d2a85cc51106e142de0ca81269f07175c7c150b58b820a5a859c4c31ecd42c60ee84d68733018c1cc50af837a06dc0cd50ad80be0722855c201056142a6092819aa14f167413950a581ae07223dbc1d502911ed63da87b70a0d428e0e881d703aa22b2850c5790a0d427e26083c11ef6136c0da81b9095619141fb449f8136127c1e9509d812208a284dc1d901723aaa1aac1db06a9426628b9060a12f3ecc394c7290ec9425628b8ecd212713f42ac4e8586e23a14376509183223dca847c191024542360c98122a117010c09250898122089a843c54b077d421611a81f6a1071a0438050818a3241fe022870aa0fb0e84385507b858605243478344a0f309642ac5077803a00340904f699ed23b5283ac5af165d19de0288676a0e709741038248a0e30fa482d506f8a4a14e2836c19520d7) (q (ReplayFast.packedGroup 6 0x22c5b88227047608d47478b6c8b13142401d86e909de0dbc25e86eb0b0a3a4c1c28589188a15742608ee917122e8a2c4c3d90ab90e1626784cb23e905c6016838502e10db65c08b6b16fa3f545c141718a1218dc26784cb035e06a43158b6316ce318c221874b06da1bc437680e90e921c3c25c84bb07fe162430c875f0d2e0a2c0b84b678a1200c43748c5509de2d9c7748bb3171311245604b67899e132c24c8c4d0e961bac3768e930e1e0ee41ff80870b0a2e241f1855c870b0e140164ac1899e132c2668ad716222c84377c38b08fe0ea21c2d0ab0dd63a4426784cd05162ecc377804b00b60e1461f46ef8a1200ec3748c55007e42ac37887490dd63a4c26586ef18c6110c25d816b0ac11bbe27984f109de133c265803f020e3ba4013849901060ee462646e988620dc474c847b899613342c8840e86db133c20086ef06d508761db854317a100b6016836d181503fe046809307ed00b6016820d16ce03fc61984cf080203a481a402d805a081c5e3402d98d21c34748814318861c54340821d176e08345b3802d01fe30cc028806f00e203a40a08b8d18c210461d0908087071a0438a4143899e13341c140ff843a2edc266836d181603fc630843f0dd21bc439c847b02822b0207fc21d176e00e4208836d1816050c10e8bb701fe316c3758e911d0231a426784cd17422d9c1d291f8974308745db827d17ea1a0c103828f20322f1a1b6c21d05062eda0a1cc69099e08745db8039028631841b6850906de1bb4387840101ca0ffc2c286eb1d0203fc62d828318160a1c13e8c1f17ea0d2c341825d0536083411a8bc7203a2d9a0a1c21d176e133421f86e90de21ce423d81430282302c560c20d16cd0db610e8bb70072133c2658ac118ca11141b686eb0de21bb474987490e1e12ec1ff840102d605b42c280e5171a030c1ed8559189e15041db4b3b88b22b52560c21d176e03fc62d84cf17421bac3768e930e1e0ffc2c28b3b099613348fd8ac1157e126c268845b22ae193a8fdc4cf09960f641f18c4f171a47d604383b8974308745db803908230dbc2868c6881ff00e4219836d1d32132c26680ff08210876634821d18662e8462791f50e1a133c26584cd0a323fcc5c68401010e03a41dc8b670e0a3fec37c91f98706310a8fbc3e1018547d626784cb1d260ee404390359fe62e325f0c66509a92e8610e8c33008e14641eb837e843b2f845b38515174229a407280e9043a2e32534c4cf14d12f8601f84cf21561bac3768e910eaa1c3c20080e517c213340408209041a31a45e38c0b0cfa40d462183a518c12f8626784cd0096016c1c28c4294d342ac3778400897b133c534421d8a2a00c4265836f0de21d2486d8c1f063208b418d8be1097a3bac0c98c6482a71ae4044821d02a619aa620c52500a21bac6208e811f1d384e2ba8e131f2547ce19d85cd0c9d47a603291e8a3e3172c2fb51ef8cca15d426d81b907f147b67338204a3d70a2c13f8d32a3d314c41cd51e78ba611aa89cd1390b6216b456d459b8b3e166c32751e58b9e193c2cf846ca3c72c042d68afe9d1b3a347ff46b18a4a1ac2534d0ab0dde0ffa16dca6905b5101e074874b080e1bbe38886eea3c316542c9864e8edf075c32d876f0691477e0e7831f014605d28eec6070962186a8edc315068d3ac60688eb082e705cc06386e1068147662e485c70a0d475e2a5909c8bcb16fc23a85e4a3ab0e2c3c191d383860fe28e8c12f0b7e196c1a486e30d1a1cb43b487b71f6e10d42f15111825e11d488851cf88fe0e2c1d751c784ba03842c091c68d1f1a3c8d444938ade0cd426586e30dca1b7c39688b30d4a124c22a4075803e0f4a039c5cb08d5000603a800100e54736330848509a90f562a483d4a3270e5c8c991cb8a5a193a8e4c5190e15397e21584431cbd471e35b8ed90491471675f825ca387075c1a350438b6212c42058e5c8d8f133c19a856f0d8e08e2778c1d71de203b2540c4ff09e215624fbd04307e50be6540830d05f227da540ca81140146ce8d98e4aa383131c85851bfa37e27ec1888a18a37f0c3418d8a9a8feb1fd43fb8026a37b18240d344f589d613d42ac5043873a017c1fb4fab839e0c7c05181789f2f0c4432b90431f553bce2a385588d83081c15941a785f6084c32e856b0d8208dc0d381ad1f2d1b0636086bf0daa1b7c16d81a51de5458e33084dc9e8704247a150b9806242e2882c66122c5228e2eb9104891f132c247489d913a228c2058894a3770e2c7c151b98ee6366c21f84251afd36ee681822f1b7546de0208e8699c314641be4cdb9a5208bc6604cd799ae08c41168cdb086233828dac4351a0d46ce72f84331b11335e116823119ad3c7e8198d2291ff046478f443b811623fa214c429087639728d8c4410872109c6bd4ccb846208b46654db799fe08bc6db4c6b845a31aa65cc443085632e28d7c51922ad3a5e69f8d4d08623512706ce97089210cc7064e979c0610d46fe49f393e631e463d843118fd27ce4f98449086632e24f9ccaf086a32a24f3cead077523a63a580311d2d168e2d188e89247248c4d689fb060e29f24d3c9e71249248e491831305fa27ca491c98905f6269a48fc9e7124624d2489c913123d465e36b86c51e7d244e1648912818b004400f80c4a32b078407d4ae3a32a465c56d847315c5359e6bd84311acd) (ReplayFast.packedGroup 6 0xe840a18b52962f3f3c2668b3f16d60e24023907d16f91c6e7e784cf09962d645bf8b3f16d60ee4202804701062dc438583a116fa050c7c990230e0208d48ba8b6c8e332e141ae8b5e8977024c0168fcf097611ec38c871b0e1e1c1c58b8b5986ba0e145aa4b17899e2d6225dc4cf099a12ec5c08b1716fa050c37d87110e0e2d661ff8585171112ee7e784cd09760e146228b5506ba1c347488389162e30d225dcfcf0e121c143a4870f06ba2d645af8fcf099612ec0b5816d1686011c2b0435d899e0d7258bc3a116752b3626784cb099a42748448f090d6e2c5c23f8acc973f2e7c0034bbd82d63a825cfc3e107ba0f5c049802d099e2e7c21c8b8518920e1438286f90e1e050c2008c3b01d23fec5af4b9f812600b426785090e661cdc7488e930e22050c20083ff0b0a2e241c280e9186a3fec5aa4b89899e132c581cb7f043b0edc2a085588053198426a4007800e00a4049804106fd00a60039055000e00a410e8b891e3200b431884cb035213345cf8afb16063abc5c88aa10986272c58383171e612e7e267838b15e62be42d58af70cc21ba25c8cbaf088231725c4c02d099e133478c8b3915f6473c5794b398872111c5d54a1b8a92141a10ec02901260ebc1bc4029805a3fcc82a802904391cee38886fa805341540498fcf06fe00a478c83a10e760a2c01647138e26100239dc4cd16862e7c074911c86bb03a4200400786ba001a38fc035070a3ab41b744e7887a112421883728947162c327447d97020db45be8b3f09ee2e0c23cc3a51fed0dce27e8549188a30d46238fd517450d76016850b0b12024c26784cb0abe15742a084fd0a9216141ff870d0e1e3a4474986ed02860edc1b9836b186a311c5d184311faa3112003c00706ba2dec04984790e1a3a4c1c29005184911e604984cf08f208bc5e890250b0a0ffa202c4cf0996128a1aec093005a133c26584cd0abe15042a385490a9630945e8808b06ba1c14387840503ba3c4c2ae8ac1224640ac59a85ab1665101626780c301ca304420244138aea3b12003cb39005a024c38f8b4f000e431413f828905162fa46078b9d020a139c5bd822f17a2409416e858b0b1a429a003c02f005a13343538e910286308423e8c29000e309c22c8abe800f1ab433f86a70e2e132c266859108f6104c2168435000e30ac5ce806f01d22ff45bd447d8d521d54356873b005a142c26685df08fa14ec0a3852517f6081c5de471f8dfa00b2085c05b16723fdc22c84f7207a10647718161001e042c04081e121491bf6142820d17f51bbe32f86e98b9617d230cc143187112e626584b88a13133481444b9887212ea10ec28b16d5024e28c809282e30e947c34093812605c4016821d0512303a23cc4cf099a287c50686ef143508761458b9d050a065410e409382e2024c617440f82d60394061409382e2024c01643c9885a111c6138fd51739024e61584cb099a024c61485df087211e439b8747097212ec30c816b181e0a1410ed06b17f5024e61584ed0a12133c26584cd0126309c2c8842d081e1c7c38c871b0d5e1c3c383874708020ffc25d80e50b0a1ba42ae83c916f60f6c5c8821d18490f2605181ee812730ac1e48b89178613bc26784cd0126050c61084590e6a1062049cbc116f6133c26586fd0df61d2438884bb080205b40498b9c9787133c5c684591842050c37d871118220ffa5e0c3db171a11fc55e4b89879230945c48b7b07ca0e145c6870508b22efe37c8bb7828630825c4cb8917430a2c5ce4b91a13a3c245604b89984a13bc27684cf0996041c7ea841f18423c240a1909d0df62f4438384a381160ee21e4c4ef185613b426784cb088e2e747748fd51842050c37d87110e0e10040498c251e120e141dc8b7b011642745e8409389de3ba40838b3909e613c4251809307b60f245bd80e905122d3c607803f1eca061c2b0409381ca041c0498b7b16c703a47af8b4e8127024c534c04301811ba626784cb0052000c01983b916f6309425ec3db012603020b8c02d02e212f4374473587822c3a374c4ed099e132c85586eb1d223a0474981430e6a0ecc1c283b900060014041808b0dd22df45e98227077e08d47478bbe8dd31424374858909da2d8c5348b8117ae089c1df82351d1e2f025b1cb8317b2089c1df82351d1e2f0a534c4ef09da3f5422c84191e1208a41458b908e6b132c39a8c3b2156110c14286f117fe1d2425c84bb0c3205ac8358c128e6b14242c48b6317122edc39a803b0dd22e041ed84cb007642ac53486e90de20394629874908862e825dbc4cb18ba2e0c8558a6908860f6c37880e50e922e8625d816b01851cd620485090b1213bc267873508b21d2c376870f080203945d083db18b23b8a5d0c28b06d92e362668afa971314242c484ef188e00ec3748c451faa0a2c5d14b638a12162426784cd014200d4374836f0de21bb43a4870f080203a45b38b630e6a116462483e508862bea5b1c4cb18a60a2422182850976305c5b18c0096cf132c62e828908860a1425d8c1b180a2d8e0b5906a8e6b116427784eb099a10647718017073e0e741e083a515f6110c5af46378df63a4438386eb0772000c1b74589899a10f42ef836b0e6a11e225ec171005a1624284803b06de12f437585851d023a4c31b855c8ebf11fc757463789da133c26583e307b22dfc1dc80050106)))) (q (q (ReplayFast.packedGroup 6 0x1304579805f0982105c330802d099e020a284c35d082e000c01684cf0a1206c4564450986ba105c0018093005a133c385804708fa2b2220bc35d0976105c27dc63f0c7a47520b9c4f709f60e540b944178126017c84f802d00060d7425d863f157a105c1f9838b06f206c225dc05f099e133425d85090cc22c642b0d09f1609142602f835d09aa13042668afb06ba017c26a84c1233a3abc28481af0352133455089cb12ce0c5c78a8f4b1e0d1506782847c8a130d7402f84d50982139e2668b06897700b425d85ab00be133c2668b1b213e2c1a20bc417071112ee26784cd161e017c25cd09f171911f662f84411765105e1e0837f008e2ce45c88499082e110421a8c50882f2eac2138ba682c3058401343cd882e105424c8507079a009c0238b3917210e261c4843d0872109c6158499184d0e2661484310886314424c8c5c836311f462f4173a1420fcc1fc83cb0386479c28341438c8a0fb47e2846880e7119c23281c30c920fe202fc35d0996133402f81b11669017e0b9835d0006024c016814300e611ec02f838b071111ee8b185cb22d1050e1ae8173005a11ec2348465036e458c26584b90716050a23dc35d099e132c31e864909ba06e423d83f7162111ee1ae81730c7a13740db846706c613548ce85d30b96173c049847b005901d603a850688f7132c25c84c9111e11ea0b9c4cb099a05cc59a835d099a132c0b981b1805a031c3308b330b562c82063ceaf099a132c55b919d13ba0c5c0d880c70dc23c520d8c4cb099a25fc0d781a91e0e2c820b9c35d09763abc001802d099e132c0d781a900e60e2c2318aab162212e458f91630cc217e40ee84d512ea0ad44ea84af02320c5c0b940739d5e133c26584e7036e06e40ee846b00e619241fc8b1115562c744ba89d5023211dc0d844e7a2c6137431e863f08d6474c25c44bb805a132c56b84cb0b622baa25cc4cf0996017c588447d887a30ba23dc3c30a0d0e2662a8431086a0e2223cc3f307ea19240e1846c88370fcc1fa86451ee10db60b38f2486bb133420d835d090a11ec56a85b100590d7620d802d099613341b6841b005a13341ae909f08f10d7626784cd06b911ee2668ae488f32c1458385ab15f5017e26784cb00bd106e016847f090244e2202c60d0c22141a1ffc57507ed0f2626684cf090a2b2a0d8c2c90c6a06a40d8862b0ed90ede06b83f8871330bc5d98385808e1c2a1b9c59b08310db659985af16410d765878b190b562c6a10ec4cb099a2b7a0a1cad715d616ac574410b8022008c090408395f216ac57b405f963a16ac58f400780b622ea001c00700060f8c1c4808300be30ac1ed8c25005a133c265810b0286150427e83b707922efc38241438712001c041800300be0f8c1ed8c250126050a085c0070712000c041805f07b60f8c049802d021630940a1c4cf159a2f4420284b90e09042e1ed8c25099e132c2a084fd076e1c2438286750df211ec0a18c2718423f545d0405f87b60f8c237802d0a16024c267805f06d61bac3768e910e2e1c3c0a1847b07fe1614085855905160dca085c4cf005a142c02f836b0dda1c3c1ff85850dd63a4c04984cb0439017e2858443089210c46248baf18a6017c0a18c3b1faa13dc27e8479159a2d7c5ed874b1d5a101202fc4cf099618da001c083071200b428584cf0996017c085835d06da106c0a186fb1d221c1c375836f000600d41dc8b7e86db00b42858431089211bc267838106da16141ff870f0dda0dbc3a5803508f90db6016850b0862112404983850e3e424c1b64385805a024c273855886bb2dec61283850e0a1c3c1ae86fd169d042e1c4805f010600b425d8b7b184a0e1438487050cea1be4387847b06ba309c5a7810b176d12ee02f8083005a142c04984cf09960dac37586ed1d223a4c38b870f028611ec1ff858508362c0c1b586ed0e1e1bac74984cd0e3e2d6462283a51675106e5be871f1869017e0418389000e00b42858093099e152402f841b06d61bb425cc70f0c31106e01680070712020c02f85490126133c2668b7b0836308437e8b4f06ba1c3438b847b184e116439a8ac08837133c0a1871b0df5017e1ec84b9185610b46138447173a041c5bd84cf099a12ec200870d1d22050c61084591faa106c27b83c108f224140f080fb00be0e7a25dc10716c5042e1d2810a8973142c267844308922e145d7803506de1bac3768e910e1e050c38c8401187600fc02d80e51e99020e1c48007005a020c25c83d9162e12ec614844318b912ee2858589087230aa25cc50b07ca12ec2c48b7b184a0e1438487050e721c3c284835d0882109c5a78b9d184e00fc26385608107142c1f183db0106162461584390972010c5d040838a16133c2658c29188e31742218ac106d63c243758e9307721014041906917b112e628584cf0b1214246128c2b0e661cdc74987110e8e101420084b917a203945de4b178712001c016850b07b22c5c614836b0de21d245b34b178a9200b404984cf0a121cdc38dc7110c3341041ff44bb98522e0c38f8c468713001c0498b9f07c20f741eb83891706311c1c287050df21c3c1ae8b5d1ff618621c4c093005a12ec38d870d1d223a4c1c48385170a111c58b43899f9e13346248b55088e0e245d18c35008e41f238dc09309763f3c0168719088e1c6c38286f9162e0d745a180470e16) (q (ReplayFast.packedGroup 6 0x4c1b280bd07c9277e3cb83fb10920ff442a49dd898626924eac5cb090227ba1fdc58107f5274e417860706da21421fdc36306ca03841fd49b3837a06dc0ce49ab9cb2390c2188e60934f467c7bf49a582ba3dfa4bfc36306ca158c2b483fb110525de2ba83f292eb3d3c540488d86c60d9c096812f104f209c7da888c92e7354c6ac848b1aa925362d584772251251e24186ee8e5316fc1648fb70e52178a38fce03050635aa250c64f09421c7a48fc52d0bae3fd248ec2ff1f91246e0f09162920b15142a3864e911f462c89f48819b0a09fc69b4873a23e047448e4867832642c2088c1111d452176330919c8fdf192431f85fc8fd7385c21fc43f1a9e10f46ae443f887e110470e47af8896343c2188d148f5b14b42e5839e8f0700d41b7476d806a3dba381c3db0e051d3601a87478a1a1494863473986a6253239bc7811d651cd62eb91208e673da485d472b8a4a2a22390c531040e3acc1024551813a1544113471f8b36107a38dc27f05120a2c69847198e3209f41438dda8e33357413d8d3a8e2f38ac2248e1882f312d40bc471189da13f42dd430393560c0c4d2470d84c2371a13ac59d04e91c2609d85d703fa0aca382ce9502491bf6199812d0d3d1be632b8151096a3ae233ac4851d5d0d4e1a9897b1d5e12144ac4353925a25f4329867504aa22e41a9891b07fa25944b8909f0df23eac4bb46f9895e3afa31bc50d1fb1187627584f70b750d4e1a9897b0cc618da1a9c92d0bb625f42db85ad063618744a081a90576251c19083531bf51876165892d12fa0c6c2d6865304aa095c12588b912f224e430e894706423b0a30ec609042618747c08eba83530c140d4467584ae25e21a9c3530c6f32dc4b24635844602548c246318b9a17f230cc49b083118467068e968c1b478c2d891368bf3168c7da45898f5e1eb401345798412228a2b0c2c5058625b22abcccf086233422a0c54907a5142628084f30abd139e5068a8f062a2b1a25dc03506de02967b680a489730f541f244998932289c17f89f489330c5417d8a8a882b10544d3447da3d6378413e8d6a8897109421e8d12882f387c1f48e2085ab16b414642658cbe0b342fe42638b9a0aba10ac417042a00cc5a8844b04c6071c19c833b1f0a2f9c13087eb04ca09dc5fc820d185a2d340288009203108561318339066e2de410a8b931fc22f9c5e782d51fce3032131c263082f2e6c13e8ba484c711f40e3833906760cf420b89df0fde07cc24c8b5100663e145f382630cd61a9c60c81ee89332de410a8be71e5209ec606441786720cdc20b8499181a3f9c5bc449981423fa45c7447d86760ce44f2844b882e3f8c6064417845a3fa45e74415867e247a1e6ce951ebd0f2e0748f7887933dbc3a543c793ce42aa1bcc657058a1d34371912f0dc10d7628c8fec868b319c0f741a98576098430486530b5a06a43ba861c835f077476941a98d9e1b4c89e416589621dc2085c40b0b6212c422587710e7a1c82041c6290c4e102c22a84950e7e1caa016d16b0291000e0418003005a12041e440039d5e00b400185a70c62133c26581af035218ac0b28aab068a2c7c588835d098e2754085897486bb00b426784cb15e90d16267802d09963abc55580030b4e18c40d4862b216213544ba89d50cc22c741a28b1e82cb000c28b83891d5e00b40018631099e06bc0d4862b099a05941ae8aa906f2274a1c4c4c321610de658d8b0f0b4e0e221aec0030b26165c2ca8eaf005a169c31884cf035e06a43158469037a12a426184c106f2271a0b2c62b035206bc2678631000600b40b28eaf0b4e16cc33084d509820de41ae4389821625ca1bcca9d15f2258c0858af286bb077401684cf138d05968b185b282c305940b0434585920c5c8258344843b08341d841b183c2135a0a1c61f1e5a0d12016c02d0cc2020a03ac5170aad00b601680750996133459084b900eb01d42ed8082818f0afc8b640938efe1b9c1a34075805a132c266809302863abc26a919d00ea031c59a4075895e00b4266909f09ce259c01680030b4e18c40d781a90c56133403a8f97136501d62d38075062e0c7c50141438996133424285611665024e0168143012505ce0dd84da8287427c2668abe82170c5c03a4093843a00b601681b901261372016c02d01271204041c5b7000501d625b8f751e0d017e28d8378805b000c016805f0c9201d42cb90fd08d101d632489ef21520e2c00180830a2e428202fc02d00060fdc1fc805f072a01d2041c4cb10cd01d61b2800309aa145c2a483d900e901ce1b285171435017e8f08597010500b6016807307f20e541c583f707960f041b2800300be217428383890107164c0e28468805b01cc016405f89321352016c00300be165c32489ef0af215f4016850680e7145c001405f8c92050c039402da1fa19243c1909f10b9000e016809300060d7402f810b09aa130404185410361020e041835d021613740dd81b9036e017c26a84c10976024c43a887302e60e2432490a1082a11a21c4c4050c9e0fdc2e783cb0a0d020e02f835d0216135426084cf15e60d74085805f09aa130425d802d099e1ba4041410b8976017c1ae8003012600b4267863d0c7627bc20b85090b1242c426b81b5036e12ac2548eed08d610541c983c707120f34085847c878f220428383c715e5162602f8417099e) (ReplayFast.packedGroup 6 0x22a42b5887d1141094e20b861f01aa22643cd8843029e1a4445587e1098222a42b7881b0e36094c17e879f09b2201a2b7c4cf029e0cc41b183670ade034431c874f0dba1dc44508fb510561ef40e686fc8d23133c20b83310c3e035444c879b10861fcc1b183670ad218e43a786910dba1e143cf8849098222a43b888a11f6a20ac3de82c10d3e3c8a3c2c4cf082e035442183310ad2053c0e780cf0f0a1a7c3de479b86ca0d9c25784b30f3622a206ac36506ce035425784b5096e22443cdcf7f0d3b12940da863b09b5035644080d50f650c2e1b1836506ce427c23c83f31096158c3c240d59102209c18584170ca618240a783310ffa1a7440a83fb0e36220c42284d9099e1b7c3cd86a501aa25fc12988948d3b22340e6814f1e721b6434b88b323be220c34e879a91030c2c20b816b0a0613c42d982d3004a0d8400983670b5604847128329101f13c427f87f984ae15623bfc4791115187e30f860910fd187e30f887f096e21d230fc41710fe21d4329830b0b56187c3ba877f0da61b9c78a871b101e3ce43fc487da2b21dc2436c1d52351216e32d82c911fd209e20b836306ce209a3a0c65906c60d9c3a0874f0b7e170450d8876904f16fc2e088268f77342c68884311a2d1b561f487ba882f140c2788a8110fa1f8426085b3114a1b5420b889e8fc33f1c4f246d5950221f47a788970fe6009400981210daa11fc43647bb86c20d8c6b884311abd105e540887d1e9e1f8444b87c91112102c20b885702321eea42bc36306ca0d9c6b983e91ad9105e540887d1e9e105a094cfb3025242d23c7c1cd03a61e3a421c36306ce16fc42148559a4a09fc696485186963572426c1f11d61212e26684cb11350ed61978335076921267e38a80908b0b2487d47a786ca0d9c3d3482586c60d9c4128fb511091a7e1b18367025e04b434f48438b821a7a417c36306ce16fc2e08a0c903f15bc80646f9862e1be23f9c7f3103e1eac2398862903f11bc33547f38fe611bc33588648b13009400d802100261e8426385888fe711bc4f7863d06c60d9c87e84668f5336cc1178cf48f2f181c32b861e86e3021c0198515045e150c1b88c370dd5096e12d913e89b3028c75c4417804a004c09041ed8f5e34220f5c7a906c20d8c0f5827b03da09f43cb84d9082e35946b787f31d0a360a26cc27d004a004c092836106ca0d9c6b28d751af23604245842b09b11e5e01280130f2d202e2e682ac8fef056c17644d986ca0d9c4488f7f094a06d431d84d88fe7140c27885bb0da91f3614482871b091f161b684c88f53140c27885bb004a004c09286d50ff91e5e0928d568ea306e426e466b86c20d8c1d443b58e3620321d5cc4121750a6e1d58025003600841b0801306c60a6c7178cab005e19ac3fa81ed0ea237fc1da82c3058a3b84722475186c60d9c7da8865059a0b2c43684530f56196c0ea917310c519ae1b08503004a09c46ee827f06ae391a20bc025002642da1dac3ab0e36114c12b82550cd61e62132c5cd04c90a6e1d587f70536095c229830d06c60d943e48861082e217c33290e309a90a6e1d5886b05360fec126886107fa1e6214dc3ab10d60a6c1b18367076a3ed443287f70a2a20342b5866b0f32095422987ab061a19740ea812f05860d0483d86df02361afc7ec8051009a08e2335c0e5081b3abc12e43b58a0600940098271076a04941b38de71a6e10cc43143b58a06009413884f104fa0ed42dd8880876b2084130883104f609fc012801306ca0d9c1ab8e271caa396c24590b71cc10d5e28184f10b750a6e281802509e20a6c1388c8f04fe16ec65d429b8f2e326c28a803b07560a6c647827f04fa1d4214dc3ab06c60d9c7da886506ca32cc65a8cb10a0600941ab829b04e6320c16980551062103420583710dd63a4433583b520b51e5e1b38cb50756140c012836304ee323c13882731f6a0b4c43288310816218a3a8c2b506c60d9c7da82cd05962194436845323221eaa3a0c56b0ad2203c1fd88708e7f122c1de45278a4e43a236ac36106ce366c72386bb9b0a10cc72d469f90563ed4450469d86c60d948c7445388a6216a34cc46f2371114e22987cd12ea2112229c6bb0e36202c19a884508a6215c4fa86530d3a1a6434f87510daa3ce43f9469f8996133c428909f10911a6634c81cd0f511a6635d836706ca20bc1b6885102a2114c42b865313ea1c6c40583350d3a132c31c86990d3e1cfc426915b10951cfe1b183671f6a207c09687a88d770d941b3860913a51a7638d880b06c60d942b1856f07e6212234cc71b10160d8c1b280cd01a21f143cb4453908a277c42a89d5109a212c34c885108a6210c3cb46998cc213044d3445382a2132c0e7871b101603342b58655066a0d8c1b283671d9e102c8ad87410e7e1a6434e86c50616114c75d83fd1c9a0c7c35d49df908a210c3cb89e713c9210e88288428f930d8c1b289768f8b463c42447b98f921f940d487c48e3709344ef47198e361c623d3c7b906da1e9a418c36506ce20c41b6886894373ed441149df8496277a506c7c51f6a1f623a2cc6b18dd1a663a286991e0e1ea24fac36306ce17042df881f1f6a21324efc24f13bd279e42d84c110a2181c7a787cd02a2212c257802506c2004c1f187f3063e028c8ef86930d2e1cf43be84950c46048421a8431198527967a7802106c2))) (q (q (ReplayFast.packedGroup 6 0x1fcc1b18365004a19844ea848510ca0ed43d5879910c604bc1fe81d310c2217c84f83f5196e21a4064802d0f9d00961b18365231e020c01280130cc227542428f0b10ca1eac4308863024a07ac08d82fd10d107ae260885e80430c2c01084ff044e00940f5801b00261fd44068265104221ac2818271010627543e488650f56218409288630236215c205825b10d20b4c1308213060227741958da2861707ac127886a83d7099412980830bb61fcc281802506160a6c0f58271041a3732182c65f0be90bf6205885684cb020c16682fd04ca096404185cd06ae0c143d5886310be094c3f98f4f10de43e43e7426584ca020c242886a86af020c00d801305b6020217ec08308a6198c2e683570bed09963f982530106176c0f58dcd0a060094139826506c60d9c7da87f304a638241b2836d11390996132808284a7094c3d582fd01050d8632f85f68667173416d430b890a020a182c36306c20eb217ec4850cd5094e161825285b7198424285fc84a7203c22941ab819a3c848ef41a986420d520b2c5cd0bed00b6265802c829716bc162876e805b0464016410b8c0a180c27440d5881611540d58e888107035444c8875000625d43eb886306ce0d94041883906da22440a88607082e194c41388750fe60d841b187b3111a0734085888302ca205438d831705923d240a54165866a207a085c1cd111a0d8c1b283fb07ea205406483350615035628184f10b66105c0b281a904a6042c257833305fa0c1421984c108360fa416d84790cb2194c06a44798106105c1b1836508f2221c44d87a7231e1e3c8b944798a0613c427f84f906c60d9420588a1110a1f643da918f0f1e0c7489a441b886600940098363024235c2182c417060a0d8c199850309e216cc1b38e4f02ca0fa4129810b05fa0b6c20d42fd81060d941b382fc88370d9c0128013024235fc20b865306c6393c1f48c57095e020c26084790c0e106c24a873d0eea477223cc7dd02321e9a20dc65300060d8c1b281510c0e1f543d0882f0fb20fcc7db856314e50c161b183330a0613c42d983671c9e05941f482530106105c1b288410fca0db4454815106090cce12984170b561f941b38365010621041b688a902a206a42248431004a004c182812110ad0c163f2800306c60d9416d888b11420fec8c783f510361e7c0648335039e1ef434f87308217094c0d4850309e216cc012836100260d9c18283330856042a199c02500260d9c72e8445024235fa182c02500260d9c2218431089204846bd425384a63d9c540425382d6094c26381650006140c27885b3082e1fcc1b1836506ce21fc43c86530b56181c182840b10ee3ed423c882310e2162419985c105820fac3b243058006105c1b1836506ce393c62b83e910e21f2423c887b10ee16243a0872f1f6d094e041836506ce0c120d4c08306ca0d9c0d48253060a094c0d48417083616ac263887e8837094c0d4850309e216cc1b0836306ca0d9c7198e410836102c26c887108f221da26cc1a9098e094a20dc4c710f1094e0d481650a0613c42d9836106c60d941b389a504a639247198e410916221c3e48a8084a7105c2d582528353059428184f10b66105c1b0836306ca0d9c0d4841b09b215bc2d587e522f612cc71e8e3108160fa43bf88a08adf0d841b38e491c82122c3ee84b722f5136628184f10b66020c20b8361108220f42d584b11c91106e28184f10b66020c20b836106c60d941b3836d0836210441a85ab1c6506a6041836506ce06a417ec7c5106506a628184f10b66105c012836100260d9c0d48e410b561f9409087bd0232358a0d4c3610a0613c42d981a906ca0d8c7198083082e009400984c105b6136420587dd02420bf43d344d986c2140c01284f109fe13e400987d902421ed417ec1191ad50b6e1b1836506ce113c23c882511161f548b887b08353059428184f10b66020c20b802500260d8c1b283670b5610d4420836d1152102c45084791116048436a41658a0613c42d98417004a0d84009836506ce06a471a8e390b5610b421a887f02ca358426381208353140c27885b301060d941b381a905b6394c215816505fa0c16262836d10650bf628184f10b660d9c1b282db1ca610ac0b287f31caa06a4263887910be102c23f887685b706a428184f10b66105c2d5844310fe131c0b241a9804a004c1b28367035210c422481211ae506a628184f10b660094009836506ce06a212dc865081620c20d4ce53086604846bb416586c20d941b38e371ca210c472b41278b820afc2f1410b82423bba041c41704b6194c304836306ce020c4ee810b10ea21e42d584b1024e3ed443b81650e7a1dd430d41278216096c20b81a91045042e4ba808381061f4412d841701061f5c2d5850309e216cc16987f3004a0d84009836306ce049c18287b91c4a3ed419387d90f42046c0858ebf09821f720d2c1a505b5096e04187e504a725d443f40d591161f244554083882e0cc430f80d511321e6c0a7816b05a61fcc012802106c60d9c17e82530c56196432d88ab0e36114c3e487e11036078c44584c101a205a4454808311423ed441587bd05821a7c0e681190d35020e19b87f300360084041812b04b50bf61b283670c02182c45484c10949094e20b83310c3e035444c879b10860d8c1b2836704a6222c1fd87c9213e206c45584791096) (ReplayFast.packedGroup 6 0x164c2ca84670ab1120e2e584830bf9189e32991408c4b198424086e88c47152c11285511e110eee27183ba842f00bc10b4229803a08a2228c4510cf90f2607483c88c43003400e81248aff07542bf461fa2663caa2b0c56115460b1c4a5461989fa13bc2ad4603801630522f6c4c71f75128e6658d8b045e333206ac77d0dba1dec39680d488cf163425144658aa61554214413588ca04d423345018d060db2065c4f30a02157c06580110a7a105a2f3ccf504fe338a2f1c28b1a5d173e0f481e704ee369a2dad0c50d4e1aa42c4ce810eaa40641478ff88aff04bc83d457b869609722b8c66107ee0fcc0dc84dd090a12041ce456f9e9e0cb2016c585005914fe10991971e7114f612b832c8a5719a465b452980c642b2284c4b51f5511ee23d819a8a0f13640cd450581be009a232c4651f06173c13845038c9218fc2fb44ff82360b0c239812f22260d0227cc0471fa5137e29f84df0a7913c629491ca880b11dc20587288027004c20241618026058226cc0131e8d132e00991d88953004c79340198026006224bc01321411256009857e88f7004c7b24455802615c20d1c013034511060098e7e8273004c09c44398026250a013c013004d10a6009850688373cb41b1441387b240fa1fdc4b51e5d0ed625484b886cf0704327435d83ae0d22129c43904a50bfe032872085f7430400842d98b3e186214cc48108f50a4e1eb835c81b30f8c86f40c5802608d406280d884c3194c88d41d1867e244a0d3c2bb22f90696220842880c314ac0304153857a0a620a7c4db036e0aca016c23504b900461fd815303a2004400f81a5017a142417f8261018a079c016821319aa053c3e580a30f29053e062821305b21b7c35f86d31e7e3c7479c87db213e1f4a016c1a5029e00b40d3826083a3053c2578fc7082d069e26c87c6834b032c284414f8a12053c065c4f30a02032a0a7c02d05fe09840a983fb018a053c3e587c70426182432b891d034a3cc20a7c1a7005a0bfc130815307f6031417d882d0426053c79c86d90dae1b4c34b86c50eea477c1da879510a6074414942fb82a603141308f150dbe1b843698f390eb600b417f81e9003e00441b185a705f602f422a8e7083a3035c73d8508834f0fec0a9826105fe00b40e880c50f961f6c3e3860704263c740aa81a70db21b5c36987df0dba1b1436f84971e7e0b641d984130fa5074601682ff04c2054c1fd80c503a2213c41d865704263cda0e8c02d05fe09840a983fb018a181c0a881d1105a084c79c86d90dae1b4c34b86dd0d8a1dd48ef8497076a1e541d9885308260a4e79f884683a30bfc130808383a23cba016c2fb005a098432b81e903ce0bb40da82ef0c7618040ad82ff05b21b843ad87870c4100b60f481e705da05340ad849501060bfc130815307f6031419a801f03ca0044427881d0f96132c25a82fb0f2a02f401680a3035633341498ce485ff09840a983fb03d2079c18a831f06ce1fdc3e5426184c21e7417dc4f30a0241e2130c0c502a60fec0f3885905fe20fc17d821304c220a427881e91b46141427985b504fe36f2130c0c502a60fec0f3885905fe20fc17d821303d209846d142ff87f621640eb80c5019a03940a9833503d2007c0f281e70022020c176849502b6229c0a68829017a1f8c26583130146333467282910526403c1a042d98cae470c78a878c8433077426381f38cc2136a0a9c3fb0fe2201417f81f30f7e054c78a86e10eb607a40f28e6909f2169c405841b0fd2200428180830fd9054e78a86df0da61b9434b81d1041a054c3f6808310023b1c3fd41f387f6201417f87f10cae13fc3f6856f056a08341a186df0da6054e30486570f1607a40f281530fd21cd427887ff10061e8c23a901282a703140f481e503ce09846d18d8f1bb20b64646821903e6431401781530d4d15be27f87ed07f6201417f87f103d2079427c850310161fa2281c2b70e1913fe0f481e70fed0bfe3f881e903ce0bfc18b82ed02b61efa27cc50503d213cc8b244f183d20794166880a89d31c1c21d42ff85fe1fc226cc4b7106d12560f481e503ce0bbc1768643222911e60ed8f4488ab1f1c051879288a7130475f402380460044092443da3021d8482242ff85fe1fb2211c1d723510d9e3f88859061220b2076c4c71ced0316062824f082d0316076881701060fec19280c481db206407684b1102103b640c83fb1012108c79783fb101207543d240cb9e9e1562062c01f002203b406580bd06ce0312065c3fb101203b43e181d108461f9c21e825d0f22161405188191e2a1b9434480ca887b13cc280843706cf0fec40480ed0f86074421184f30a020d9c40c85591e5e3f1c260881681db13cc280907901d910de12c855a81db0fec12e8f4f0a11032e0f28ccd1a061494287853921e21d4c0768e81019607e2211c7e707f60c34404441b896a1e5a20bc4f30a0215621fdc4f30a021fe21dac6551f91020e0b3808286cf206425b881086cb15ec12443638c4a189c311435788b23c42185c2f105da153c84442fd8bce17b4327429b8a4a143c29d42659b361dcc34c86ba84b70c444e84253887a109c71e41eb887210dc2118e40810707a40f3861505e900b60e881cf0f290096851834080433c3c0cc401b83aa1a3c3db401381061fcc00d801300420a6c48d866b0101008601082530106)) (q (ReplayFast.packedGroup 6 0x9221b2c031007231d2081c1b906c904067329077020604043978f72887b0c5421e487f8caa142243ec859201521ee2e590388ccf043417943558cce0d5243cd10b04e5125e24b83f290ef21dc54d831d1359215642a827d0516369a435cfbd10d5216627e885890ef0c4418789c490eb392413f8dde863f34a468e8d51063e354a439c11d02362462438c28904f63782213c4271a0d096e12d8aa5063a26ba12dc30f04b521163c58a39062f280418b898e8f972bcc47d83fd15f905e632981788cd706f4422437b8cc20dec26d446d8c9619042fa4469827211a41d2846c8ae711942b985328893112433584470f9518c6330863090df352c13e8dce8ff3043408487f904dd21ae73e832690d3256408b89bc90cb0a6c2878f3c8edb1db43c147118e2201d2431c33b0b9a2412430c4eb17d51f0e77a87c290bf217c2a84037807600da3e8c33b0fa1217e7d08e9c806f00cc01b8cc290b7190c31d85f48b4b192432285a5092d10ae2158e5a8153143c054485989de156242bc07307c9214e2df915a909f1744254484b92162cc44ec8509165521160db8198880b196c202414b88e2052a06ac4b101a9210e32988449047075442147f18fe2208a093c65b024d20ae2d0882a86f701141bd413382663c6a232c0cb08c9212603e8079108f032c013481f83e2207a0d5c1cf03552116160894c908711c48e8484188ee216a22ac4550a6520fe14382891a991f6e0e687da907b0abc8af84408f9710bc3e58e408287194c0a144a9a2be12a241dc2c7156520e616282c312f520de161895e906b0b2415f8944856f0adc161893c85e3166417841779e9605da252c59b094920ce09c846888933bbc2248ef90cd520c6896893505862822417c4550c9d1f163e2864e9047208c8a78a0a905b07541bcc31106f120ae170826e90530b8485347b182ba1ec234dc32d0d360c92249c1d50cb60d2409791d10b7e124c51947b183820d9c0ad87b0904f076405c80fa904b3f0405c8f0e90470c4418789988f2b196c1a143df808a0f7c3ca471d89b21c72410cfbd083a185240fc1c71dcd207650c89fb13121be450944ff83aa13fa40dc50b0ec112ae0e084aa903308bc6434817846208b466f48159bee08c4678481185d23cca407c1bd013e1102363cfe90d8d20365fb822d1795202e674822f1b51057e179815f0dd20bba404cdb9045e3402403c33b0882009c0e4810d056520166db8231045a3372363cb77045e2f32068c0d10d8d200e4a8894f20862552400c0b90fab3c3c3ea47ff84e242fa3eecf0f0d2a3aac3ee47fd9c263e4c00a839e8b6747842d947c3a3ca479c21445d38852174c3e14163813e13640b183288ff736ac1178cea8ff30ce40e447f58a1e1d823f9c03b0e8d17f62fb8fd10bf91cee287802f1dbd1c7636b8328893341c41f4873a863f150c04583e90e3a41c2183c78f23e2464a181c30706050c2624c8a7f06122a92183c313063e0c1c54146bb8d76257c49e82bf12911fc61868319063626da3f6c5470abd1aee61182bd059229c216bc21305ad0f4647c83d1127e252a1e8c6bb07a11fa68c5909082a7238c47a815311b91f1e02391c88f27118c32746d58daa1e4a088c1111d6518d619c864f0c27184c3e341c58c96071423542e385c618d23f3c4cb0be91f9628b89050ab11f8e77e85f70b9a0812112c54f0449185630a90f48f63241430b418b83161ec23f0c15f0392042417a47dfa3c23b323d2c0150f491f76294839e8fb7045c76b42e5a0023acc788422585ca08923ecc59b1dc51f5e88f887312f11cde39b8ea28fab07640cd47d39dce47b2063c5c1018d1f462e8864e8f9f190c17082ae826b1a0c09a47cb888a19aa224c66b08923bba3e4c5470f8f183c21447c59e82174c214479b8f362ae23e1c3910a6509ae13582f50c2a1062219c4330892344a3dfccc3199210c466246bb8d760b0453247bd8f7a11142238e028f7b38042248e148f73110c6a445d59a92385421a8e0a8ba317542e884288f6b117c77d47b3830e1e223d8cc59018204f48c547ab88ee454a2f7c5e90bde193a3d3c54b08511e9600e813c8f0f3e740c3817d0f0d1e8e16887a18bd617cc327413f828e04fa04ac09501c51e7e05189ac8f3b24142af430b81220c2c111479b9fd629aa09fc13f1aad1e660f881c70b3a0a9c48284288f2b023c8a3479383e2071c0e4844123d91e460df81b903391e3e321863b0bed1e360c6818303911e2e3c583150626276a3c5cab5063e26c239dc73b08051e1e09e81c88f0b145c2af477f9bf60a2c69e47758a461dca1e9d0b90bbe0f4c37647738a1a431a3b8c50d206e1e0a3b2c28b1a091d86028852518791d3e67d83e919f11d068c580c08e7b40e42fd851709951cc608280268e5f03dc07781c88e531ca408d811d11591ca645c81171189191e46688cb057e2352252c013094912ae32384aa8e4300cc75b870c8e37152c893470d8066407a383ca9107fa2a5a37ec28b1c4d1ba62ce82708db3004c25546d782c61b560af802687a71d5426f409b81360f4a35dc2bd059229d234fd0bd05dd1a6e0ec8fa88d3303a465340c5818a0922348c23b0aa10f2601883c88d1f03e40e4466b8cd61a3c6bf84431ac51a3e215842d1ad519ae6b38d868cc715d41fb86b7227518ae0e484d91d3d164e28b900b0e22) (ReplayFast.packedGroup 6 0x1366560883e886b20fc7418e68871f055c2ae83dd06e3087455f4317907e254c73442d38f160c5a123c3e507420fca100c1bd0386267a0d3c5d1156d06866638d17086a34420abc46f0aba11fc0ab83370cd23b0c75f81e3196e0b2c1ec84c107ba0f8c09184f510b2176420c890512a2083410382cb066e1c64445826f1dfe0b4c0d08a7109b2353c6948cc106e2354a0d0c1a1086627cc6908cd70ced06861a981a106320c6c4ed41a193d628e451b81a7131d055e2ae81570a320f741f083a707420f5c10090ef0676068483081230fe21c645388e73063d06860ee81a11cee3a547cc420182ae0e9c28c8aab041e097411d88591de6199c7344157957e43bc2ae80cb02ae048c0ee84c7196e18f41008043040e1412100c8591cf2250c360415790b211fc55f90ef0aba032c0ab820107c624541c788590e3239cc1238272871f41441ed84f501223e547c886b71cc5091e123863b0c7e0bcc0df8a82848f13d426d81b51e760baa100c0cb0aba11fc55f90ef10b2055c123855d07ca032c38c8e73083a11241008ed9013a099c4248049071d0bae106825d134a0eb2123c0cb0aba11fc55f90ef10b2055c26884d30982106442c833b0e321fc414f8e73144e0a7426c8201048e0bac12e44d985d238946908525051616bc106883718ed08063f8828f041a29c466d81ee82af07742638cb7034226cc0ce863d0176055c0ad84d904e608041594abf8aba216441f812303ba131c55f8043158304940828e68957f250c73442f985f2335c4f84a839f4609721eac20711020972180c30d06020c6c541438f9db202742a88fbd07aa009c1c78fa08ccf09c4333826e957339d470141a1898e068255bc80f055d234655b88d08417082c1d842298452193a55bca2907fa28d2485cb2d12160ff45894aaf81c209723d2c2d10e1209722a0c0970f4a1502175c23d05d52aae1078aa983fa0972123c33b0136443443c409b848e44ea04bc09b012e1502551c04318b2049240bc93b0c21202640b8808954308248874a9da34e380a41fca81107e1dfa3fcc63d0ff12a2e28c83b095131f241794a8185060a041428d5c885710ac656494d993a32542188c9884b7096c4a64a7f851637ea53cc00b1d0d0ac610182b08f9b0eb4800820e84db442c13646fd8f9a1bf253ac48510b929c6538872894e7375413f8e2294e30a2c34c4a6b994203a467e49e587e60fd431f89e494cb34040748ca28493383c77d824894c735641458e2a89570e342be83f2894b13dc25584a49467289c137415f8a8e0ce474d815f144f0cec14f89048d331a6468246fd8dfa355a50dc82b23121f4a4ddc8c113820ff44dd4a0d88ea16fc097909708ad27e66c08e61086a39624fac18702fa1e224dbc447136d27be007910093cf18f48544981853e0b8432743cd867209b20b0c161095906661e681988aff111c2d785b113022cdc2bf8ab8870700041c1840093cb06e426d40198032201a280c50104dd1e4e2cd879282a7054c45a47eb82461faa3f3c6610fcd277e091871893bb152c0f3853120021f243e8418983121de24eccf111d4640024eac4590839274e22c8efa85df211418182ef089126de2218d4e936b35742228e1c8c6f329c71686371c3926c60df81b9033126ae588890707fa2ca2282c621024a110408282b286cf0a7414f82eb85d60d9c0e441ef98e225440f740db81b614120f7c1ef17ca1a9c70d8d972336327a4d3c3f901b6150213ad10b04e926967078248928b27cc17490191a411e4e774849b0f2625124cfc09f027119de0748676868b14941a2497f9ba609fc70e45a19f0a254c2d08fa485d707241758878929b18344a6497588b20dca4aac26f0e31254628a85130a1e392a4a7c8f715de0ff4569494da34e387225acadd137a12d456b49458b363b923a0d1772221167e5f28e1884a7397c2cf41eb83d6094a2cfce3f085a392a215ccb9195210b465744259d4a39f20f5c1eb084a110c3a0442583d610ac72342efa076168c17742539356094c72484251cb90bbe17782ed0b3e442238bc7171ab124fe49f85a29287068476d905c927f40ec3c0488f911e0a2413d8dea911f389c13f8dd68ff3190c324864b0f89026e2a4809a8f7f1fe41384741885a38ea2a7c1850e8106360c68183111d0ba68d98ef71afa10c46b442298a9e0ba41148274895b004c25644338f7e10cc8da8d0c923b3294640874d193d00e601c803118ed245600790d885c744ec1714913820a429a47fc5cb220523e624283b0858b25ec1628738919726c455784b5156922ce4628907096a2432456ca79057a2aca250c45b09410c0e18189f0856f0adc4a482b914c5062e06180c1002a062a3cfc79f11c522ae48882bd1309229e45388ae915315441f248a79fca2332452d149124d20de6a787331ab51ef645282c5106d1ee63de8d3f0f723532160c0a303a307444cf8915058226d2452d0ff1531203e0e1880e9143233446a82c9115d025e04b81c8913f093c2a846358a6618d2184c30921a10d961b28746913b0c6c1868aa4913732741458c7491330a1413b8c90912f038c74a489584e61c62448c9c9014623ea446c19301850e5e8f483969117442c138488987c6030a443cbe51bdd0e662e882b0872f228c1cb83990a5a0ac2402cf931009221680e888393f21ad2440c58101c2))))) (q (q (q (ReplayFast.packedGroup 6 0x39c43c18087006a029209cc01900c606540d8801900c6065407685f31e1504d674a908a81db3d6409c813500c603b4413413584aa0b4400c824d040e04e47ac82f7024618846048f01213605f453d81350f5e041433b8565008e0ed410e89d5075904d6091882714f618847c9909b05a2045415a82590f8e0f9425c85491f120acc12f8105084a3e2c20e84f50b06461c44b81350ca244e4237828d0d961b24371877b0ece0d0c54c826184c22a6a136c0b9020104e67ac80b902020062031c123003100863b28cc08033006412a806300421fc4126919501a63e4c41b80ad05160dc2031c01904aa0cb43ea84c71eb1006600c8255040e09340318139059a0764077871904da1efc0ad860f06160bca0a6d10506f504e600880ef04b202e405780b503b20b44220878d1f5204e43d7878108921dba09cc7af20b221e2031c0ef049a095400c80af016a02e40ec869b032e0a7416682e7029a07a4341910b0272112403183ad1579053614e814d044a45743d1885c85cf03bc05a80b903b20b9c0a690590f7d0b9e8269088829b0c940a6869e853b03bc34d80af016a0b4422082fb029b18ec76e401984aa0bac3f280190fe2028448d81b11f720b44328829d0e5e05341ef83b10fd63d64260859e80331f9412c8019059a03bc07b88590f7d00667ac80b701620bac3f281e9056a0b44739829d053e1cbc07780f700320dac025838105ce1fc407283e11006059c37b83e31e16298c49f86510892232c25a8637068611fc371872d11ca16b414589731655200e086825910b209ca3f2c2eb0e311ebe159863d1e151e9e27a9061070500860ec80208eef0e6c23f839e80c7018c09e476f9602287454f8afd14a646f45434713a2aa281a22ec45d1f611ba6536895b026224f2213c7af084d1ac6278839c8bf317e4759460d80ca083a185d089061613f43df40c7942227a44fd8a171312031c50c459f952626f425a8eb88aff37d46fd84311bdd155e0f28065004d10ae28d83848707004454442e781320b9c818887886d745bc40342eb84aa0cb2174c24d0aa10b66321863b0fc90b4e788820e83eb1a343968f1722624442089c1c30226036a09acf830269053e106814f059a0b3c87783b0829f07d40a7909484a73abc2ae8221a3820cb20fac21d029e11fc081834b21de0cec14782f708de0ad406588590aba13d4192832d196e131c0ee815b0ca218f431d863f040e097417583ad046a383c108822105ba0e0429481c91f62201c1cf812b10d602ec1f38049022a0b4c21581f510061dbc1a186e10d7a08cc074838283eb25440fa887504a615fc6ce8d0d203203a438986b483eb1d2c37586ed1d021c3c20080e900d607d42ab42d3920222e41a086e30d1a1cb40a488e506f225ea12dc50d06d507be438897e829f23e412d85550aa60eb41c083b10b1a162c127820704ae161415a80cb08fe3d3c2db90ef065a048c4a8828f0ba21f442cf814f05d221140f7802522ee23920a7c41d05b2053a0f7c2b50b0a3d3c1968123051e167c85186570196154c2aa87d10ba216dc23786e905a623fc25784db029e06d420e881103de0f6c25383791095167e2db895112020ba420e8718880b0c944aa41ef92a2231c0f7425b91f22d5c61883ad0762093c10382570b0a3b344a890ef08fe0a3c3fe8405095e3d9c19680c30f4e231c12d44059862093c1d683b108fe1ff45ab8ecd04ae10147b3832d018620242cf4405856a095c2c5858d076211bc1d683810c1a11fc47f90ef16ae3b3410386b1024642cc20281d70eed10164818b0d0cb616bc1a48fef0dc218b43ad840492070de41888f2f161123fe45c86e9061a0d04371872d11ca0de4798897b164a18b47e148e5966225f48888b268c1b2d5c766895118620eb41d8824f040e095c2c290ef08fe0a3c3fe88ff0c1a3d9c19680c30f4e231a306c2b504ae0eb41c083b108fe240447f8c31049e1ff48778b571d9a16342c582070d623f545518f0119ae183434c88e48d630cec147847f12a216141748975083a130c196871885d3348417486b1128924065598ab5155a1ce432985ad141923fe5008a03124a23345048a0b0b7e04bc0e986532295231e2518dbb0a4a14e43a98e811f1e24743a2476f926e24d4457892f0b561dba45cc1d503ae22e2374ca39146e0de450043cd879a1ba22a7c0c30086153a08fc17d023d023604680e2912f185414f86aa903f207c102488b8bc23daa30dc4b1118d101630d8b0b12de2c1c2028aa48c37194c30d474d9bf237bc674874d1b2514ce327853300251dde47288b712021ddc481478b89960d8218bc78b062e39a419c859c906f356c6948c771982143c1e545b58a1e16d2414c2090761208e4b8897907fa22e2090d077112e04822cfc1230f4e1c5c2cf47a782460bba3ccc83f20ba39a23c5cf9b107d159631d856484d71074135477f8592208a180c30113e11cc633088fe8a9b195c8ed409b8a9a026a33bc1e90e6119160f387a689270b242494163802a058a0d5c33503550c1e5e283068acf07a43cc45658c8a20a2135c10f04d50e3e2b285670d450dc633b8d0482af21644a1410382ae3abc1b88519071e055c12e877f040e135c2ac906102051dfe858812309aa135c31e863b20c206d40db90d705e624ec181877e86e3055c1b846c1824620fa33bc22f1b79) (q (ReplayFast.packedGroup 6 0xd2c00c858504ba08d474786b51d021bfc33f86f30ea61dac5ad8de10822378a040c0410101047e08f803b006637847f98ce68103016c1d18080823f047c67380190849047e6f680011b22149400c850f023e14e43b887531bc23a44020820d1ba20a0c69d83df09f202046f483a3074e378c2288dea823f16141068dd1023e37942a481291bc214641eb855a825300046c88ded0a4a143c3c191a70dd61bb41178e810eaa369c76a85510576421208fcded041a37440008d910a4a143c08f8de10f061bac3768e910eaa41c476a872b095a378a08fcded0b0a146408f9021045e41846d3411f800236443538e9120e23fec6f140ed8a323f3a00cc0ed1bda00646f180011b220154072850f17e603c407a80f919ce08346e88e6905060d9c69d9071007e3ebc74a811f1bca06547bc8da70b9e027423d40ed9bda00646f180011b22015407285250a1e3244076802f00de1d8488e867b0d02161c74087591f1e1acc09882bb025100662628de108ee01040238018898b03940008d91098a46b464844c59bda00046c885250a1e03d467387830dda1d541068ed51ba21784256c2c7057637ac1d2893d123e0ab200ccd3b17e60a0c00c8dd088ef11dc0768deb0742472223bc5191ff503b607280011b2237b4292850f17e63244017805100de1a043ac853b0e56176c0768dd088af03a48d64425841a3744734828321b634ea10dcf951b4d00066f680010476369c11a850f041232441038dd1049609340fe847719ce115c117905f0d4e1aa435c87550436138c29d85db08490ace2878053056500060008d3b040e0a0c6e8400188ee339c000822f1b4e18848114147864241da000c2091922081c6e8847719ce051c6f690c50d5a1bcc33f91070001051e23b8ce7041203a464840019bc612b46f58147000112b66f6850f0f060bfc78883a11bc1122e080871888ef11dc1038e6888ef081c6e88469050634ea234c19117e6040222bc087010a37943488da681b303641f18f5888970f742ae442581d2191a1efcdd1002e002c5f98e69050634ec3bc811f0f650dee078868e824b0a0c13b8281056a13cc27784ed07be0dec2128eb31cd22fcc69d8eff007e112c092803f003a3a540838469069a172c49d43df89de08bc22b83df1aba2ed466482090a3200f407a88a301b212f428090cd0d0609bc13884491b0e35dc6bf8c59122a122c2aa8ebd06422abc4d544579cd234ec67380f521b5112e15a84251d6634ec01f808104aa0ada212c4ef07be357410482dd114609ba1efc10509de15e4138437b9b4e34b410488a312a50d9e29287011d2219e43a981fb05760a6a0d1c64f05fa3d6c0d142c5858a20e441d41ff83fe097219fc25d06630904107430b88ba0722055c0330156417a0f6ca0f119e0ff450a41ad835a039c0ba40a5814a07b217dcd9904fe363a169cff505a506ce1178db082870d9c3df40fd86160cfa044c1511d6901b62bb916080d71c1c47140099222262400482fb028619d433483370fbd00264c4898708960cc44c882fb0b4e0dac4cb8477117a00241ae865713310026198899105f6169c4c3836b132e12141ef80090896075409786e30d1a1cb478b845700d20e041d74009889610944c1833113220bec2d3836b132e11dc45e80cd03aa0cd409784cd0f8218a431985c30b8a0d7437186e50dbe1a340d986bf0eba08dc044837b03aa04bc3db8f1701fa01ac03680091f1d112e198899105f6169c1b58997056a22ac2e682db13110dae0ea84750b7e0b247f742fb85f622f40e983311322112c4cb898f0efe261c12b836b13290bee2258997131e0cc417d4477a20a2622225c44b131e0cc44c882cf130e1fc427f444b931212142fd44278bee171c2e48464884b0cc44c8824b130e1fc427f898e87f311cc6a343df866226441bdc473131d0cc61988997028612042e5866122c60a640dd859b201617d2198c331132a19944c4847f1f7222f40e98eaf09aa261c32d82c906921b843ad898b0982263c4cc89930b56477219fc47f071613ec3a883f886630cfc4c285c10662261c164886d0dc61da44cc87ab131d0cfe1988987059221b43718725131211fc8dd8ea3131a10241fe88bd03622664257898f08ee4682198c75f1311050e0a18988860b12b426441438c7e2444182898f028622f47dc847f05f70cc44c8414382860dec4ca4143931e262c1ef84c1132624441ef84af060a15dc4c1833505f6263426785631332194c2d586070286261c0f19123132216fc20590628287266412c88bd03a60cfc16487f102850f7e18289110c7e3afc26a898708fe1dfc4c84305922219244cb83df090a2f841828675095e169c4c389991f2e181c4c984c113150f7e4ca8997220a22f41bdc2fb07fa263217dc30b122215d44ca899105f6265c1bd88bd131e0cc63bf833086f7074c1b542fb8aea160417d430b87160c2a1b5c65922e6263a198c255130d0c2e31f864908fe236a17dd1050cea097203ac54900e90be634a803485d721446a642e78662033430f409787e60fe40e18096856700bc336429d958623ac1fe8aba822706fc089421d95b204e656483fd11dd029622584271a19018e3a28231103100d67ac80ed059a095400c825901ca04e4126806302d602e4413882501a6415c1ec84c51f2621642d087f71dd20be44a881ef14e6) (ReplayFast.packedGroup 6 0x3b4c20641258afa0fcc1ca84ab090d01be3c883e3136100b60d289f8803300f407a84bc800f00646b58125005a01bc003402d803235ac28a8c7f005a353485586eb107e09dc749800103f2332407484571ef2348c69681fb84761c6a0fcc12501b2361c2ae83db1aee07e478482dd1a5a1cfc2d18d7e83f3475c3c08d2d0e7e35fa016cc7f03f6362200cc01903f231fa00cc12500320a4c6bb40199b1200b486286ad0d0a00647f98451199100b66c480191fe633240348125045e08c46968d5d0a9608ec893802c8543021c01580e9070e43aa0fdc207003104960928c7f1b12006412782571b12081c28781fb1ae20a8480042e99ece0cb2150cd4d176a20fc13b82a1064a00043e782a708cd07ee6c4812518fe07ec66485851ffe1d4c748901b07ce0fa423b41fb9b12049463f84ad0031049609281f91ad504962c282eb1b11001e2ae90ab0dea1a1c00380e501ea33240bc8d2d024a0ba46bb40078aba001c09281fb1aed001e85586eb1d220f6c6bb8367000e35c2256cd89095a08bc1188d2d1aba081c11d8d4d0e3611ea256c50f20be1ab434286f30f0635ac256844f87ae113a256cd7708a3082438680e918fd113e28c9004824b33240378d890412348c106844f1a9a01546b881f91ad61fcc8d38585045e34b42a584f50ab204941ce444f80b6113c6b841fb83f235ac0fd91a685d71fcc17541fb87b6332411782311a5a357476c82dd000209dc0fd444f83f235ac85586eb1d023a448d383671aee0f6c664822f1a5a02742a89023046a3c7a1b3d07105d7082469141f999c201be0fc8d6b074e0e8c6c28d7105d61d4c7488e81041a08246a68d230cfa1144293844f00de35fa175cd8903f235ac1d18d710a460e9c6c2850f0a7617840fdc20d1a9907e6104836900fe053c6a68d2303f633241758d8503f235dc8d3822f107e09dc696902f00010bae6c485251a9a0a4601d888a83f73624691852500fa0da403f814f1a9a00ec25e8d7703f2222c6c241f99a46362403f814f1a9a0e946b8805580aa0d9c838406f883a0a440004019805e348c292850f00a207ec66480e90ec246ac338806f0b0a34b4118867b0a96357474081f9046a449c00c41fb9a4607ec7f98d6a83f71494028888308ae07ec0fc8cc9051e08d48d383ab0e6635342ed82d105d63e541168d2c85430a841528d4d08f709dc00044778e0635da234c0e921e502fe45d80bf00ae01643c6445581d2206a21fcdc5045e3462218c19509911096829809107c910460df81b903350eee759856711450e1e7498e9100a60fa41dd838687bf155422a8464855b3bec15643718cbe1f8a1a2c345157238521a2c3451c1610c470043459cea10b46fe4305a27246fc6fd42ff8dd6162437641738c8205ca176c6410376048c0c984da8577064c444429f9fe6053a10dcf4f0c05085e2ed829a83d33a2c80c41df82b61684176409b87e6026c1fa41cb8476083a0c6cc9d04fe322a0c5c80b110d050e2ce814282f300cc1178ba8828f18f414f83cc82830f8c09ac78516ae151476681298a2e1fb417e40a5825202945ab866509ba06ec8ce8eaf04b2132424d8abd026a18c43f78731049e1f6400b89ef2306083a09acfdd0282145c2f48134828321dc3778ee5065a10fa052c2590cca467444484dd036a05047ee8ed1014a2af20a0cc3116ae032c28b8073060904d60658597093620ba098ca9b152a05e44d641299d5e19948ce887704b23b4426e81cb095e45340948af112be2b6c54c89c30a9a04640bb412990ee12bc4dc8957157a210454740f98c060634061403f934e40fa002c005007e081c6c640059b5a00141418d2a800b00146d640f185fe3c42002c0051b7e011c13b90491b49001607c80f11912336428a80e521aa23a400284bb02d6045c0918d2a81f303dc077803f1b1a03e46958283040e36b207ccbd5026903c601f82091b1900fe01f820d025100fe6d682851b8604a45ea8283050209dc69580f501e203e47d78db51b4a00fc74a89f503d24664407862a825332246e0802f00a20394292850f00de19ec3408e810eb2406429d828f0bb60aec6d6825505a1047e292850f005e014429d875704ba19fc33940fb8a2e3bcc8b085ef212900b67c98f33000209dc13e802d04ba051c175401980320dc4682906108ae14640f7401983e201a4000801904ee00b434a80350f5100b62a5913b01f607640ef832c803309741a5820e800300046c88ded0a1e047c648802f00a2006467380e908ae19c43b08de1045e16146d3851920c100660168d3b1bda00046c88525023e324428784691bb600642c2853921e21d6411a86af218a08b410d40199bda047c648802d1a7600046c8802f08d2376c02180510032143c0948235068a08b46d391d71dd6434c7368cb6825300b469d801917e60974080804583263afa016cded00023644292811f1922006428781150506374438c834b008a085c33d86811d021d6480e802d0a7101160008d91023e32446f6850f0a4a046c09485390eae1bcc3b58de1210237b40008d91023e324408d850f0a4a04a429c87570de61dac6f080450506374408a871906961d4c7408f8f051e0b4400c90f1046a097474881411bd62fcc1d089471bc6062c83883d71bc904a608f8c91028237ac0008d911bda046c01780510a1e0a0c6e881150e32))) (q (ReplayFast.packedGroup 6 0x353c3b88a810b0a145c812404f90ca469c2f08d4f074e355a026c015041a31da01ccd5b002a31dc0088cc10066143c7b18d4f06de3d54376820921ee1d5410b8d1c8023014400a8c771ab600f400c80f500220f8c255820d1a7a02fc01c83a3074a353c6ab803b11161494025c2091a3900e6104831e8023005463b80191aa6356c287803907c2353c01d836f0dd63a047498011009634a41de843b12e60f9c1f48d5100b60e6c81e820d0a3a116469e888b1aad012e00a8c7701ea356c8438f951a3a08d445d804b1d1d004601c83e11ab6005463b850f1a9e00ec1b786ed0eaa1bac7498e81003200f40a48d3d150209dc28b8d310b3200448438f950c8a347411a851d209e0a6a008cd53002234a41de843b091225cc1f487811d4e35441c983910dae0e0a01cc01518ee03d400c803d1ab6300c25590cf0412083468e831f1a7a149404083a51a9e0a446ab4015807233047f980691ab6353c00a820702da347200ac0511a9e00c46ad850d007233040348b97002234f41b786eb0dda083c7498755234e421c00a8a8104ee34a486a88e90a2e34c4027804d00a604fc16381450b3235440a0873309be14c46ac85210a3e1614039842905b2354c2a28667077a159c328848e80730284034883700ea001c01c851902de354c1508d5120c2128401580a10b0a16342c583ff08aa3bec11d8531040e05ce1dd900082df227c149407581d2356c01c85190a1e00ac0508069106e01d46a88edf054216141498d5280eb356c03a8d1d0ec202662c2906080eb152c00890230a621d8c04c84290f920bc201ccd5b0a1e028403480111a9e03a422b90d51a3a20dc025823b2046152c03a401598ee005468e83ab02da34f200ac011007233041178d29204608ec2a5801500eb00741038f331a7a20fc13b851706ce34c201cd0ab01ca1bb43aa86eb1d26145401c8369210e34a40b784df0ee63ffc28e8d5100ca01d41f183db1ab2354c39f843b1aaa0f9c4e983b1073501d602890871a52030c62c817307ce10ec6a985490dee01d41f6903b0b1a429c3c2871882e701942ed839b029e34f4163856106aa25aa0b7cd2901ca161403a8d5307fa10ea03ac4bd07b61bdc007861900ea40ec44a416d98ee42ec01c86ed0eaa1bac7498e810a1a14943a39019203a46b414782351ff23d541fe80e919820f6c7ca8d53087634a20a4c14f00fe0eb40a78f591a9e053c03f8c7703b234a407291ad2156347437586f51d261a1c0bc8cc107c60f6c6ac8d530e7e10ec6aa83e713a6082a01ac051006900960b582c3022e05dc012411f95920ff456c40ab91222872038c07114ce250415f873880e322b44bd405f8222155a028c1c703e20144107821500a2192c32085fd00be0ce419d8337050d017e0b98051050208540e381f1098e3d8c107405180be01445dd8215050210ac7ed8b4104fa2d1a02fc21500a2146c1408339067a1c2c83f800d00be088c0388b6f1fc608b436340719fc610ba02fc281042a014402f851b20fe2eec21583390376070419b80ab033601c40048b69175a05bc1918b9881570f7410a4071842a146c140907f00e2431435686850a1e00bc19c833d04fa2fbc5b9816d177202ac5e48b4917d901c610a828108562ec413e8bf080a30144038820d16c901c61768281042a3fa48408bdf07962e2a028c2ed00a208345b08281042a3fa4840807117ba3de45c340718502085484080e9170d0146106805100e20a2c5a04071972a23f2028c32708de0bb419d8337051609fc1448fdf066e071c02885250b6a00bc15a828106720cf40f4853b023e1d5c2c2867f0ec243c403881d3025a0524345868d0d9e1b4c3718297068218b416b8a7c864f0cec19b846d05a10bb62879006850f0c9c49d830317ed0a063208215037613741d38281038e07c410742818c8206ec26e833b066e43ba10ac339066e0c941408447042a115c0e342819fd20a0410a84d9050e203401d90210d5a1bcc2678b9305da2dd2143cfe90502136410a820d00762d2c5a2822d20421ab4379828705da133c59e428796960a1c5a044d996c20834603428189b20a0460e44d989b2039410a8447038e14947eb85850ee1136622384d909c60cec19b88a689c70ad40e381f106760cdc107807f11491366050842e899f14343c14447a02a0bb45c9442f84621b1a1fac28b04fe32fc4a98ce2834b036c1fa402d805a0694223842f1cb511566608d5b08aa3472259c8b3119212cc48744c5859a20ac3d042a180a60a82044c4b3011112ee19c87e0895b0bb42a7414d83c205320a3c649028d12ae0ec90d28943152c77f41d984b207620b1c00d02c5057e2a2815e8047008c282449389421f620e2c1c50f8511de27e8a3288a30bb43f4410185da0402212d1a719d50e561cb8f82870f196432a8af0834306841c38007085e344a1c3c42d088e3312113c42d18f5019e0ff806683b309342a5913b1f2a076484c91950a96089c0068255041a0cb426c43679cde10a4101827083b309341b38f9503b2152c0f3855d1f263fa489d800d002a468c382850686cf0d9c03f91c9070e15747c984c71f3e10921c3c4c30c450d9e0068f9285c7152c7f482e285d728a44968a0113c228dc2498a30824b13ac2be83f3041a049429684f70cc216ec2fb41f98516392a092c57d1d8a0fdc35b81b9024a) (q (ReplayFast.packedGroup 6 0x4b446189b90036272423989cb01fa0ff44e3401b856a01644d789190036046c4e440a7939e26e4242891900b226bc33084830c62272c4d082bd12322724091811b07f101d64e789c90b5601d202cc6751371015e02b8059031100160728005014d009e05d80b3004d10be8f982f1103e083a213c05d0119009e0278026838f032c19280bf217d03ce867803d1176439c07981c682830a0c0a04223847e085c00e822306710b9e107824f103d088e11e822282b300340ac423f847e45e2001c00305cd06ae00181aa879f000c36842ff80061a82151c0030c71063e29282fe81f30cb43f880f9136e26d207cc32d0fe21c5a04bc0f9012e2f8207cc54905460e9404b885f0cca47bc07c83ce812f14f42c582a3084e0e940c790b3012d109e213818f1da5109e757832c85470964227814f0a92157c6188b570f0a0eb41d8820f00ca095c1b8813d093e0a8c147849d1d920b8426481950ac209fa151c20f08be1ed42ec83ef0546134c0bb4371849e0dc209ec25705d103e675f90b309aa11fc4108328812f025c81f40c18542162c32f825901f203040e4813d084e0b341388f4f122904f60e48c59027a086e16683cc827b17dc2e6827081f3093c32f8259040e1f8c213860281830964217821b085e030421b878f059a093c12c8f4f18b218947b3813d01f110be12b832d085d030612c858b087a030444480c307b60fdc0dc8f34887b002c06f84bd07ed030632f8cb7086e30c412c858b01fe0304021878f059a093c7ca82570fda13bc20286150dee15c221bc259051e171c2e48465018610dc2fd820f1806121486744378bd621720a1c1430e310ede2a484bd07b610da154c2892129066e261815d03ba066a151c2a90546083a1a4c66122a10016042808700090cee7d4833a86670fa42364299a272001a119c1951d8506b60d68a4d056a24e4119829914960af41998a44853319d411941ad835a292c1198675149906b652681f511b224e40e9834906821b9436e8233090a0edc4ce81ad00520a6452984c1081229644d18a5e835b07d446c893903a60d241a086e50d2e1b7c19781ac876f08cc10c8a52835b24e452b812f099a08cc24281f511b2074c42e8029133a12bc0d6866f02a229642608a5286930edc4f04233891610f411981f511b2075c52e865b091e122c52683490dc61da4396868d1272161452a80fd14ae11d41b591110bca3c5c2858e8d203508ce00181f5149a122c4f083b711b2075c52e865b091e0d2437086bd0dbe24e419780cf14a63d3c4ce8a5f01461254284823317c22964108847f1042295c523812f22cd123e2458a5d12720b2421e448b891607d412e448b94b624e42458a5514a619a452e909f196e297c52c87db1339122e0fa83fd11b110f612b8a4a876f0c5452f41f5849a07d48828a4c83eb096452d8a5d149a10f429b853514a62784247825914b6197449c81d505920d24371881301ca078452f8315092a3c2c26b863f08de11fc52b84cd03ea122c1d08569076e295224ac4af09823cbc52c448b83aa0b241a486e30e5a1a3436f832f08ea16fc1b5812f1e2e444435285a90f6e014c30285fe887b293449c848f14ba0b2412c8a5b0cba07541a486e30ed21794245856914be096452d848f087a2782249d0751659123e12a824d1495122e24580fd049a2952245c24d14ad11b680d80532105119e065825d092a41ca222c24304b900b6222802d2362001a160c415058222c213fc27f000e117613e800084ff09fc2f144558f520a2c223cd27045e32fa1fac3f519e9089e7658007044e31f2222c02d13f2001c2168d78824b04947fa897680a30144262444380a227d207cc05101f1068e02881a286f701441bd413580a204d2217c051091509b6028826c812f014404b442b80a2286a214c0510d61050e028814287db014422e43bb80a22602090c05102410eae0288532872701442a0422980a208a20ccc05103310626028818886e701444ba436f80a21e4a13ac05104e90d9e028849286c30144489435580a20dca19ec0510fb10cee02888788673014488542d980a20b6219bc0511d790c9e02887c4864701442d9431f80a21f7a185c0510f0d0bf602887d285e301443d042ed80a2399a16bc0510f390afe028872e854301442c9429780a214a2148c05109e10a3e02884668513014417e428780a22412140c0510e09099e02891e4842f0144853421580a2166a105c05123c107a602891ec839301442ce41c780a21e220e0c0511d2906ee028864e82ef01440e4416fa2fe28820b6c8ef1422028c4de414980a20c2a00ac4450029051613b82831a7105061428006825304a450a413f8386237a094c0a3138103ee0288c0901c61c1205fc6430c250286051831921c1026e028903902520d8203ac1230b6e046c003405582d6045c4398964809f003c133883c809b014407d404ba0023a8c77d40399f42154404d40158886001a008c0111982013c00a8d4f0292012c8d3822f009a20fa00ac01518ee013c01c8d5b07460f5c6a88d53041a082469e80551a39013e00a8c7719c2013c025cd4f002a31dc0088cc10066356c2c287470095013e00a8c77009e083469e404f9a9e004466091a7045e2a04026d0991a5100e60268d3d0072356c00a8c77009a34f40088cc10066082403e8d1d0a4a013c1178d291ffa) (ReplayFast.packedGroup 6 0x42ac37a86871c2200ac64d84e502f236bc1048d9501321fca042ce110056326c07280f519e2143c0ec8daf045e021413d876d1bfd00be8e08ea080573844036802f19e203a401580690456365428782911b5e1a440e581d91c0e233c19988151c0a1c6c1724291879633c2017c06904563654272850f052242046ff802f210e36bc85d86eb0dea1bb47488e930d021d545ad8e0523d20f9c21d90091c0d0a467f983b084f7384407281d91b5e3fcc8d58cf084b712042f64249a23e091e0918010846304147cc4221852646bc1f942178d3a129a087c10f2285079e0dd82e1042d06d60ee833a8287050c41f40dd85160042062c0e911d5027e01a820e80e70a1423d406d81ba20a403680c51da601f410681dd0b16199404f80cb00e615542a9873d064610d2039c06d018a3b4c0f1823100f201f406e83a9041a07740dc81b50cca2f8404f843516ae30c444485850196145c03982d7204e0e0c1ff87ad06060e7c3a688a307a10376062806d236e2f82062c06d0462027c06e8ec3041201e403e825d04420ea4062855d09ea0f6435b839f0e62079a062c231019613548e690b10c7e040c062823f8aba13d442c8856844308c4036809f236e47340f3d09502050376106806c813f0e8c03691b707463abc04f855d1da60774194809703720ffc2c5866518620ea480b84c906da118c355409f9d5e0882036c3af15160ec40368be107ba3b4c0dc866505ae093c22783ff03ce083c1d78eaf15160ec40368be107ba3b4c0dc866505ae113c1ff852d013e1eb41cf85d705a1027e53c83b080db3abc118825d00da08c41498eaf04ba1adc06580dd047e112c26a84d721623fcc31e863b036a06e42ae906109ea0ca436c809f06ea092417a85a31065037611882931d5e097435b855d20c213d442c909501ba1cc4124423f84620a4c35b80cb020619843f3862510b60a442a58248846301fc1d881b107ba3d620f3cefb08c6012a019c0330fe903ce2c5858d029e0f5c1ee8519019603cc25280dc81e7081c2c5858d029e154c28c80cb03ce0cb407941e786aa08542e940f38fe2081c106858b0b1a053c1f083d707ba146407981e71b7238a46808a652355079e06891cd17c229ac191846f048e11fc34c842d05d503ce0a7858507c20f5c1ee880900c636ec25180d101d2143c292906f14d6037467d8cd50ea60d7c2c7906681bb053c1ee80230b162f841d085530b1a146406580dd0c86081c1ef40dd9d7e032c3e890ee81a322cc25984b70c35008e0a783dd1d7e47341f083750a32032c42c9061212a040c12e820708ce06e406e832d09b6141c31e802305a1031648a8ea1018900ee17083288033006465f803b07f10066068801918e903466a580e900d200ec69f8519041e143c079873b1a820f2c0688d27049e162c2c689dd1e6503ce2c280d18a1e00ec69f851907964184693403b807616146a580d1197e469c85586eb1d0203cc693822d1a7a21f406c827f047e1572079c01918ea3e548438235203a346a068c01918ea352c01d85850122115c6938d1b2046027484c80d11a8500ee00c803b197e03cc69390871a360d946a540f3807632fc8d3822d1a7a006406c8d491a9642ac37586f10dda1d243aa870f09be176c2db8007002a034413f85ad1a8608fc38186f707ce1224201840f097d00ee01d8d4a8123021428a822f079100ee00c8c750a1a101a00cc03b1a4e096c69f91a7045e08b465f8d3d01ea03cc00c82091a3500ee12d8d3f03ce07642a5803b1a7a469c41f827b0462145c6978cbf007a0244843884f1a36466400c89ee8077082468d825b1a7e076401d8d4b00321d1c2c2909904fe433c816425b8a32010412d8ce1074e0dfc1ee83e1197e08c469e83a397c2094a12dcce11a96143c12d905f1fe632fa12dc3a31a82352c28786a70d523a443aa8fff0b0a0a4c6a1820920e2346a00ccd4b007614948558773234e3dac37585851d223a0412d8d47074a350483890331a8608d400c8551088d096e2ed85df212a001a11fcd491d260f6c6a183bd0e7e12242d18d4481a3084c41f827f047e03a465f80d1086e349a068c0e9197e03646a483b3000e022c2a183e91a823fcc0688d3f0f721adc12d83c70dd60ff474987f307a61cfc68d8d4713a635121f4c4e107d213a437d40d18a86022c06c8d49000e144c7f98d3f0f72096c1e381ad0dd61bb41fe8e930eaa1fcc29c84df077a14842ee848d01a108fe10983b3000e144c41f827f047e0f9c35b871b1a4e022c2a183cb078e32fc1fccff31a7d08fe109802f066635040038513107e09fc1fc8cbf1ef2349c16e9069047e007410b8273087b163442c43f9907e09fc1fc843785ba475a1fcc83f01b235241098d271fe634fc3dc825b235a1bac68d8e9323d23bec39f83b108b2351215fc123000d0ab62d880068427050444d42118236047448b418988ca025a096ca2d12560b244ff40df83ae074c49240b59d660e7c29682ac815f065c0ca8432814f04bc88c4075830602d40578441057d006e00d89190bb601d44e8401b939e006c05389b8819b0fdc06f8570814f0964461824f13360334004902b03c626bc2428be1095e24640e989d10a9a0c5436f84c90d7e029c11b862f1e61029e0048211042626a402cc32d2075006e4e7801b220a26e200dc9cf1232273405382cd1342)))) (q (q (ReplayFast.packedGroup 6 0x48c0ee84c7053e055a0f3c06d090a040a0cdc327090d05b64fd8a191e5e284a0a7c9ad138a3cbc4df411982da08f2067c5f1064502ae28c8f028143016c214402598222bf40a78a1d157a095c0348a9f061a009457f8a75239a006c055819a804b2af46088afd04ae2a7c03482c3143a0c340a788fb03a60d04370875b0dc61da406780e9004a006c7b381af02322c02012c2c3061a074c1a086e50d2e1b8c34680a1004a11bc2578be0833712bc012414f81122af208cc4af08de3682067c1d51ea21b8c372868d0d12439457d912301fa0774579801b019e16f208bc0b5200103e60fb823681ef04540cd40ef83aa1d047a8405780ae3e1a064c4ed09fa152424b40b98112053a05bc9ef1f0e110c7d640b18a4a148c6cf409f8b562a72044c25500fe3d6412c8147212a045c7f983ad016202dc20b84f50192022404f82e7049a03bc07b86d481133d6412c8147212a045c7f981e7019202e4194830304da03e40448010822f096427a807f023208e47ac81e704b2051c84a88590192076428c8ef306ea095403f81170f3108e603f8f5904aa3c3c0f3825903b208e428c83751de6045c3d3423980fe096427a811883cf096427a8f5900fe0f741f1811982320eb20c5c57f031507363d48a9c823301fc17281e10fb9045e19690bf20922002064c07f006a09640264089858a29fa017ca23142a29040178a3f043219d48e680090e26281c2608089147900be5208933005e28ec0648a070cd23afc65b84af098228d40048a3d0232102c2d58722819300bc51d89330efe28d2044c657126607341a386e50dba1b8c396802f1476022451a402f926600bc51191c108fe2852017c02f0e260cb4124402f805e0024520831d06960922017c009022e290418e81e30cd23b0c19580c913da0ae401740c98bae04ec4518eb3009e07c412f81e705be158c121817713c6032411c87310d8628fc36582c705a9044e0248112807300e42ae83d91f42471201cc221029e0fcc187855d13ca0f8c78083f30c7e00e465b8141003200bc14587a8800309fc142800084430a4c11083dd13c90c3e187851922c10c3e0a785030205076e2c5803e833b3b0c0ed815d08f20a7c0ce40a79e2a3e347864089811218b4053429f90ce05ee1878191032605ec0c2829f0be6136a14fc333090e0a7c7e0855c86670964060829f090d0c5638482d0861f064c0c280430902412414081c301de12b47a78ebf0f4900ce68286991b32329c0198e2c860b14942da42ff992637cc6d48df907d237c20f5c1230e5200440f5830f061a00220f5c8cd063222fa016c1eb0f8e00b217cc2190245029e23980a6817f18ec05f404f803a013a10dc1c30435058e2db8304803f007c0b142e780b6183210dc1b707d908562c6858b042a107c10d833c84f30f3415381e68003001c000827904fd086e24d845b051d067e06582890f15057e0cf819d01fe29a2039c0730bcd052e35f884c80d301a4608896a80d3095c4a5815f12da096445b806912c6255c07e896702962592034c00d04b222dc06783e71296057c4b6865b12ae24a410d801b01460c4c778806907620eb423f8efb029e083a10dc259116e075c8598f6712ca25a44b784af062a16ac049415f92ae051e242806c801b00342ae858d0a32051c2af88630a8e0dfc005804105cd051e006855d0b1a14640a385e905ad051e006855d028e16342c5851920aa0dfc007821b0e3100360a3855d0b1a146412782f920aa0dfc0068f9305fe157c0af84770e310bfe2ae85190b1a162c19142f98b6e051c82a883e85d71fb4147422b944e08aa0a3c55d0a32409c17087ed051e0dfc0078041028e083a172c47f00d90b8628c87ed051e095c127852f0a321fb4813837f0016081415390be857f27f45128a1f143a1dfc4944147828e08aa15ec1dd098e3b6a14dc56b10a50a4665b81228417082c80541658cc20592131c1bd04c509ee32187cf06c20aba128c66903c63c0426d423d95ba2a4c4de86f915ad02b63eb82110e5202b456b89bd10fe2b7204ac23d0129017e451805f228908de05682be843f196c32c8a068127195c049879683ef290c86e41a587e6069408285a482f307747d4412185fe1b1411b40f38be23b32011c21f02f207dc0118f4f029e011c83b844f12ee04841278f9301e504863bc825106a20482117c20d075d08ae1a590be843f05e40a783a100d907de0bc9055029d05e612c855d04da01fc12c887d05f1026615e88dc8117048c00c8085842221a201ecae3005500be0568123003100ae0458e111b2a07dc04c8dff010a139485587f30dea0ff4357802b19e23aa40bc402b813237fc85586eb1d2600ac64d84e5007a0edc0178e07087636ba0fbc585013208ac6ff409989ca00ac64d804100da1c2a042ce11010a37fc28780990526381c7f98cf10e42026427280851bfe3fcc678822f02f341846d7409982f2381c2c2802b193602146ff84e5041202620bcc085089e37fa04ccd951ff61264702408b8056082464d4085810a38440158c9b09ca0264678803d076e381c0bc8daf045616142c3808b046a1032045d0ab0dd63a4c21d83eb1c22150c1de808b0dda1d5474086b90056326c3a1821f045a182c1048d95053614941e781f6845700ac64d8e110fe63b020bcc09919e200be0158c9b010a00f401790d28133) (q (ReplayFast.packedGroup 6 0x2c7b3800e8083051c2db400f8112051c00d800f001a0dd42db8434806b0c0c194874e801f002c00782571d0e0ba2007c00b00360dd402082e1041d002e28c80670e16003c0378fdd052621640058f0904e5002e033806f0b463f7428c91611de600a475f8095001600b408c400b89ea1464033870b00160a4c7ee8ebf04ba1adc1cd87c700de168c8b08ef3005241841be80952102006c01a83311f4607b408c81a1010203a43cf8099116900a684a8289005102562ae83dd09ea216428c8ef322c2019c84082930f8e1c2c005800f0129019e065855d06ea0f741f0810300da3afc0ee83a707420344857841100ce141a068d04900dd020611385d501020342081c55d07ba051c75f9095065a079a040c0e919e633b467783e919a501be00d8081000201bc43e408180de21f482b806f0a32006c7348ebf20c23bcc85f406f8b161634105801b0002096400683d707c2154c02380cb0a3201bc08186b70cc6069c8008081041d040e00d8e690a7a01bc12c801b1cd200040be818701020a5c1278117041d01be00d8e690002415c27c8259001a0f5c1f08047019614640d2853d030e093c03740fb80360a843c540f39182238c47b80a711e1038e0a0801b0c210376451841d05563b8a05cc085002102c616682b0815f0cb441f40ad8cba087c50440ab84663afa048c7950dc61da409340598112040a02ac2592021014e7ca88a8806b14647e7801b006a084a028d1e9041d00d600d80350462063201ac2311131008e08d82ac803b00740118979006a00cc15c8a770b9a0b6c56c4035803a00bc4eb831912f2092401182cf0659008e00e84930b6e048c3eb8006803b2cbc01a802312f22b6453a8b2d00a22c8c55882c90046195c48481d711260d7437186e70d1a1cb43b480ef21ca014c00e405188fe03f48e087ca806b14ac012402380460092019c1230fae0062011c255004600cc0178979156207540fa823513ae2cbc2a686df0da63ce454680350aa213047844035806607d401789d7165e2ac44bc81d50a9a1b7c3698f3900b22a32019c0231652275c558802f062625e40ea83fb165d008e5588089069225e40ea8b2f165a445c1bc401d8cae0cbc2f2911106d616fc2858fff0a4616a43a987551d221a8c085835b0ada0a8a00dc035003a006c010c58d04ae4674196401d8046083400d801d006a41b405c824f0b16163412b900300420144178832d064a089430a86251e9e0d5455e80af13e611f404888548043008c05c8487006a006c103858b0b1a095c168832507761cd200ec01b027a00d200dc03500363d3c00d820d006a008c05c824f040e162c2c682570b0a2d5c805895100660b4406091bf00aa00847c9801d079a02ac7384021a37e008405689b10cd605e420240ad83be3e14055c1ef08d20bea010c0210b4239c2019c03504ae008c05c82cd006611bc5638069151e20b45624055993e32943f98c80806700d40d7801b8246008c106801b00aa00d412785510156081c12b858505420bbc0194055806a09641ed80c2803700d401180b904ae21dc01a80230156162c2c680110036030418f803504b2008c05c80ab0022006c061858d14c62f8426d8333036e015422c8449042e12d202ac0350aaa154c06587f9040e162c2c682670ae5006e1f28055003502ae0558035004602e412b88768157083401a82591112081c2c282a10065008e150820d006a096405591f7015a008c058820704ae16143f88032819f2354457877f11a502c601a80ab0a7902b601a8259015647dc28c82070b16163412b820d0b0a3f741c28be1019e21dc196803381ba00ca055c03501563f747b340ab815a00d41ee8c310a321fb4813858d0b160b5c5ab80ab004602c411780f308fe0bc42ec8a2704561c62058c035074206ba056cf67006901be0ac80fa809b42648c6403580de0834026803480df013403740958432470465b8f13215e1044243863d083e0fdc326406f8aba01bc1ee8ebf0a32458483083e1012a02c405681e70aba01bc1ee8ebf065902c6037855d07ba025475f851922c241841f080b101c6087484f811881c701bc28c855d07ba3afc83083d50aba01bc1ee83e10a3241848b08095016226ec7be894e81633afc056c41120e5025628c8023070901be037855d0cd20a4405c806f0aba0b3c75f852b098202b414c406f80de0b4433080b90aba025484f8cb705f20cb43f880ad0021025603782d10aba025410c832c812b01bc16880b9012a1fc409180110422087204ac2190ab901be05c855d059a055c09d811f012a01bc89c8e1d1c5a08341038515194e36640c7874a812b0b3405c82f703d6047c23781570276175c2ae82b509ea2164192832d03ba131c7d49187027e10240bd8159082204546048f87020e3ba40718c711e1207f418a824506ce025412f8651043a07b489c843f01620a3436686cb0d921c9c371877b0ece11341a182611ed505ee19684c703ba0c941ed84511e120a6489c85a308b901be3f8830103ba0af47d4817b00dd07ae0ab80b9046e46fc0f5423782760c9419681dd155e3ea20f5c0b9059a44e470e8e2d041a081c12e8ca71b3208d4442411f82ae02e42ae8ea3023e427c2d191c104a6277a08fd1c104a61fc40f587eb023d055e16680b9090e094c16680b915c6121c44782cd01722b8c243855d0dfa) (ReplayFast.packedGroup 6 0x84009800f0b1616340188517001a0ea41758643034500c6009800f001a095c01d82e5028e009415f8013001e09640658031006a0824175807d00f2161400d8b571862157c81385d90a9203740b083450c2200fc15d8cd70e9900ee009800f04ae051c2b040358026003c010800d075900c600981470062095c00785608063004c0108519075a01e4127858d0b16003c12c80350062030c0468f6703ba423406c8142806300c400980210a320ea4172825709de162c007801b004a00ec01f90b300b60ca201fc419068a10c4308403b8026008428c83a9001e00c400d8025028e095c17283ad057e01f410484ef09da162c2c2874d0612016c20c834519ae18442698eff050100c601a8013004214641d68257041213bc275858b001e161400d8703006200fa01ac013004214641d68257041213bc275858b001e09642c2801b12ee015c0688031831242cc04b40138026006c01882a10bf500c6009858d17c209648ce888904ae21dc0188553014a3b441968cfe80630084009858d09ba006c5f081b7019600c401580a50aaa0714571403184ae1ef2009c25700a2004c12c8031219e3d3c7c8403180420f6c06085530036083c1df858d196e21dc3de832d05fd004e0288f4f007601442aa802100ca199412b824f006a47bc029806f004221dc12c80cb0b0a006c2c5828f0d560eac00983290412080c031803101d2233c47688c111ee235c29f88e0806300c467c40639926018c452406f806a00ec02883e50766093c029802123de095c43b806504b212e407990cf00de03a41968063234e327a037c877004215540658585051e31c403780810ee61dd428e8cf9017e0ca2040c32d1a0501be04c8cf6806b014412b887700ca096425783d9098202042c5828f0c02025401a8aeb1e622a5201ac25710ee09640408095029e01bc0108977049e19942aa80cb010605445698a5102ea00d4349814b0c6902560e781d71359020e300801b04ae096443b808100de20740108977049e1554065814f1e6204c40a88a9114922a6401a81ab0e621f2409580b10dd1020646088e311ee020c478406f90ee03ac0a780a302d9019602885530aaa032c3fc84cb090d00ee2c5858d00760724037403b8b16095c2c680510aaa0e1422780ed0042006c2328cb700ca190c2b9820300de08a401d887700220a0c17f40658b1a01442c585550aa6032c00d819f0335014600d825704b201440618ed1026a21dc1968ce9050a341202dc6651e12059c355836d09a6116c0a48215094209aa018d03b1246340c6378cf700621dd202bc0210aea00fc4bb40518cca00847d381db00a23d9c09a8b5703ba19947d3800d0042006c12b8977157a015c0bf8ee9032a0bb402d84e70afd016e3328fa70036095c0108371090e17e435d40578036095c12c800d00422af4028813516ae19947d3820900ae030462c8487083e17e440b4057803609640068abd026a2d5c3328fa703ba015c087841f02920cc4892405793e60314219405184b23d9c09a8b570cca3e9c006801b041e27bc02b841f01c62af2010c02100b614641d08fcf00a1016e1508081004209642c2801b00ca083c02d83a50b16163412b839b072e02541838c31196e22ec49d8099012f1fc43a640658102008429880650eed0146040801b00a102060408209004202041d285750036163404a80970136008402d83a50c3a0e7204dc78f090d025e00d858d1146025c01085750102025412c805b02e2190c00d809b041617da04dc01b063e0f3400040978042020412c83a513dd02561d281bb08be0282040c01b041e00840408f1108be14c423085750036093c2c68257012a0a3c7099001050e13bc2aa85190a2e026c04b832d0f9e03ea04bc83f0a6211841ab857504b209ec25691bf0f7a062a040c58d04ae020404b800f0fda145c00d832d0d8103ee7d38616812f006c12c80210aea003c1d0838b041e095c1278e1320020204321809b0fda145c5ab87b1012e0ffc0dc81c30c860abc07d87cf064903ee0af883f111a275407d889d057d025e0078b5701021fb428b801b041e093c04b83ef1cd21e647a181b48103006c107824f200215d47098257001e2d5c0dd82a70102145c07f80971cd103fe1ff81bf05ea42fc3cc4081803600841d0820f049e40042ba81bb054e384c007855f0a920ffc0df82f51eae10bc12b80cb0646020407f832d1cd103fe00d8fa706e603fc06c8193107d03fe0898195060203ee2b0818a81030084007855f0a920e347ab8080804301b401040d181fe432a010c01b0b1a008478880fb041e40f4068812481f7006c0108c3105a5008612780210036095c43d80fb1146040c08385550215041e07d810300b609647c381068217096400d8c4b17c20294867802b100a1052083c021003621ec2c6858b064620fa081c01b041d03ee00d824f0b1a162c010809513b2145c41f836f09a903461ec84d4813318ec65b832c801f154c2aa80cb01f616342c5831f04ae006c007820f00fa15bc04c85d1073212a40de81b70386034483b883e81a302cc0cc40998aaa154c2c5858d04ae032c07d831f0ade006c18b400f8aa6155406580fb0b1a162c18f800f04ae093c00d8209075a1f3404a85310ffa159c0e38e68801f0f7400740958a62006c2c5858d049e05ca040c7771e6a06e41ff400f8112))) (q (q (ReplayFast.packedGroup 6 0x1ef470a4015a2720034001800b00361ef4701802703ba0054604809902c6005c006801b1e02216419283450436025c7d44015800e005408d89610622007a013c01b10ee0cb46fd4005801a009c04f801b007e0014761852b04a200aa002c00d004e00d4032801708de0034002403f806a16da002c081000a20b41bc81d700a100d60068027013e086417c887d005702140018081000e16c40484027828e003442c900b004e157400580170036048c02c80f9065a11fc1a7834d1d7e00d403c84c10832038c04680a9058e1152013ca75001a2164805855d0016005c237801b00b201ac013800d011a02a401f852b105a00aa035c00d0aba005c237806b011a007423f852b07fa2c3c5538fcd162901ae0068859201601642ae800b002e006c013c47f0a56131c65b81dd064a18f431d815b005a24ec0278137004e3b8c0ac83b4805b1ee47728344802f005c0068eaf00b9005e1508017003601b40168e69015e0002016c06d0036083c12581fd0036083c0f882a10bf6005c35d8e691cd600040c6908f012603a40394017801a00b400b885904e100f60068858802f003442c802d04de005c01e82410672092c0868105001a006c0ee832d0f4e145c41f4017805a00f400b800d09ea081201ec01b00da020c107402d80da008400d86310b724704757801b0c6201ac0538eaf003618c4016839502221cdc7518f7b04d2107a016c01b083a00b401e40a79d5e006c31884d5233a01ae26083dd0246168c1328ea3007b0b1401e4039807202e48614035806a0002023c28b003100de023803f0056029c01b4005800a01aa005c0050015019e00280668173032c06440b7800a033a05ac00503cd02c6065823e815f001405b40ab800a15ea01cc005007102a60028822804f032c01340a5800a109a051c005058102860028444813f001414e409b800a2aa204cc0051f0d025e002833e812b00140ff4093800a054a048c00502710236002890a811300144684083800a27ba040c005129d01fe06580da80fb001448a407b800a228203cc005111101de065850680eb001462c406f800a471a032c00515a1018e00280bc80bf0014061405d800a097202dc0051199015e00288d480ab00144714053800a23da028c0051169012e00288ce808f0014462403f800a243201bc005120d00ae00288e6805323d4002c01b0009007e20d9044800b022412a801f0f7a001402a808a803f001412a81e1049a00dc330910503e6007c32185cd05fa060c018401f800a05340f081f3220a198412a824d006e17dc014801f0c3a022c0c181e88053079403a8030800b0954002824d006e46948ca8a7b00ba034c02580291f7218f4023846b075e2b8c3de802a805302240258037000a465402e824d005218f432184870bae207a014c037000a465402e804b1eb229ec12a824d04b200fc31d863f09a2076427a8205055e0144400802904621ef489c81cc80a3096442c81d9000a3c3c19682f30b721e6201fc037000a46948ca805d007e012c7ac8f0f03c2093412c8f0b090e13042fc84f503d1012e7ac8255220a0864018404783ca3bec8f49001009602d402f88290b460ddc0238ff1071202ba01fcefb23d20e443bb403b890a16da019c1d31291004609180b8800700bc577895d0066004400e831b00062a5c27f873115c1000e00e895d0236004401d800301560062001caef002200cc330803b03522a14304802f0636257415c8a6f04aa092c31888f3149e12040e98ae1025e000c0aa8fa715cd00ee0178aef063600742d889c1096e00ec34b877d06c500ee4e0895d003a0c7401d8255025223ca019c95d00660b1c5764033807e0044019403f95da25741638aed0022257488b8aef0056121c0288ec3152e0c4401f405192ba445c008802b090e2bbc576801d05ee00fc54b85b70156008a01fc1dd003a16ac4ae80110f2a07547f780910dbe1b843168a6f0d7e1d6c313813b114612c40f88ac315ce057484f8177159e3ac41208a4e802300fc00882f7003a0d2c54b805112ba13fc570825b158501468358010807f2bbc008834b12ba445c576882d152d004601f89c1003a25740088053152e2bbc011829f03aa00742d8831100a1014e00e895d02362bbc167825511e6074c00e8aed10860b2c537401192ba004454b82cf0b6d004600e811b007e270402b8011053e014a02bc31115dd014e0ea85a7007e2704028c01d1eba2b9c57784b1012500fe01f8319005d00fe00e811d02d6091a01dc4b7225500de002820e803f00143e682b6800b083403f80051eb20d2412a8030800b3d6403f82550f7a001412c84f510b2007c864802b03623ee457184c113cd007e07a800500fe096427a90c9082e076423782550f7a01dc03d801f098e1304243841310ee17e410080c706f61c74405401f84b200ec20b807f047e076412a87bd003e285c50c809f1421007e03f91390f51001612c80f51eb2007c20b8004803f01fc06b82550f7a0f140ec801f02c5001603f80d703c203d412682550f7a0f9c01d80e508723d840e080371eb2427c20087150e1e1a1c376803f13f6109450c8ba9000a284c6d880a90766029a01fc03f1eee1fea01fccf303b206ca01dc25901da112c0d8403585ba088a018c123237e02141968010804300342ae4013801a430a007c3350241002e005800d8196) (ReplayFast.packedGroup 5 0x1ea2021c23b03f600de761805080670a8400040278542081c013883f008a082402c8055020220fc0c281c1006d009e1048207004e015402c803303220cdc0008109006f008405d80b3108d00ce19680278026092c0498027014a00cc1f8832b032e2792019c207008a0d3c0198095196e01d2019c207008a00041a7807d04f1009e103804500020d341a780930496009c0bb82a500c209d2013c207008a00041a683390126023c0c0816908a6017a009c0210026006c1ed83d9089e009c75f883f00aa0824024832d03ba01da009c021002a0f1400980450086018c028820700aa211c0ee820906620702009c015000603f401083c307821a441d9801b00e600f41ec844f028e01b4019801300aa0174210803100f20fbc1858071001e1fec1a2804d01d200da038c0a303a2020c03884b70f75005600182e5002902561a78279000101160228100812702441908f5300bd024600d8ec2811b16dc07c408b8b7e11c48a940898cea000a043c2511d85021651880351259020e3cd88350db5020603c806c80f704b41fe807a80f30e94019800480e70f6475f406f83f235a2014c3fd14590036006802880d7003405a4067801a02aa017c00d005d019600680a080bb003404d4059801a025a02ac00d0129014e006808880a3003402e404d86d2003475f805d009a009c67a404d99a608b467485a700e611540028105110216040fe8279087a0fd2007c00f0016325200ec27d0031003e001804d05423274288800d06d20d64036802105ca02d426983d907c6130401e90ab192e31b420c86eb0dda021c64c894d1d261c3c2c8801d071e00141f386b708760ee420081ad190a124407580e7001e04ac171404d854200340028003004202d475f803d064a0cb40ee8cbd00ba00a404b81cb09761ffa01fc6530b7e03548ee40298b0203840fe8fa30d6e01bc04e81331092072a00fc029003d00e62c280ac806b0b240774033801a00e2018c00d00b10046008806c8057130c0ce4029801a0b62013c00d0161007e00b800d0551005600680671541004600683a10441000e002800d0036000c7618ebf004213d442c84c707b2402c008913904a2021400340118a060332001c0030a2e003400d80150cc21c44823900b196e165443b808b00220adc131804c802b16dc001c003002a2a4c00d89590586022a00ac003002e0054549846f003e014c014882d00a1007e56e81d708de0de456d40038062000c00ac005002e003400d82190cc212040ee88611f4e140c0b2839313ed000e00a9139001a000c1c3800500362a6c02a8033151e427c54a84b123ba1df434b801f10ee3b1c4d6401f898e)) (q (ReplayFast.packedGroup 4 0xe04080028013051443740078026001c034866901123abc2298cb708fe0d4c19a802f126e24c449a8009125e196414d4007800e0044490400780a202240d685b702363abc00a8023000e16bc530401380263aba00ac00302460054006852b00a100560348123002a000c0088115001a11fc24281f700a2019c0158ebf095e289450f816f00490056001808700a20036008800d00a60034008802f0042121423f846f002a092c03d4015805e092c01c808d004e00a4492805b1416280c06f85ab002a2f8c07b8a048053009c01780b708461b8c1fe8769145e022c5154027805e00a402b400d8036004423f8485004e3e841c086b7049600c400683a1008200f41ec802c806328040428a36804300ec010400d856a003420a4021804212140184027890a092c23f8011057d0086125832d00423fcc2428011032e064441885b700361ee2010cff3090a11fc03c8011146e28c4500892d1f7e00d200ac5ab007d004e048834b000a01e41074011800601b403c801b041e0016009800500a21adc00a40058496081c76181e30cd200f401080330b4e009c10480430002000c002842b21da32dc00882a5054e05dc1958049009e01fa021c207010d00ce10380330006009c0098021008201ac0058f0107c900ce00180330086009c02080070506) (ReplayFast.packedGroup 3 0x6c004801b0006083c000824b0016005c002800d002a0074003800f0506469c699400f803a003400c80111b91001e007801d000a003400382b301e20082004c013001a0022000c0130036000c107800d0002019400f400f803a0034001800f050631ca00ec277003900860068d350506372a008c11b17c90036005801b0022097c001820f000a07f40f8824b004200344144021805e012c4f489fb124e22942118fcb0529004600d80370022004e00a80168023419401080130696008c0088207004a0c1403740259b3a0a2c68f4023800631e41458cae8027004c010c011234d004e0a080470e3d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24583 : (runProg 6 (evenMask 217) (s24583,get4 s24583 0) p24583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4294 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),(R (R Z5366 u86 86) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z6471,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3124,Z7648,Z3124,Z3124⟩⟩,⟨⟨(R Z189 u76 76),(R Z4622 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5656 u106 106),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u112 Z2274 112),Z6768,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3359⟩,⟨⟨(R u65 Z434 65),(R Z4874 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1505 26),(R (R (R Z5801 u38 38) u106 106) u126 126),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2536 113),Z6988,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3651⟩,⟨⟨Z705,(R (R Z5056 u76 76) u126 126),Z705,Z705⟩,⟨Z1765,Z6079,Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z7163,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4432 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,(R (R Z5385 u38 38) u86 86),Z1063,Z1063⟩,⟨Z2135,Z6535,Z2135,Z2135⟩,⟨(R Z3201 u54 54),Z7707,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z247,(R Z4692 u126 126),Z247,Z247⟩,⟨Z1375,(R Z5719 u38 38),Z1375,Z1375⟩,⟨Z2338,Z6833,Z2338,Z2338⟩,Z3464⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4937 u76 76) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1529,(R Z5838 u106 106),Z1529,Z1529⟩,⟨(R u49 Z2596 49),Z7062,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3707⟩,⟨⟨Z722,(R Z5118 u38 38),Z722,Z722⟩,⟨Z1846,Z6138,Z1846,Z1846⟩,⟨(R u113 Z2956 113),Z7387,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4512 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1161 88),(R (R Z5416 u86 86) u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2152,Z6598,Z2152,Z2152⟩,⟨(R u127 Z3252 127),Z7758,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4758 u36 36),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1404,(R (R Z5756 u36 36) u38 38),Z1404,Z1404⟩,⟨(R u112 Z2376 112),Z6890,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3538⟩,⟨⟨Z580,(R (R Z4984 u76 76) u106 106),Z580,Z580⟩,⟨(R Z1627 u24 24),Z5958,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,Z7109,Z2700,Z2700⟩,Z3738⟩,⟨⟨(R u79 Z749 79),(R Z5154 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,Z6271,Z1899,Z1899⟩,⟨(R u63 Z3025 63),(R Z7465 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4560 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1236 26),(R Z5508 u126 126),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2224,Z6687,Z2224,Z2224⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7845,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4839 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1480,(R Z5776 u36 36),Z1480,Z1480⟩,⟨(R u49 Z2510 49),Z6945,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3615⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5020 u36 36) u76 76) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6018 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z7129,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,Z3832⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5320 u86 86) u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u118 Z1969 118),Z6347,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3091,Z7596,Z3091,Z3091⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4326,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5371 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2083,Z6490,Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z7673,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4644,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5674 u38 38),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,Z3397⟩,⟨⟨(R u65 Z446 65),(R Z4886 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,(R Z5809 u38 38),Z1509,Z1509⟩,⟨Z2541,Z6996,Z2541,Z2541⟩,Z3666⟩,⟨⟨Z710,(R (R Z5078 u36 36) u86 86),Z710,Z710⟩,⟨(R Z1789 u36 36),(R Z6091 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7171 u116 116),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3886⟩⟩,⟨⟨⟨Z35,(R Z4466 u126 126),Z35,Z35⟩,⟨(R Z1074 u86 86),(R (R Z5390 u86 86) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2140,Z6551,Z2140,Z2140⟩,⟨(R u63 Z3233 63),(R Z7727 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4708 u126 126),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1387,Z5726,Z1387,Z1387⟩,⟨(R Z2344 u111 111),Z6842,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3489⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z4943 u38 38) u76 76) u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5844 u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2632 113),Z7071,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3716⟩,⟨⟨(R u15 Z730 15),(R Z5129 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6150,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2966,Z7423,Z2966,Z2966⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4524,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1181,(R Z5454 u36 36),Z1181,Z1181⟩,⟨Z2156,Z6615,Z2156,Z2156⟩,⟨(R u127 Z3257 127),Z7765,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z300,(R Z4767 u126 126),Z300,Z300⟩,⟨Z1413,(R (R Z5761 u36 36) u106 106),Z1413,Z1413⟩,⟨(R (R Z2399 u106 106) u126 126),Z6900,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,Z3564⟩,⟨⟨Z588,(R (R Z5002 u36 36) u76 76),Z588,Z588⟩,⟨(R Z1631 u24 24),Z5982,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7114,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3746⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5158 u38 38) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1906,Z6298,Z1906,Z1906⟩,⟨(R u127 Z3049 127),Z7568,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4144⟩⟩,⟨⟨⟨Z141,(R Z4572 u36 36),Z141,Z141⟩,⟨Z1274,Z5606,Z1274,Z1274⟩,⟨(R Z2238 u111 111),(R Z6707 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u40 Z366 40),Z4857,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1491,(R Z5781 u36 36),Z1491,Z1491⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6971,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3620⟩,⟨⟨Z669,(R (R Z5024 u38 38) u76 76),Z669,Z669⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R Z7134 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5342 u36 36) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1978 40),Z6411,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3101,Z7622,Z3101,Z3101⟩,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4342 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1023,Z1023⟩,⟨Z2105,Z6498,Z2105,Z2105⟩,⟨(R u127 Z3164 127),(R Z7679 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4656 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R Z5709 u36 36),Z1343,Z1343⟩,⟨Z2313,Z6817,Z2313,Z2313⟩,Z3439⟩,⟨⟨(R u65 Z452 65),(R (R Z4905 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1513 26),(R Z5818 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2549 49),Z7023,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3691⟩,⟨⟨Z714,(R Z5082 u86 86),Z714,Z714⟩,⟨Z1799,Z6111,Z1799,Z1799⟩,⟨(R u49 Z2920 49),Z7331,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4476 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z1093 18),(R (R Z5397 u86 86) u106 106),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2144,Z6566,Z2144,Z2144⟩,⟨(R u63 Z3239 63),Z7737,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z277,(R Z4738 u76 76),Z277,Z277⟩,⟨Z1392,(R Z5735 u106 106),Z1392,Z1392⟩,⟨Z2354,Z6851,Z2354,Z2354⟩,Z3498⟩,⟨⟨(R u15 Z531 15),(R (R Z4947 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5852 u106 106) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z7096,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3724⟩,⟨⟨(R u15 Z737 15),(R Z5141 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6158 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u26 Z2984 26),(R Z7431 u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1217 88),(R (R Z5472 u36 36) u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2191,Z6655,Z2191,Z2191⟩,⟨Z3264,Z7804,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4792 u86 86) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5766 u36 36),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2492 112),Z6931,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3579⟩,⟨⟨(R u15 Z622 15),(R Z5007 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1649 88),Z5994,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2745 113),Z7119,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3767⟩,⟨⟨(R u15 Z761 15),(R (R Z5164 u38 38) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1920,Z6311,Z1920,Z1920⟩,⟨(R u127 Z3057 127),Z7577,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4592 u38 38),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1285 u90 90),(R Z5615 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2245,Z6721,Z2245,Z2245⟩,Z3320⟩,⟨⟨(R u88 Z385 88),(R Z4863 u36 36),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1496,(R (R Z5788 u36 36) u126 126),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6977,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3637⟩,⟨⟨Z692,(R (R Z5029 u76 76) u106 106),Z692,Z692⟩,⟨(R Z1736 u36 36),Z6043,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2834 127),Z7144,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3866⟩,⟨⟨Z917,(R Z5352 u86 86),Z917,Z917⟩,⟨Z2022,(R Z6438 u116 116),Z2022,Z2022⟩,⟨Z3113,Z7634,Z3113,Z3113⟩,(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4366 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1038,Z1038⟩,⟨(R Z2130 u106 106),Z6514,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3196,Z7693,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4672 u106 106) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R Z5715 u36 36),Z1366,Z1366⟩,⟨Z2326,Z6823,Z2326,Z2326⟩,Z3458⟩,⟨⟨Z472,(R (R Z4912 u38 38) u76 76),Z472,Z472⟩,⟨(R u26 Z1517 26),Z5826,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7035 u116 116),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3699⟩,⟨⟨Z718,(R (R Z5087 u86 86) u126 126),Z718,Z718⟩,⟨Z1813,Z6126,Z1813,Z1813⟩,⟨(R u113 Z2947 113),Z7352,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4488 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5402 u86 86) u106 106) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2148,Z6583,Z2148,Z2148⟩,⟨(R u63 Z3247 63),Z7747,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z288,(R (R Z4744 u76 76) u106 106),Z288,Z288⟩,⟨(R u26 Z1397 26),(R Z5752 u126 126),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6873,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3517⟩,⟨⟨(R u79 Z556 79),(R (R Z4959 u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5915,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7104 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3729⟩,⟨⟨(R u79 Z744 79),(R (R Z5148 u36 36) u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),Z6242,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7440,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4550 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5489 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2217,Z6670,Z2217,Z2217⟩,⟨(R u63 Z3269 63),Z7833,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4806 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1470,(R (R Z5771 u36 36) u106 106),Z1470,Z1470⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6938,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3595⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6007,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z7124,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,Z3800⟩,⟨⟨(R u79 Z786 79),(R Z5176 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u118 Z1958 118),Z6331,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3068,(R Z7585 u116 116),Z3068,Z3068⟩,Z4168⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4604 u38 38),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u26 Z1291 26),(R Z5636 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6738,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,Z3328⟩,⟨⟨(R u88 Z396 88),(R Z4868 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u26 Z1501 26),(R (R Z5795 u38 38) u126 126),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2532 113),Z6983,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3644⟩,⟨⟨Z697,(R (R Z5039 u76 76) u106 106),Z697,Z697⟩,⟨(R Z1759 u106 106),Z6062,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 Z2846 127),Z7158,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3875⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5362 u86 86) u126 126),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6454,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3120,(R Z7640 u116 116),Z3120,Z3120⟩,(R (R Z4280 u38 38) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z5367 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6474,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3125 63),Z7651,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z194,(R Z4624 u106 106),Z194,Z194⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5662 u126 126),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2276,Z6774,Z2276,Z2276⟩,Z3375⟩,⟨⟨(R u65 Z437 65),(R (R Z4875 u38 38) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1506 26),(R Z5802 u38 38),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2537 113),(R Z6989 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3661⟩,⟨⟨Z706,(R Z5073 u86 86),Z706,Z706⟩,⟨(R Z1786 u36 36),Z6083,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2855,(R Z7164 u116 116),Z2855,Z2855⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4436 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R (R Z5387 u38 38) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2137,Z6538,Z2137,Z2137⟩,⟨(R Z3202 u54 54),Z7711,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z261,Z4700,Z261,Z261⟩,⟨Z1377,(R Z5723 u38 38),Z1377,Z1377⟩,⟨Z2339,Z6835,Z2339,Z2339⟩,Z3465⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4939 u76 76) u86 86),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5840 u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2597 49),Z7067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3708⟩,⟨⟨Z723,Z5125,Z723,Z723⟩,⟨Z1848,Z6139,Z1848,Z1848⟩,⟨(R u113 Z2958 113),Z7412,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4516 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1162 88),(R (R Z5417 u86 86) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2153,Z6599,Z2153,Z2153⟩,⟨(R u127 Z3253 127),Z7759,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4759 u38 38),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u26 Z1406 26),(R (R Z5758 u36 36) u38 38),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u112 Z2378 112),Z6891,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3539⟩,⟨⟨Z581,(R Z4989 u76 76),Z581,Z581⟩,⟨(R Z1628 u24 24),Z5959,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z7110,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3739⟩,⟨⟨(R u79 Z751 79),(R Z5155 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,Z6275,Z1900,Z1900⟩,⟨(R u63 Z3035 63),Z7467,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4564 u36 36) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1238 26),(R Z5598 u36 36),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2229,(R Z6691 u116 116),Z2229,Z2229⟩,(R u127 Z3297 127)⟩,⟨⟨Z349,(R Z4849 u36 36),Z349,Z349⟩,⟨Z1481,(R Z5777 u36 36),Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6959,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3616⟩,⟨⟨(R u79 Z658 79),(R (R Z5021 u38 38) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6019 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,Z7131,Z2806,Z2806⟩,Z3854⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5324 u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u118 Z1970 118),Z6402,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3094,Z7604,Z3094,Z3094⟩,(R Z4186 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),(R (R Z5372 u86 86) u126 126),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2084,Z6491,Z2084,Z2084⟩,⟨(R u63 Z3140 63),Z7674,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4648 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5679 u38 38) u126 126),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2300,Z6806,Z2300,Z2300⟩,Z3432⟩,⟨⟨(R u65 Z447 65),(R Z4887 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,(R (R Z5810 u38 38) u126 126),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6997,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3668⟩,⟨⟨Z711,(R (R Z5079 u38 38) u86 86),Z711,Z711⟩,⟨Z1796,Z6098,Z1796,Z1796⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7296,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4468 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,(R Z5391 u86 86),Z1075,Z1075⟩,⟨Z2141,Z6555,Z2141,Z2141⟩,⟨(R u63 Z3235 63),Z7729,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4728 u126 126),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1388,Z5727,Z1388,Z1388⟩,⟨(R Z2345 u111 111),Z6843,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3491⟩,⟨⟨Z512,(R (R Z4944 u76 76) u86 86),Z512,Z512⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z5845 u106 106),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2633 113),Z7074,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3718⟩,⟨⟨(R u15 Z731 15),(R Z5137 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1866 u104 104),Z6151,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2977,Z7424,Z2977,Z2977⟩,(R (R Z4084 u36 36) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4528 u106 106),Z88,Z88⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5457 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2159,(R Z6618 u116 116),Z2159,Z2159⟩,⟨(R u127 Z3259 127),(R Z7767 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4786 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u84 Z1425 84),(R Z5762 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6917,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3566⟩,⟨⟨Z590,(R (R Z5003 u38 38) u76 76),Z590,Z590⟩,⟨(R u88 Z1643 88),Z5986,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7115 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3756⟩,⟨⟨Z758,(R Z5159 u38 38),Z758,Z758⟩,⟨Z1911,Z6302,Z1911,Z1911⟩,⟨(R u127 Z3050 127),Z7569,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4146⟩⟩,⟨⟨⟨Z146,(R Z4580 u36 36),Z146,Z146⟩,⟨Z1280,(R Z5607 u126 126),Z1280,Z1280⟩,⟨(R Z2240 u111 111),Z6716,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3317⟩,⟨⟨(R u40 Z368 40),(R (R Z4859 u36 36) u38 38),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1492,(R (R Z5782 u36 36) u126 126),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6972,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3632⟩,⟨⟨Z671,(R (R Z5026 u38 38) u76 76),Z671,Z671⟩,⟨(R (R Z1733 u36 36) u38 38),Z6031,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z7136,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3861⟩,⟨⟨(R u26 (R u18 Z881 18) 26),(R (R Z5345 u86 86) u106 106),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R u40 Z1980 40),Z6414,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3107,Z7626,Z3107,Z3107⟩,(R Z4263 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4343 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z5377 u36 36) u86 86),Z1025,Z1025⟩,⟨Z2109,Z6499,Z2109,Z2109⟩,⟨(R u127 Z3165 127),Z7681,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4663 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1355,(R (R Z5710 u36 36) u106 106),Z1355,Z1355⟩,⟨Z2314,Z6818,Z2314,Z2314⟩,Z3451⟩,⟨⟨Z455,(R Z4908 u76 76),Z455,Z455⟩,⟨Z1514,(R Z5821 u106 106),Z1514,Z1514⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7026,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3694⟩,⟨⟨Z715,(R Z5083 u86 86),Z715,Z715⟩,⟨Z1800,Z6118,Z1800,Z1800⟩,⟨(R u113 Z2940 113),Z7332,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4480 u38 38),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5398 u86 86) u106 106),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2145,Z6567,Z2145,Z2145⟩,⟨(R u63 Z3241 63),Z7740,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z282,(R Z4740 u76 76),Z282,Z282⟩,⟨Z1393,(R Z5736 u106 106),Z1393,Z1393⟩,⟨Z2355,Z6858,Z2355,Z2355⟩,Z3500⟩,⟨⟨(R u79 Z550 79),(R (R Z4949 u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5855,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),Z7097,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3725⟩,⟨⟨(R u15 Z741 15),Z5142,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,(R Z6159 u116 116),Z1871,Z1871⟩,⟨(R (R Z3012 u106 106) u126 126),Z7433,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4542,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1218 88),(R (R Z5474 u38 38) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2209,Z6659,Z2209,Z2209⟩,⟨(R u63 Z3265 63),Z7807,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4793 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,(R (R Z5767 u36 36) u126 126),Z1447,Z1447⟩,⟨(R u112 Z2493 112),Z6934,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3589⟩,⟨⟨(R u15 Z630 15),(R Z5010 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1650 88),Z5995,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u118 Z2782 118),Z7120,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3793⟩,⟨⟨(R u15 Z763 15),Z5166,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1922,Z6315,Z1922,Z1922⟩,⟨(R u127 Z3061 127),Z7578,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4158⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4594 u38 38) u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1286 u90 90),(R Z5619 u38 38),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2246,Z6735,Z2246,Z2246⟩,Z3322⟩,⟨⟨Z390,(R Z4865 u36 36),Z390,Z390⟩,⟨Z1497,(R (R Z5789 u38 38) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z6979 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3639⟩,⟨⟨Z694,(R Z5030 u76 76),Z694,Z694⟩,⟨(R Z1737 u38 38),Z6050,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2837 127),Z7146,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3868⟩,⟨⟨Z934,(R (R Z5353 u36 36) u86 86),Z934,Z934⟩,⟨(R (R Z2024 u104 104) u111 111),Z6446,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3116,Z7635,Z3116,Z3116⟩,(R Z4272 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4368 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u17 17),(R (R Z5382 u38 38) u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2131 u106 106),Z6515,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3198 u54 54),(R Z7694 u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z238 65),Z4676,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R (R Z5716 u36 36) u126 126),Z1369,Z1369⟩,⟨Z2327,Z6824,Z2327,Z2327⟩,Z3460⟩,⟨⟨(R u26 Z475 26),(R (R Z4914 u76 76) u106 106),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1518 26),(R Z5827 u126 126),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2575 113),Z7056,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3701⟩,⟨⟨Z719,(R Z5093 u38 38),Z719,Z719⟩,⟨Z1814,Z6130,Z1814,Z1814⟩,⟨(R u113 Z2952 113),Z7356,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4494,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1156 88),(R Z5405 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2149,Z6587,Z2149,Z2149⟩,⟨(R u127 Z3248 127),Z7754,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z291,(R Z4749 u76 76),Z291,Z291⟩,⟨(R u26 Z1398 26),(R (R Z5753 u36 36) u38 38),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6877,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3524⟩,⟨⟨(R u79 Z557 79),(R Z4980 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5951,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7106,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3730⟩,⟨⟨(R u79 Z745 79),(R Z5149 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z6250,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z7441 u116 116),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4552 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1228 88),(R Z5491 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2218,Z6671,Z2218,Z2218⟩,⟨(R u63 Z3271 63),Z7836,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4827,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1471,(R (R Z5772 u36 36) u106 106),Z1471,Z1471⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6940,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3596⟩,⟨⟨(R u79 Z647 79),(R (R Z5015 u36 36) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6010,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z7125 u116 116),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3823⟩,⟨⟨(R u79 Z787 79),(R (R Z5177 u106 106) u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u118 Z1960 118),Z6335,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3071,Z7587,Z3071,Z3071⟩,Z4170⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4612 u38 38),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z5652 u126 126),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6742,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,Z3351⟩,⟨⟨(R Z401 u104 104),(R (R Z4869 u38 38) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1502,(R (R Z5796 u38 38) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6984,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3645⟩,⟨⟨Z702,(R (R Z5040 u76 76) u106 106),Z702,Z702⟩,⟨(R Z1760 u106 106),Z6063,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2847 127),Z7159,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3876⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5363 u36 36) u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2029 u111 111),Z6455,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3121 u116 116),Z7642,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4310 u86 86) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R Z5368 u86 86),Z969,Z969⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6475,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u63 Z3126 63),Z7655,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4628,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5669 u36 36),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u112 Z2285 112),Z6781,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3378⟩,⟨⟨(R u65 Z440 65),Z4877,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1507 26),(R Z5805 u38 38),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2538 113),Z6991,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3663⟩,⟨⟨Z708,(R Z5075 u86 86),Z708,Z708⟩,⟨(R Z1787 u36 36),Z6087,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2859,Z7166,Z2859,Z2859⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4440,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1071 u86 86),(R (R Z5388 u38 38) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2138,Z6539,Z2138,Z2138⟩,⟨(R Z3203 u54 54),Z7722,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z269 u38 38),Z4704,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1381,(R (R Z5724 u38 38) u126 126),Z1381,Z1381⟩,⟨(R Z2342 u111 111),(R Z6836 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3467⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4941 u76 76) u86 86),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z5841 u106 106),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2598 49),Z7069,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3710⟩,⟨⟨(R u15 Z726 15),Z5127,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1853,Z6146,Z1853,Z1853⟩,⟨Z2961,Z7415,Z2961,Z2961⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4520 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1165 88),(R Z5436 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2154,Z6607,Z2154,Z2154⟩,⟨(R u127 Z3254 127),(R Z7760 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4761 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u26 Z1407 26),(R (R Z5759 u36 36) u38 38),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2383,Z6895,Z2383,Z2383⟩,Z3540⟩,⟨⟨Z582,(R (R Z4990 u76 76) u126 126),Z582,Z582⟩,⟨Z1629,Z5970,Z1629,Z1629⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7112,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3741⟩,⟨⟨(R u79 Z752 79),(R (R Z5156 u36 36) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1901,Z6290,Z1901,Z1901⟩,⟨(R u63 Z3037 63),(R Z7487 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4568 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1241 26),(R Z5599 u38 38),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2236 u111 111),Z6699,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z353,(R Z4850 u38 38),Z353,Z353⟩,⟨Z1482,(R (R Z5778 u36 36) u126 126),Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6960,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3618⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6026,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),Z7132,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1972 u104 104),Z6406,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3096,Z7611,Z3096,Z3096⟩,(R Z4188 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4332 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z5373 u36 36) u38 38) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2096,Z6494,Z2096,Z2096⟩,⟨(R u127 Z3162 127),Z7677,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4652 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1311 26),(R Z5690 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2303,Z6807,Z2303,Z2303⟩,Z3434⟩,⟨⟨(R u65 Z449 65),(R (R Z4888 u106 106) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1511 26),(R (R Z5816 u38 38) u126 126),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2544 49),Z7000,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3689⟩,⟨⟨Z712,(R Z5080 u86 86),Z712,Z712⟩,⟨Z1797,Z6099,Z1797,Z1797⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7299,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1081 18),(R Z5395 u86 86),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2142,(R Z6558 u116 116),Z2142,Z2142⟩,⟨(R u63 Z3237 63),(R Z7731 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4733 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1389,(R Z5732 u106 106),Z1389,Z1389⟩,⟨(R Z2347 u111 111),Z6844,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3495⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R Z5850 u106 106),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2634 113),Z7081,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3719⟩,⟨⟨(R u15 Z732 15),(R Z5138 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6154,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u26 Z2978 26),Z7426,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4086 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4532,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5466 u36 36) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2160,(R Z6619 u116 116),Z2160,Z2160⟩,⟨(R u127 Z3261 127),Z7770,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4788 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u84 Z1429 84),(R Z5763 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6921,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3569⟩,⟨⟨Z618,(R (R Z5005 u76 76) u106 106),Z618,Z618⟩,⟨(R u88 Z1646 88),Z5990,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2739 113),Z7117,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩,⟨⟨(R u15 Z759 15),(R Z5162 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,Z6306,Z1917,Z1917⟩,⟨(R u127 Z3051 127),Z7573,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4148⟩⟩,⟨⟨⟨Z152,(R Z4584 u36 36),Z152,Z152⟩,⟨(R Z1282 u90 90),(R Z5611 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2241 u111 111),Z6719,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3318⟩,⟨⟨(R Z374 u24 24),(R Z4860 u36 36),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1494,(R Z5786 u36 36),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6973,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3633⟩,⟨⟨Z689,(R (R Z5027 u38 38) u76 76),Z689,Z689⟩,⟨(R (R Z1734 u36 36) u38 38),Z6039,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2820 63),Z7139,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3863⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R Z5349 u86 86),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z2015,Z6418,Z2015,Z2015⟩,⟨Z3109,(R Z7631 u116 116),Z3109,Z3109⟩,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4344 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R Z5379 u36 36) u86 86),Z1027,Z1027⟩,⟨Z2121,Z6510,Z2121,Z2121⟩,⟨(R u127 Z3166 127),Z7684,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4664 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,(R Z5712 u36 36),Z1362,Z1362⟩,⟨Z2318,Z6819,Z2318,Z2318⟩,Z3452⟩,⟨⟨Z459,(R Z4910 u76 76),Z459,Z459⟩,⟨Z1515,(R (R Z5822 u106 106) u126 126),Z1515,Z1515⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7030,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3696⟩,⟨⟨Z716,(R Z5085 u86 86),Z716,Z716⟩,⟨Z1808,Z6122,Z1808,Z1808⟩,⟨(R u113 Z2943 113),Z7338,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4484,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R (R Z5400 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2146,Z6571,Z2146,Z2146⟩,⟨(R u63 Z3242 63),Z7742,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z284,(R (R Z4741 u36 36) u76 76),Z284,Z284⟩,⟨Z1394,(R (R Z5737 u106 106) u126 126),Z1394,Z1394⟩,⟨Z2358,Z6869,Z2358,Z2358⟩,Z3505⟩,⟨⟨(R u79 Z551 79),(R (R Z4950 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5856 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,Z7098,Z2652,Z2652⟩,Z3726⟩,⟨⟨(R u79 Z742 79),Z5146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z6166,Z1886,Z1886⟩,⟨(R (R Z3013 u90 90) u126 126),Z7436,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4544,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5481 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2212,(R Z6663 u116 116),Z2212,Z2212⟩,⟨(R u63 Z3266 63),Z7811,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4797 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1452,(R (R Z5768 u36 36) u106 106),Z1452,Z1452⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6935,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3591⟩,⟨⟨(R u15 Z634 15),(R (R Z5011 u76 76) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,Z5999,Z1655,Z1655⟩,⟨(R u118 Z2791 118),Z7122,(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3794⟩,⟨⟨(R u15 Z764 15),Z5167,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z6318,Z1923,Z1923⟩,⟨(R u127 Z3062 127),Z7580,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4160⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4596 u38 38) u106 106),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1287,(R Z5623 u38 38),Z1287,Z1287⟩,⟨Z2252,Z6736,Z2252,Z2252⟩,Z3324⟩,⟨⟨(R u88 Z391 88),(R Z4866 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1499,(R Z5791 u38 38),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6981,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3641⟩,⟨⟨Z695,(R Z5031 u76 76),Z695,Z695⟩,⟨Z1751,Z6054,Z1751,Z1751⟩,⟨(R u127 Z2840 127),Z7147,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3873⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R (R Z5354 u38 38) u86 86),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6447,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3118 u116 116),Z7637,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4274 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4426,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u17 17),(R (R (R Z5383 u38 38) u86 86) u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2133 u106 106),(R Z6522 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3199 u54 54),Z7696,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z239 65),Z4684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1370,(R Z5717 u38 38),Z1370,Z1370⟩,⟨Z2329,Z6828,Z2329,Z2329⟩,Z3462⟩,⟨⟨(R u26 Z478 26),(R Z4918 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1519 26),Z5830,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2594,Z7057,Z2594,Z2594⟩,Z3703⟩,⟨⟨Z720,(R Z5095 u106 106),Z720,Z720⟩,⟨Z1815,Z6131,Z1815,Z1815⟩,⟨(R u113 Z2953 113),Z7361,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1158 88),(R Z5409 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2150,(R Z6590 u116 116),Z2150,Z2150⟩,⟨(R u127 Z3249 127),Z7755,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4752 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1400,(R (R (R Z5754 u36 36) u38 38) u106 106),Z1400,Z1400⟩,⟨(R (R Z2372 u38 38) u48 48),Z6880,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3528⟩,⟨⟨(R Z562 u76 76),(R (R Z4981 u36 36) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5954,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7107,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3733⟩,⟨⟨(R u79 Z747 79),(R (R Z5150 u36 36) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),Z6255,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z7443,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,(R (R Z4120 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4554 u36 36) u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5492 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2219,Z6675,Z2219,Z2219⟩,⟨(R u63 Z3273 63),Z7839,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4828 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1478,(R (R (R Z5773 u36 36) u106 106) u126 126),Z1478,Z1478⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6941,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3613⟩,⟨⟨(R u79 Z648 79),(R (R Z5018 u36 36) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6011,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z7127,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,Z3830⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5178,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u118 Z1967 118),(R Z6338 u116 116),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3082,Z7592,Z3082,Z3082⟩,Z4172⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4616 u38 38),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5653 u36 36),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6744,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,Z3352⟩,⟨⟨(R u1 Z411 1),(R Z4870 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1503,(R (R Z5799 u38 38) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6986,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3647⟩,⟨⟨Z703,(R (R (R Z5041 u76 76) u106 106) u126 126),Z703,Z703⟩,⟨(R Z1762 u106 106),Z6067,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2849 127),(R Z7160 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3878⟩,⟨⟨(R u84 Z948 84),(R (R Z5364 u38 38) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z2040 40),Z6458,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3122 u116 116),Z7646,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4312 u86 86) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5370 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z6482 u116 116),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3127 63),Z7662,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5673 u38 38) u106 106),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6782,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3380⟩,⟨⟨(R u65 Z441 65),(R Z4884 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1508,(R (R Z5806 u38 38) u126 126),Z1508,Z1508⟩,⟨(R u113 Z2540 113),Z6995,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3665⟩,⟨⟨Z709,(R Z5077 u86 86),Z709,Z709⟩,⟨(R Z1788 u36 36),(R Z6090 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u40 Z2876 40),Z7169,(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4444 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5389 u38 38) u86 86) u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2139,Z6547,Z2139,Z2139⟩,⟨(R u63 Z3232 63),Z7726,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4706 u126 126),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1382,(R Z5725 u106 106),Z1382,Z1382⟩,⟨(R Z2343 u111 111),Z6838,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3488⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4942 u36 36) u76 76) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5842 u106 106) u126 126),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2610 49),Z7070,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3713⟩,⟨⟨(R u15 Z728 15),(R Z5128 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1859,Z6147,Z1859,Z1859⟩,⟨Z2965,Z7422,Z2965,Z2965⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1171,(R Z5447 u106 106),Z1171,Z1171⟩,⟨Z2155,Z6611,Z2155,Z2155⟩,⟨(R u127 Z3256 127),Z7762,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4763,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u26 Z1410 26),(R (R (R Z5760 u36 36) u38 38) u126 126),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 Z2389 112),Z6897,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3543⟩,⟨⟨Z585,(R (R Z4995 u76 76) u106 106),Z585,Z585⟩,⟨(R Z1630 u24 24),Z5978,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7113,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3745⟩,⟨⟨(R u79 Z754 79),(R Z5157 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,Z6291,Z1905,Z1905⟩,⟨(R u127 Z3045 127),Z7567,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4142⟩⟩,⟨⟨⟨Z139,(R Z4570 u36 36),Z139,Z139⟩,⟨Z1273,(R Z5601 u106 106),Z1273,Z1273⟩,⟨(R Z2237 u111 111),(R Z6706 u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u40 Z357 40),(R Z4852 u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1490,(R Z5780 u36 36),Z1490,Z1490⟩,⟨(R u49 Z2521 49),Z6970,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3619⟩,⟨⟨(R u79 Z660 79),(R (R Z5023 u38 38) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6027,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),Z7133,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z6410,Z1977,Z1977⟩,⟨Z3100,Z7618,Z3100,Z3100⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4336 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5374 u36 36) u86 86),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z2104,Z6495,Z2104,Z2104⟩,⟨(R u127 Z3163 127),Z7678,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4654 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,(R (R Z5708 u36 36) u38 38),Z1341,Z1341⟩,⟨Z2304,Z6813,Z2304,Z2304⟩,Z3437⟩,⟨⟨(R u65 Z450 65),(R Z4897 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1512 26),(R Z5817 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7022,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3690⟩,⟨⟨Z713,(R (R Z5081 u86 86) u106 106),Z713,Z713⟩,⟨Z1798,Z6106,Z1798,Z1798⟩,⟨Z2912,Z7321,Z2912,Z2912⟩,Z3980⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4472,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1082 18),(R (R Z5396 u86 86) u126 126),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2143,(R Z6559 u116 116),Z2143,Z2143⟩,⟨(R u63 Z3238 63),Z7736,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z275,(R (R Z4735 u76 76) u86 86),Z275,Z275⟩,⟨Z1390,(R Z5733 u106 106),Z1390,Z1390⟩,⟨Z2348,Z6847,Z2348,Z2348⟩,Z3496⟩,⟨⟨(R u15 Z519 15),(R (R Z4946 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5851 u106 106) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z7095,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3722⟩,⟨⟨(R u15 Z734 15),(R Z5139 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6155,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u26 Z2981 26),Z7429,(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R (R Z4088 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4534,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5470 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2189,Z6627,Z2189,Z2189⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7786,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4789 u36 36) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1438 84),(R Z5765 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6926,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3572⟩,⟨⟨(R u15 Z621 15),(R Z5006 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1647 88),Z5991,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2744 113),Z7118,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩,⟨⟨(R u15 Z760 15),(R Z5163 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,Z6310,Z1918,Z1918⟩,⟨(R u127 Z3056 127),(R Z7575 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4588 u36 36) u126 126),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1283 u90 90),(R Z5614 u36 36),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u88 Z382 88),(R (R Z4861 u36 36) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1495,(R (R Z5787 u36 36) u126 126),Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6974,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3635⟩,⟨⟨Z691,(R (R (R Z5028 u38 38) u76 76) u126 126),Z691,Z691⟩,⟨(R (R Z1735 u36 36) u38 38),Z6042,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z7140,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3864⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z5350 u86 86),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z2016,Z6434,Z2016,Z2016⟩,⟨Z3110,Z7633,Z3110,Z3110⟩,(R Z4267 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4350,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z5380 u36 36) u86 86),Z1032,Z1032⟩,⟨Z2122,Z6511,Z2122,Z2122⟩,⟨(R Z3175 u126 126),Z7692,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4668 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,(R Z5714 u36 36),Z1364,Z1364⟩,⟨Z2319,Z6821,Z2319,Z2319⟩,Z3456⟩,⟨⟨(R u26 Z471 26),(R (R Z4911 u36 36) u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1516,Z5823,Z1516,Z1516⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7033,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3697⟩,⟨⟨Z717,(R Z5086 u86 86),Z717,Z717⟩,⟨Z1812,Z6125,Z1812,Z1812⟩,⟨(R u113 Z2946 113),Z7343,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4486 u106 106),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1153 u24 24),(R (R Z5401 u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2147,Z6578,Z2147,Z2147⟩,⟨(R u63 Z3244 63),Z7744,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z286,(R (R Z4742 u38 38) u76 76),Z286,Z286⟩,⟨(R u26 Z1395 26),Z5738,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2367,Z6870,Z2367,Z2367⟩,Z3506⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4951 u76 76) u86 86) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5862 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,Z7102,Z2658,Z2658⟩,Z3727⟩,⟨⟨(R u79 Z743 79),(R Z5147 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),Z6167,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),Z7439,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4548,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5488 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2214,Z6669,Z2214,Z2214⟩,⟨(R u63 Z3268 63),Z7814,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4803 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1469,(R (R Z5769 u36 36) u106 106),Z1469,Z1469⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6936,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3594⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R (R u118 Z2800 118) u126 126),Z7123,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,Z3799⟩,⟨⟨(R u15 Z766 15),(R Z5175 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u118 Z1956 118),Z6327,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z3063 127),Z7583,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4600 u38 38),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5635 u106 106),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2258,Z6737,Z2258,Z2258⟩,Z3326⟩,⟨⟨(R u88 Z393 88),(R (R Z4867 u36 36) u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1500,(R Z5794 u38 38),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6982,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3642⟩,⟨⟨Z696,(R (R Z5037 u76 76) u106 106),Z696,Z696⟩,⟨Z1754,Z6058,Z1754,Z1754⟩,⟨(R u127 Z2841 127),Z7151,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3874⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R (R Z5356 u86 86) u106 106),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6450,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3119 u116 116),Z7638,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4276 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4428,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u17 17),(R (R Z5384 u38 38) u86 86),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z2134 u106 106),Z6531,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3200,Z7700,Z3200,Z3200⟩⟩,⟨⟨Z244,Z4688,Z244,Z244⟩,⟨Z1371,(R (R Z5718 u38 38) u106 106),Z1371,Z1371⟩,⟨Z2330,Z6829,Z2330,Z2330⟩,Z3463⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4919 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1520,(R Z5831 u126 126),Z1520,Z1520⟩,⟨(R u49 Z2595 49),Z7058,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3706⟩,⟨⟨Z721,Z5116,Z721,Z721⟩,⟨Z1817,Z6135,Z1817,Z1817⟩,⟨(R u113 Z2955 113),Z7369,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4510 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),(R Z5415 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2151,(R Z6591 u116 116),Z2151,Z2151⟩,⟨(R u127 Z3250 127),(R Z7756 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z295,Z4757,Z295,Z295⟩,⟨Z1401,(R (R Z5755 u36 36) u38 38),Z1401,Z1401⟩,⟨(R Z2373 u38 38),Z6889,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3536⟩,⟨⟨Z579,(R (R Z4982 u38 38) u76 76),Z579,Z579⟩,⟨Z1606,Z5955,Z1606,Z1606⟩,⟨(R (R Z2673 u20 20) u36 36),Z7108,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3735⟩,⟨⟨(R u79 Z748 79),(R Z5152 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z6259,Z1897,Z1897⟩,⟨(R u63 Z3024 63),Z7445,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4556 u36 36) u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R (R Z5493 u106 106) u126 126),Z1235,Z1235⟩,⟨Z2223,(R Z6679 u116 116),Z2223,Z2223⟩,⟨(R u127 Z3295 127),(R Z7841 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4836,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1479,(R Z5774 u36 36),Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6942,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3614⟩,⟨⟨(R u79 Z656 79),(R (R Z5019 u36 36) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6015,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z7128,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,Z3831⟩,⟨⟨(R u79 Z792 79),(R Z5315 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1968,Z6346,Z1968,Z1968⟩,⟨Z3085,Z7593,Z3085,Z3085⟩,Z4178⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4620 u38 38) u126 126),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5654 u38 38),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u112 Z2273 112),Z6747,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3357⟩,⟨⟨(R u1 Z415 1),(R Z4871 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,(R (R Z5800 u38 38) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6987,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3649⟩,⟨⟨Z704,(R Z5042 u76 76),Z704,Z704⟩,⟨(R Z1763 u106 106),Z6071,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2850 127),Z7162,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3879⟩,⟨⟨(R u84 Z949 84),(R Z5365 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z6459,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R Z3123 u116 116),Z7647,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4290 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24583 ok24583)
