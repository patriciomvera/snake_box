import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s28389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939367440) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 1080949679992504348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929188018558074372242) (lf 1004418175557320724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 7231952437086679138354) (lf 16443547861) (lf 16443547861))) (node (node (lf 13624500363) (lf 981879287706239020) (lf 13624500363) (lf 13624500363)) (node (lf 3825639445) (lf 1080956277062467624) (lf 3825639445) (lf 3825639445)) (node (lf 51133398212635) (lf 13959299080) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007727) (lf 945863679793578052) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645083369476) (lf 116553870311491) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581213) (lf 7822239238048180518958) (lf 1581213) (lf 1581213)) (node (lf 2007269) (lf 8707773006888699510796) (lf 2007269) (lf 2007269)) (lf 3522845)) (node (node (lf 10805813397) (lf 100060658843664) (lf 10805813397) (lf 10805813397)) (node (lf 51132727140427) (lf 8043645209526441345082) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676909) (lf 111062083518506) (lf 15906676909) (lf 15906676909)) (lf 3424597))) (node (node (node (lf 1597579) (lf 878296495806578716) (lf 1597579) (lf 1597579)) (node (lf 102815948431499) (lf 981870486714155036) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133264076821) (lf 13959299135) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 7748542335944778924082) (lf 2039929) (lf 2039929))) (node (node (lf 94567463469188) (lf 102265520603188) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107859607) (lf 819749693805723692) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869901) (lf 1098993765584617480) (lf 6241869901) (lf 6241869901)) (node (lf 1958079) (lf 9002956974950468698186) (lf 1958079) (lf 1958079))) (node (node (lf 1237139) (lf 1117010368419266646) (lf 1237139) (lf 1237139)) (node (lf 12953526433) (lf 1080959575597350958) (lf 12953526433) (lf 12953526433)) (node (lf 16712081639) (lf 97866467393556) (lf 16712081639) (lf 16712081639)) (lf 3408175)) (node (node (lf 1319055) (lf 954876376337989648) (lf 1319055) (lf 1319055)) (node (lf 51132458639373) (lf 9150539929242110165056) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 111062620389426) (lf 16040714415) (lf 16040714415)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 1080953531236483100) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 7895981175048344272936) (lf 15906218125) (lf 15906218125)) (node (lf 121510330671253) (lf 1004418177570586674) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 7674728341350577111096) (lf 17249018041) (lf 17249018041))) (node (node (lf 9346855575561) (lf 954870335600754742) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953542185) (lf 7084387488397454164012) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585317652275527712) (lf 9395961868) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3187075)) (node (node (lf 12349341844) (lf 92364077334544) (lf 12349341844) (lf 12349341844)) (node (lf 97926681115943859833552900) (lf 105558217064500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117024664420122792) (lf 7748515297854340235284) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3440961)) (node (node (lf 4362346513) (lf 7895963154052764991516) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 1117010363385823308) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 108864805060676) (lf 1990771) (lf 1990771)) (lf 3342709))) (node (node (node (lf 1188972292462395396) (lf 963877533915988008) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 30240126951443) (lf 7822239234749645635624) (lf 30240126951443) (lf 30240126951443)) (node (lf 12618104419007622332438) (lf 1098993770618060882) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 9002956965054864048184) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 1116999922454822970) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 7822347323339725979692) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 9002839847275296391180) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 837765192095219728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712327) (lf 981901273039798324) (lf 1712327) (lf 1712327)) (node (lf 15772246187) (lf 97867675353126) (lf 15772246187) (lf 15772246187)) (lf 3342663)) (node (node (lf 30239724216359) (lf 783712100559470620) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965201) (lf 122607492284424) (lf 7583965201) (lf 7583965201)) (node (lf 66528306159701) (lf 134153975529546) (lf 66528306159701) (lf 66528306159701)) (lf 10939293712)))) (node (node (node (node (lf 155659) (lf 116559171977232) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 7084387479601361141788) (lf 2751782921) (lf 2751782921)) (node (lf 51133264076883) (lf 14966636582) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 7748461271151486107698) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143932939) (lf 878307492130979886) (lf 42333143932939) (lf 42333143932939)) (node (lf 11363716797751741530132) (lf 8855392010868080934952) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696388745191309338) (lf 15838576648) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105591) (lf 990899676335767620) (lf 2105591) (lf 2105591))) (node (node (lf 14295408787) (lf 131954482479180) (lf 14295408787) (lf 14295408787)) (node (lf 516155) (lf 7822257252446690033710) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 8707800028486463782924) (lf 7449927751) (lf 7449927751)) (lf 3522847)) (node (node (lf 10537312397) (lf 105558217064464) (lf 10537312397) (lf 10537312397)) (node (lf 59928551710789) (lf 954865381221695546) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211047) (lf 129753781469226) (lf 7584211047) (lf 7584211047)) (lf 3359067))) (node (node (node (lf 872488965) (lf 878301993364799516) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 8043735265026314502172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045637) (lf 14966997074) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515480) (lf 7748569357542543196210) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1171471) (lf 116559171977268) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 927836086473228332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 666609716570521612) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 8117513262709334491216) (lf 1056889) (lf 1056889))) (node (node (lf 12282159251) (lf 756690501989793808) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 8043735274921919152174) (lf 581699) (lf 581699)) (node (lf 16711999657) (lf 111060607123476) (lf 16711999657) (lf 16711999657)) (lf 3424565)) (node (node (lf 1269903) (lf 1080980466318344208) (lf 1269903) (lf 1269903)) (node (lf 100344827939109294114947084) (lf 9150666030031676768320) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657395039200723052) (lf 120958225186866) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 783718705078321192) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 7084333443002902364200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990909030104334484) (lf 1004413780731969604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13946292525157864652858) (lf 8707746009480191049784) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 10035389081661512728588) (lf 1080963977066709046) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 106115288719529) (lf 864785691555921964) (lf 106115288719529) (lf 106115288719529)) (node (lf 876645) (lf 6789203536828359393292) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 6107144219) (lf 1116985074618007568) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 981890277923356724) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 9002893894868871446548) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 1581217) (lf 6420241642551826022428) (lf 1581217) (lf 1581217)) (node (lf 8781650092566125265038) (lf 7896161339924160348238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 13154058308) (lf 7718199347) (lf 7718199347)) (lf 3449251))) (node (node (node (lf 1812045835) (lf 1116999921246863400) (lf 1812045835) (lf 1812045835)) (node (lf 133603213631667) (lf 8855274917277769089064) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 9395339272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105589) (lf 7453376426261984362564) (lf 2105589) (lf 2105589))) (node (node (lf 12013756563) (lf 927847087293972544) (lf 12013756563) (lf 12013756563)) (node (lf 12550824107) (lf 7896161321232462676012) (lf 12550824107) (lf 12550824107)) (node (lf 1925315) (lf 7748515293456293724172) (lf 1925315) (lf 1925315)) (lf 3457297)) (node (node (lf 51129237020685) (lf 1080959575597105168) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081294923) (lf 1117010363385823284) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429734148749317144652) (lf 114360350015526) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293515)) (node (node (lf 56628540203047) (lf 7600842270470639566876) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618231379) (lf 122609640030216) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 129756331606096) (lf 66528305913909) (lf 66528305913909)) (lf 107213658325008)))) (node (node (node (node (lf 1204357) (lf 119859854393360) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 7822284264148849655836) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 12819251250) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 7748515314347014651954) (lf 16712130775) (lf 16712130775))) (node (node (lf 42334217707533) (lf 954858784151855150) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 8855419032465845207080) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 990889780730806280) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 9003002007648207601732) (lf 2056439) (lf 2056439))) (node (node (lf 14295408773) (lf 1080977173353726030) (lf 14295408773) (lf 14295408773)) (node (lf 1564859) (lf 864786791067549742) (lf 1564859) (lf 1564859)) (node (lf 2023655) (lf 990868890010189836) (lf 2023655) (lf 2023655)) (lf 3260709)) (node (node (lf 8117288054694580748428) (lf 1080969471201902608) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928551710733) (lf 963875879145537600) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194347) (lf 7748461266753439596586) (lf 16175194347) (lf 16175194347)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 89620667269148) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 6420241649148895789096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102762974726248130400632852) (lf 14765514844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872528070710259286072) (lf 8117513246216660074546) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5301739535) (lf 131952334995508) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 1080958476085526572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 7674611223571009454092) (lf 14832853149) (lf 14832853149)) (node (lf 1056833) (lf 1062964968028831826) (lf 1056833) (lf 1056833))) (node (node (lf 14429905047) (lf 864776894657298448) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 16175112361) (lf 120956211920916) (lf 16175112361) (lf 16175112361)) (lf 3522871)) (node (node (lf 1826967) (lf 6346436651858344083484) (lf 1826967) (lf 1826967)) (node (lf 12322785372643846045710) (lf 1080977167783411788) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1657395039200706640) (lf 108863999754296) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3441009))) (node (node (node (lf 13355901063) (lf 878301994170105896) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 864783491727261736) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1062972120760156228) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 7748542339243313807416) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 878307492936286266) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 8855301941074556616748) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 9002812825677532119052) (lf 942187) (lf 942187)) (lf 3482023)) (node (node (lf 10537361547) (lf 837764092583575568) (lf 10537361547) (lf 10537361547)) (node (lf 14430101703) (lf 116553870311476) (lf 14430101703) (lf 14430101703)) (node (lf 16040960235) (lf 8117504222524730900500) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 3557138473) (lf 7084324429206577840156) (lf 3557138473) (lf 3557138473)) (node (lf 62127843434573) (lf 9150666037728258162766) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662515) (lf 114362497499206) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 9597722763) (lf 837764099630121004) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 7822284270745919422504) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 936830091722391560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007277) (lf 7748542345840383574084) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 981890282822516800) (lf 1220629) (lf 1220629)) (node (lf 16845856939) (lf 9150566939844758159404) (lf 16845856939) (lf 16845856939)) (node (lf 8929278100447367282850) (lf 9002893890470824935436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 10478164982626875817996) (lf 5100699664) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410416439435) (lf 7822284278442500816950) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429720636300764741676) (lf 129753513033766) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3408207)) (node (node (lf 96218610196615) (lf 9150368772665060474908) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 134155384815624) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724904574675183108148) (lf 129756465823826) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 10939170832)))) (node (node (node (node (lf 1204359) (lf 136352529055760) (lf 1204359) (lf 1204359)) (node (lf 10994736881380184383498) (lf 9150449837458353291292) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 46734814781461) (lf 14966882372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 891810588660383794) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049483) (lf 1080959579020197934) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407757334) (lf 6862972516317008347180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 107758045659144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 8117504250012521594950) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 1080980471888609364) (lf 3691175955) (lf 3691175955)) (node (lf 1441187619047669792) (lf 927837185985052718) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911015) (lf 9003001976861882023948) (lf 16040911015) (lf 16040911015)) (lf 3326247)) (node (node (lf 188431) (lf 117653516156944) (lf 188431) (lf 188431)) (node (lf 59929625501773) (lf 7822347334334842257472) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943823) (lf 9002956957358282653738) (lf 16040943823) (lf 16040943823)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 927848736091652124) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 7084324435803647606824) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470319301) (lf 16376389748) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130745) (lf 8707854092572713254962) (lf 16712130745) (lf 16712130745))) (node (node (lf 11745222791) (lf 100066497495094) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 7600878308063751618604) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 108861046964236) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 1062970465587003480) (lf 17249018097) (lf 17249018097))) (node (node (lf 10738647188) (lf 774711497837576208) (lf 10738647188) (lf 10738647188)) (node (lf 11953940565911115702338) (lf 1116992771199516724) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 2040049) (lf 7305712375291212873748) (lf 2040049) (lf 2040049)) (lf 3506491)) (node (node (lf 1318945) (lf 7084306414808068325404) (lf 1318945) (lf 1318945)) (node (lf 131405666967755) (lf 1080980466318344268) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248952557) (lf 12348751928) (lf 17248952557) (lf 17248952557)) (lf 3539313))) (node (node (node (lf 22541129293829) (lf 92364077555752) (lf 22541129293829) (lf 22541129293829)) (node (lf 1071961176664227982) (lf 1080956277062271016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 1004417079669555274) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 8707800052675719594040) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570256915) (lf 954870335869190202) (lf 5570256915) (lf 5570256915)) (node (lf 16711622825) (lf 963864884029259820) (lf 16711622825) (lf 16711622825)) (node (lf 1990885) (lf 7674674273965792755724) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 14698111123) (lf 954857684640038928) (lf 14698111123) (lf 14698111123)) (node (lf 14430036103) (lf 136347495530548) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 9002956945263654748180) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 1315106069726691332) (lf 7895981168451274506268) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 62127843434513) (lf 122605478772744) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 114362765934666) (lf 16846315699) (lf 16846315699)) (lf 3383707))) (node (node (node (lf 11476787339) (lf 107213927055404) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 927833887450169384) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248486510676) (lf 12348489736) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1056891) (lf 9002920942854914785348) (lf 1056891) (lf 1056891))) (node (node (lf 46732801187861) (lf 1116999922857476160) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532077) (lf 954858784151732270) (lf 1532077) (lf 1532077)) (node (lf 7852564549) (lf 7674755338759085572108) (lf 7852564549) (lf 7852564549)) (lf 3391773)) (node (node (lf 10537361557) (lf 119852807651344) (lf 10537361557) (lf 10537361557)) (node (lf 1053955576127045770) (lf 954863182198439990) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726061) (lf 7231952430489609371686) (lf 15906726061) (lf 15906726061)) (lf 3162451)) (node (node (lf 127005875364007) (lf 927827290380206108) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410819158163) (lf 1062972117002059788) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 16375513176) (lf 16443662549) (lf 16443662549)) (lf 102265520603152))))) (node (node (node (node (node (lf 155653) (lf 13086851088) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 1116978477548339228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206032956583854226) (lf 122605479329812) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117027414004498644) (lf 7305739413381651562546) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7453250302387237781643) (lf 1080958479508570156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852204085) (lf 1116985074618302504) (lf 7852204085) (lf 7852204085)) (node (lf 67626072694859) (lf 14093533192) (lf 67626072694859) (lf 67626072694859)) (node (lf 974959) (lf 8117513256112264724548) (lf 974959) (lf 974959))) (node (node (lf 83418980840616371454885892) (lf 116561319460940) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1417373) (lf 8855256906177794457646) (lf 1417373) (lf 1417373)) (node (lf 1876165) (lf 9002920912068589207564) (lf 1876165) (lf 1876165)) (lf 3359007)) (node (node (lf 10805813389) (lf 1116992771199516688) (lf 10805813389) (lf 10805813389)) (node (lf 59928820162635) (lf 8855301948771138011194) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994218402152620) (lf 114360618450986) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408215))) (node (node (node (lf 1597587) (lf 783715955829489692) (lf 1597587) (lf 1597587)) (node (lf 129204227498123) (lf 1080949679992700956) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327403610181) (lf 13960208464) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393817) (lf 8117477217419641045042) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 94568470126730) (lf 105564055535668) (lf 94568470126730) (lf 94568470126730)) (node (lf 135802102669479) (lf 837764092583641132) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 134148203937800) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 1062960569982320714) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237127) (lf 1080983768276009050) (lf 1237127) (lf 1237127)) (node (lf 17248559289) (lf 1116988373153185838) (lf 17248559289) (lf 17248559289)) (node (lf 1974503) (lf 101165002326036) (lf 1974503) (lf 1974503)) (lf 3506479)) (node (node (lf 1564833) (lf 1080977167783411728) (lf 1564833) (lf 1564833)) (node (lf 59928551661581) (lf 8043744292016778559552) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855513644349823500462) (lf 114361155321906) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923))) (node (node (node (lf 1105927) (lf 1116999920441557020) (lf 1105927) (lf 1105927)) (node (lf 129753983303820) (lf 8043555127638289121320) (lf 129753983303820) (lf 129753983303820)) (node (lf 134705007206549) (lf 122607492595762) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 7748515317645549535288) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143082815497) (lf 963870386754863158) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023605) (lf 837764093791649836) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585337443753328672) (lf 120955675049996) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3219847)) (node (node (lf 1269787) (lf 927833887449874448) (lf 1269787) (lf 1269787)) (node (lf 15369674949) (lf 927847081589604404) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 882786896731209748) (lf 1925227) (lf 1925227)) (lf 3473729)) (node (node (lf 270353) (lf 8043537106642709839900) (lf 270353) (lf 270353)) (node (lf 8781650092566125297862) (lf 1080983764853276748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255348851) (lf 111063828348996) (lf 8255348851) (lf 8255348851)) (lf 3252619))) (node (node (node (lf 1188972292932182022) (lf 1080956280485314600) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11289920813158069854226) (lf 8855256902879259574312) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804116164807) (lf 1099000918718709842) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056429) (lf 1098979471933505592) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 105564055633984) (lf 14161191059) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 7896134299634698403884) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892547) (lf 7305793435686459179020) (lf 1892547) (lf 1892547)) (lf 3326221)) (node (node (lf 1286173) (lf 864786790262095888) (lf 1286173) (lf 1286173)) (node (lf 1712325) (lf 1080980466318344244) (lf 1712325) (lf 1712325)) (node (lf 9224444023324234301610) (lf 101166210285606) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162443)) (node (node (lf 30239321546759) (lf 6862972507520915324956) (lf 30239321546759) (lf 30239321546759)) (node (lf 16174948559) (lf 122608700391432) (lf 16174948559) (lf 16174948559)) (node (lf 66528306159669) (lf 115462680232016) (lf 66528306159669) (lf 66528306159669)) (lf 89620666875920)))) (node (node (node (node (lf 9518817189505810874372) (lf 116561319460880) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 3825541129) (lf 837755297698627612) (lf 3825541129) (lf 3825541129)) (node (lf 48933972369477) (lf 122606687289382) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 8707691962986127622194) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559941) (lf 95668450983982) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 9150539916047970631720) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 16375513096) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 1062957271447437380) (lf 2105583) (lf 2105583))) (node (node (lf 117108525670547) (lf 136352529055820) (lf 117108525670547) (lf 117108525670547)) (node (lf 516151) (lf 8043618181331607306286) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 945832893468000268) (lf 7986798663) (lf 7986798663)) (lf 3178789)) (node (node (lf 121506572181645) (lf 927847081589604368) (lf 121506572181645) (lf 121506572181645)) (node (lf 42336231399437) (lf 8855392020763685584954) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 134151828045866) (lf 7584211023) (lf 7584211023)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 837759151358033948) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810658) (lf 8855392004271011168284) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995510293) (lf 720959) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 8117504239017405317170) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973579) (lf 116561319460916) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651925158) (lf 954857684640104492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 91268860657676) (lf 6241755165) (lf 6241755165)) (node (lf 8658034753) (lf 990906273405534288) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642899) (lf 774704900767711248) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 1892521) (lf 114359142055956) (lf 1892521) (lf 1892521)) (lf 3359031)) (node (node (lf 1564827) (lf 1117009263874179088) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 954876376337989708) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171728) (lf 129754318340146) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3342701))) (node (node (node (lf 4765048839) (lf 92369915904040) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 783718699239850024) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 1004417079266902084) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056435) (lf 9002893914660080746552) (lf 2056435) (lf 2056435))) (node (node (lf 10035389081661512728584) (lf 1116992774085738550) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12953526455) (lf 7600923344060025405484) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 7305712370893166362636) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 6107127827) (lf 783720896249823248) (lf 6107127827) (lf 6107127827)) (node (lf 12027664488512300269574) (lf 1080969471201902644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 8117459186528457113620) (lf 7315742763) (lf 7315742763)) (lf 3178821)) (node (node (lf 1368227) (lf 774704901304713244) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 8855392031758801862734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 120959433146436) (lf 16577896691) (lf 16577896691)) (lf 3506553))) (node (node (node (lf 2885787659) (lf 783720904101576748) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 9150422822457658785832) (lf 133602945163411) (lf 133602945163411)) (node (lf 999917328870719638) (lf 801717702841434120) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105581) (lf 8707755023276515573828) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 927848738507571264) (lf 14161240211) (lf 14161240211)) (node (lf 12550824091) (lf 8043735273822407524396) (lf 12550824091) (lf 12550824091)) (node (lf 1925283) (lf 882782498684698636) (lf 1925283) (lf 1925283)) (lf 3490065)) (node (node (lf 10477894764999764770828) (lf 1116988373152940048) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291179273090748661770) (lf 1117012562409111604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144620) (lf 115459861659686) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342667)) (node (node (lf 10847144907794660253702) (lf 7822203199355556839452) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 102158438020456222141603906) (lf 14965997576) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316500) (lf 134154378182736) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 94568939094032)))) (node (node (node (node (lf 1335429) (lf 131952334995472) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 7896071240443822080028) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045651) (lf 14966734898) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 8707746006181656166450) (lf 16712130743) (lf 16712130743))) (node (node (lf 42334217805837) (lf 963865983540813870) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 9150666016837537234984) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675210) (lf 1062947375842476040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 9003074065242245660740) (lf 2056431) (lf 2056431))) (node (node (lf 117108525670533) (lf 1117005970372755534) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564855) (lf 7822284274044454305838) (lf 1564855) (lf 1564855)) (node (lf 1892551) (lf 1062926485121859596) (lf 1892551) (lf 1892551)) (lf 3309861)) (node (node (lf 270363) (lf 1116998268757737488) (lf 270363) (lf 270363)) (node (lf 51132727140421) (lf 981890277923455040) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 9002839863767970807850) (lf 16175194343) (lf 16175194343)) (lf 3375457))) (node (node (node (lf 106501) (lf 85767007789084) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 774711498374479912) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 14967079004) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710125068344) (lf 9002956961756329164850) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5301985295) (lf 878304194132918326) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 1116987273641361452) (lf 1515577) (lf 1515577)) (node (lf 14832803997) (lf 97865930522636) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 1098993765584666706) (lf 2105593) (lf 2105593))) (node (node (lf 12416376981) (lf 85767007469584) (lf 12416376981) (lf 12416376981)) (node (lf 1663171) (lf 864791188308672564) (lf 1663171) (lf 1663171)) (node (lf 2040037) (lf 129752305074196) (lf 2040037) (lf 2040037)) (lf 3359035)) (node (node (lf 1564815) (lf 6420223628153316507676) (lf 1564815) (lf 1564815)) (node (lf 12322920481182758551566) (lf 1117005965339246668) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194349) (lf 111063023042616) (lf 16175194349) (lf 16175194349)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 837761900606865448) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 92364077432872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 1098986074036666436) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 8707773031077955321912) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 102265520750650) (lf 3422724115) (lf 3422724115)) (node (lf 12953526441) (lf 9150449846254446313516) (lf 12953526441) (lf 12953526441)) (node (lf 13060808272824844976194) (lf 7231952416195958210572) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3383707)) (node (node (lf 12550643867) (lf 864785690750451728) (lf 12550643867) (lf 12550643867)) (node (lf 15503843527) (lf 117653516156980) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 9002947938064399990804) (lf 16846266603) (lf 16846266603)) (lf 3293509)) (node (node (lf 3020234757) (lf 774704902915325980) (lf 3020234757) (lf 3020234757)) (node (lf 44535523155985) (lf 9150666041026793046100) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880275) (lf 13288276038) (lf 16577880275) (lf 16577880275)) (lf 3309947))) (node (node (node (lf 10403029131) (lf 864785697394393132) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376418857106) (lf 8043645199630836695080) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973401685) (lf 11140382728) (lf 5973401685) (lf 5973401685)) (node (lf 2007261) (lf 909834882774548548) (lf 2007261) (lf 2007261))) (node (node (lf 29139004465171) (lf 981891934036115520) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816351084699) (lf 9150666019036560490540) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 7453376395475658784780) (lf 7852630117) (lf 7852630117)) (lf 3293461)) (node (node (lf 10478164980977407000588) (lf 113254932578320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129206509461643) (lf 8043645207327418089526) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429734148748914294828) (lf 134151559610406) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3457359)) (node (node (lf 127005338443943) (lf 819740897712701468) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092925651) (lf 12818939916) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724918087123332661300) (lf 134154512400466) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 13086654480)))) (node (node (node (node (lf 1597575) (lf 756694358065217564) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 927827290380402716) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158293) (lf 14966898758) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 8117459203021131530290) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 1080971124630487086) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957927) (lf 7084333445201925619756) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1098986069003108360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 8117504252211544850506) (lf 2023647) (lf 2023647))) (node (node (lf 5838659603) (lf 1117009268907638868) (lf 5838659603) (lf 5838659603)) (node (lf 11806492703664705568800) (lf 954858784151928878) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 9003074034455920082956) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 10551816850932691550222) (lf 119852807847952) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 51132727140365) (lf 8855365002464456196160) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943791) (lf 101167015591986) (lf 16040943791) (lf 16040943791)) (lf 3490145))) (node (node (node (lf 565253) (lf 954870333855924252) (lf 565253) (lf 565253)) (node (lf 7315234829) (lf 774711499985092648) (lf 7315234829) (lf 7315234829)) (node (lf 117112149942421) (lf 882810542271004722) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018101) (lf 9003001997752602951730) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892706439) (lf 107214598144054) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558569) (lf 7822239236948668891180) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 111060070252556) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 1098999263142838360) (lf 17249018049) (lf 17249018049))) (node (node (lf 101165808402580) (lf 783718697226534928) (lf 101165808402580) (lf 101165808402580)) (node (lf 11953868503918561476612) (lf 864793387331960884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712081577) (lf 7674647256766074994708) (lf 16712081577) (lf 16712081577)) (lf 3350935)) (node (node (lf 2214830097) (lf 756690504405811228) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300559) (lf 1117009263874179148) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177937) (lf 120958627840056) (lf 16175177937) (lf 16175177937)) (lf 3178869))) (node (node (node (lf 9740061023700435124228) (lf 107213658619944) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 1116985074618105896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788998) (lf 122609103208522) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16846119099) (lf 9002947957855609290808) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 963877535123947578) (lf 5570453523) (lf 5570453523)) (node (lf 1116998273120780456) (lf 981879282807177260) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876163) (lf 7748461250260765179916) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 12550627467) (lf 981879282806915088) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 954876376337989684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 990873288056700948) (lf 16040943787) (lf 16040943787)) (lf 3227975)) (node (node (lf 1315106070263562244) (lf 8043555121041219354652) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 7583965261) (lf 122606686879752) (lf 7583965261) (lf 7583965261)) (node (lf 16309182643) (lf 13556711498) (lf 16309182643) (lf 16309182643)) (lf 3408255))) (node (node (node (lf 13624270987) (lf 927836092177694764) (lf 13624270987) (lf 13624270987)) (node (lf 3557187605) (lf 954855485617045544) (lf 3557187605) (lf 3557187605)) (node (lf 1794139) (lf 13153894408) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 8117504248913009967172) (lf 1056887) (lf 1056887))) (node (node (lf 10182836931262867980292) (lf 113260637044812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1532061) (lf 1080959575597154350) (lf 1532061) (lf 1532061)) (node (lf 958565) (lf 7748542315054057996300) (lf 958565) (lf 958565)) (lf 3440925)) (node (node (lf 10537361549) (lf 131948911951888) (lf 10537361549) (lf 10537361549)) (node (lf 1053962173196812426) (lf 1116992771199696950) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177957) (lf 8117504232420335550502) (lf 16175177957) (lf 16175177957)) (lf 3277139)) (node (node (lf 6715398561535624495238) (lf 954848888547082268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361377491) (lf 12819005460) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 129757136912476) (lf 16712114405) (lf 16712114405)) (lf 107214866432016))))) (node (node (node (node (node (lf 90119) (lf 113260637044752) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 7084369465202851627036) (lf 1384489) (lf 1384489)) (node (lf 8929206034056095482002) (lf 1099000914557960212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 7453313365971596410930) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 95668450787374) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 8855364989270316662824) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765561280206010400794) (lf 720904) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 14093889000144529899582) (lf 8707809066472044118084) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10182981059645553156100) (lf 117660831105100) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105565599924380) (lf 7084387489496965791790) (lf 105565599924380) (lf 105565599924380)) (node (lf 15906676933) (lf 936825694213242892) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 121506840682637) (lf 864793387331960848) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535388921869) (lf 9150449853951027707962) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 11409227818) (lf 1957999) (lf 1957999)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 89620667072540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 1116978477548535836) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972254741) (lf 14966980688) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926621122649) (lf 8707773027779420438578) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 774704907278172292) (lf 10939367476) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669463) (lf 864785690750517292) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398294557) (lf 81373255860236) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 8707854105766852788298) (lf 2105473) (lf 2105473))) (node (node (lf 1499287) (lf 1117012567442522202) (lf 1499287) (lf 1499287)) (node (lf 1153027620231119008) (lf 7822347324439237607470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175128745) (lf 107762072190996) (lf 16175128745) (lf 16175128745)) (lf 3162419)) (node (node (lf 1826977) (lf 1117005965339246608) (lf 1826977) (lf 1826977)) (node (lf 59929625468941) (lf 8855401031261475225664) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 115460666966066) (lf 1974385) (lf 1974385)) (lf 3178861))) (node (node (node (lf 1543577607) (lf 774711505823563816) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 8855211866882985787432) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 1099000916571226162) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 882806687940509752) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 963877534855512118) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279119913) (lf 7822257251347178405932) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585337443753263136) (lf 129751768203276) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3260675)) (node (node (lf 1946378259) (lf 963862685005709328) (lf 1946378259) (lf 1946378259)) (node (lf 14295801989) (lf 954868679756480564) (lf 14295801989) (lf 14295801989)) (node (lf 7449976939) (lf 8117450179329202356244) (lf 7449976939) (lf 7449976939)) (lf 3506497)) (node (node (lf 532513) (lf 8855193845887406506012) (lf 532513) (lf 532513)) (node (lf 8191291231262545068174) (lf 1117012562409111628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 114362363281476) (lf 7852679251) (lf 7852679251)) (lf 3408249))) (node (node (node (lf 1188972292932182020) (lf 1080971124227833896) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11289920815357093109778) (lf 9150404808059149271080) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 135804116164759) (lf 134155384815704) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056413) (lf 8707854095871248138296) (lf 2056413) (lf 2056413))) (node (node (lf 12013723795) (lf 105558217089088) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 8855364991469339918380) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892515) (lf 7453367388276404027404) (lf 1892515) (lf 1892515)) (lf 3375377)) (node (node (lf 51129237069845) (lf 95662612267024) (lf 51129237069845) (lf 51129237069845)) (node (lf 13960265924) (lf 1117009263874179124) (lf 13960265924) (lf 13960265924)) (node (lf 1941613) (lf 107763280150566) (lf 1941613) (lf 1941613)) (lf 3195211)) (node (node (lf 56628540153895) (lf 7084333436405832597532) (lf 56628540153895) (lf 56628540153895)) (node (lf 16107839694) (lf 122608834625544) (lf 16107839694) (lf 16107839694)) (node (lf 66528306045013) (lf 13959364688) (lf 66528306045013) (lf 66528306045013)) (lf 107212852920336)))) (node (node (node (node (lf 1106053) (lf 117658683621392) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 864776895462899740) (lf 12416524455) (lf 12416524455)) (node (lf 64327403610195) (lf 12819185706) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 9002839868166017318962) (lf 16712130803) (lf 16712130803))) (node (node (lf 24740957921293) (lf 107214061273134) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772796967) (lf 8855401018067335692328) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 936846584397053960) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105567) (lf 1098986069003272260) (lf 2105567) (lf 2105567))) (node (node (lf 10537312389) (lf 981897979403911246) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 8855274920576303972398) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 8707809035685718540300) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 14832345237) (lf 954868679756480528) (lf 14832345237) (lf 14832345237)) (node (lf 59929625469003) (lf 927847081589702720) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 8117369126630537445418) (lf 7584210991) (lf 7584210991)) (lf 3539291))) (node (node (node (lf 73733) (lf 864780749122306076) (lf 73733) (lf 73733)) (node (lf 8633859947400709554314) (lf 9150539909450900865052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045589) (lf 1564760) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 8707800049377184710706) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1140973575) (lf 117660831105076) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651925142) (lf 963864884029063212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839352759550854397980) (lf 6567788564747913576460) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1056881) (lf 8707854109065387671632) (lf 1056881) (lf 1056881))) (node (node (lf 12282159239) (lf 783712100156669968) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 9150539919346505515054) (lf 680003) (lf 680003)) (node (lf 16712081637) (lf 115458653700116) (lf 16712081637) (lf 16712081637)) (lf 3424567)) (node (node (lf 1237135) (lf 1117010363385823248) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 963883575726948428) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242064) (lf 134152364916786) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 107213658423336) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 7822203205952626606120) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098995421161226388) (lf 1004418178778546244) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056427) (lf 7453376419664914595896) (lf 2056427) (lf 2056427))) (node (node (lf 10035389081661512712200) (lf 1116999922186387510) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 136902151184567) (lf 7822284272944942678060) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 7674647252368028483596) (lf 876647) (lf 876647)) (lf 3326211)) (node (node (lf 6107389979) (lf 94561490010128) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106338197510) (lf 1116998268757737524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266891) (lf 8117477200926966628372) (lf 8255266891) (lf 8255266891)) (lf 3195205)) (node (node (lf 1400995) (lf 6715389547731715719196) (lf 1400995) (lf 1400995)) (node (lf 1712209) (lf 9150539936938691559502) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 129755526299716) (lf 16846332147) (lf 16846332147)) (lf 3539321))) (node (node (node (lf 5033271307) (lf 94568939159596) (lf 5033271307) (lf 5033271307)) (node (lf 837769598262853778) (lf 864783492532666408) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951382) (lf 882782497342062600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105565) (lf 9002902928456405270596) (lf 2105565) (lf 2105565))) (node (node (lf 14161436819) (lf 954870336271843392) (lf 14161436819) (lf 14161436819)) (node (lf 16845856947) (lf 9150539918246993887276) (lf 16845856947) (lf 16845856947)) (node (lf 1990851) (lf 8117450174931155845132) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 85837127537679366701088780) (lf 100059182432272) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233316286277107722) (lf 1117024657037197364) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016382146554406048989228) (lf 11140792358) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391821)) (node (node (lf 10847144912192706764806) (lf 7895990175650529263644) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 102158438002440724053245970) (lf 120959097602056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724918087124272185396) (lf 14093582418) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 107213926793232)))) (node (node (node (node (lf 1597573) (lf 131954482479120) (lf 1597573) (lf 1597573)) (node (lf 32438747488267) (lf 8043645193033766928412) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995624981) (lf 12819300408) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 9002893911361545863218) (lf 16577880279) (lf 16577880279))) (node (node (lf 81000834017446539126980612) (lf 963877534318641198) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855654) (lf 783720896652492844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 1098976173398310920) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 8707773038774536716358) (lf 2056415) (lf 2056415))) (node (node (lf 954848892909928580) (lf 963886881576763476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564847) (lf 8855301942174068244526) (lf 1564847) (lf 1564847)) (node (lf 1892519) (lf 1098955282677694476) (lf 1892519) (lf 1892519)) (lf 3326245)) (node (node (lf 270351) (lf 113254932774928) (lf 270351) (lf 270351)) (node (lf 59928820162629) (lf 1080969471202000960) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194319) (lf 9002902914162754109482) (lf 16175194319) (lf 16175194319)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 107212853313564) (lf 4630618117) (lf 4630618117)) (node (lf 3020251149) (lf 6715389554328785485864) (lf 3020251149) (lf 3020251149)) (node (lf 134705007206611) (lf 15839256684) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130805) (lf 990889780731117618) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510666338460) (lf 101164465455116) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105585) (lf 9003002015344788996178) (lf 2105585) (lf 2105585))) (node (node (lf 12416458901) (lf 954848888546885648) (lf 12416458901) (lf 12416458901)) (node (lf 1728707) (lf 954863182198259764) (lf 1728707) (lf 1728707)) (node (lf 16711983273) (lf 134150351650836) (lf 16711983273) (lf 16711983273)) (lf 3391803)) (node (node (lf 1826959) (lf 756690502795198492) (lf 1826959) (lf 1826959)) (node (lf 12322920481182758518798) (lf 963886874261880908) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192107217) (lf 114361557975096) (lf 132507192107217) (lf 132507192107217)) (lf 3482023))) (node (node (node (lf 891803995751956615) (lf 864783498371137576) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1071961176664260774) (lf 954855485616848936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 1099000917779185732) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315707) (lf 7748569360841078079544) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 927843788759089210) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184553) (lf 927836086473424940) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892581) (lf 7305739392490930634764) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 14698127515) (lf 94563100622864) (lf 14698127515) (lf 14698127515)) (node (lf 13893165191) (lf 119852807847988) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 945837291514511380) (lf 15906726091) (lf 15906726091)) (lf 3342661)) (node (node (lf 1315079681447624708) (lf 7600833263271384809500) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 7583965263) (lf 122607492390962) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 129755660517446) (lf 16577880243) (lf 16577880243)) (lf 3416479))) (node (node (node (lf 11476770955) (lf 878307491996762156) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 8855301938875533361192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901719) (lf 11408850952) (lf 8120901719) (lf 8120901719)) (node (lf 1941725) (lf 8117477227315245695044) (lf 1941725) (lf 1941725))) (node (node (lf 46731190509587) (lf 1080969474624847936) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227823600260169882) (lf 864786790262145070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 8707754992490189996044) (lf 7315693637) (lf 7315693637)) (lf 3326229)) (node (node (lf 10478164982626875768844) (lf 116553870114832) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1053962173398212802) (lf 8855301946572114755638) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177963) (lf 6789203551122010554406) (lf 16175177963) (lf 16175177963)) (lf 3490127)) (node (node (lf 100616656707719) (lf 864776894657495068) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211795902611) (lf 1004410478438940684) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114419) (lf 14764703832) (lf 16712114419) (lf 16712114419)) (lf 100066497314832)))) (node (node (node (node (lf 1204363) (lf 774708756574732316) (lf 1204363) (lf 1204363)) (node (lf 96218878664843) (lf 954848888547278876) (lf 96218878664843) (lf 96218878664843)) (node (lf 51133264076869) (lf 13557555274) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 9002902918560800620594) (lf 16577650871) (lf 16577650871))) (node (node (lf 774704907278172292) (lf 1116988373153112110) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107957911) (lf 7822203208151649861676) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 990906273405468680) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 8707800062571324244042) (lf 2023615) (lf 2023615))) (node (node (lf 5838659591) (lf 981902379597906006) (lf 5838659591) (lf 5838659591)) (node (lf 1441222253865320480) (lf 963865983540887598) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781927) (lf 91269397528596) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 1319067) (lf 131948912148496) (lf 1319067) (lf 1319067)) (node (lf 59928820162573) (lf 8043735284817523802176) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 107764085456946) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 963877533110681628) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 7600833269868454576168) (lf 11611234445) (lf 11611234445)) (node (lf 134704470319253) (lf 1004410480989077554) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283577) (lf 7305793459875714990136) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892968591) (lf 927841589735833654) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 8855256905078282829868) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241853521) (lf 114358605185036) (lf 6241853521) (lf 6241853521)) (node (lf 17248952513) (lf 1099008059235991640) (lf 17248952513) (lf 17248952513))) (node (node (lf 12349259924) (lf 92362466721808) (lf 12349259924) (lf 12349259924)) (node (lf 11953940561512599404548) (lf 102259682132020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1974441) (lf 7748434233061047418900) (lf 1974441) (lf 1974441)) (lf 3375425)) (node (node (lf 4362346525) (lf 7600815248872875294748) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 981902372551442508) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248952529) (lf 129754720993336) (lf 17248952529) (lf 17248952529)) (lf 3277173))) (node (node (node (lf 1188959098322862084) (lf 954870334661230632) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 1062972121162809418) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846332141) (lf 945857082723811384) (lf 16846332141) (lf 16846332141))) (node (node (lf 10134659219) (lf 981886984287633466) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1080958476085723180) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 8117396131735627300876) (lf 1876131) (lf 1876131)) (lf 3178765)) (node (node (lf 14698111115) (lf 1080958476085461008) (lf 14698111115) (lf 14698111115)) (node (lf 14027382981) (lf 1080977167783411764) (lf 14027382981) (lf 14027382981)) (node (lf 16846250187) (lf 8707854076080038838292) (lf 16846250187) (lf 16846250187)) (lf 3260743)) (node (node (lf 1315106070263595012) (lf 8855211860285916020764) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 5436448785) (lf 1564680) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 120959835799626) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))) (node (node (node (lf 11476885643) (lf 954870334929666092) (lf 11476885643) (lf 11476885643)) (node (lf 7852171315) (lf 963862685006004264) (lf 7852171315) (lf 7852171315)) (node (lf 51133398278219) (lf 13288128520) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 8707800059272789360708) (lf 1056879) (lf 1056879))) (node (node (lf 10182981046450943836164) (lf 113262784528460) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953428125) (lf 1116988373152989230) (lf 12953428125) (lf 12953428125)) (node (lf 827461) (lf 909804096448970764) (lf 827461) (lf 827461)) (lf 3473693)) (node (node (lf 14832345243) (lf 136347495333904) (lf 14832345243) (lf 14832345243)) (node (lf 8634058124478159274122) (lf 9150539923744552026166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057823917) (lf 101166478721066) (lf 132507057823917) (lf 132507057823917)) (lf 3293523)) (node (node (lf 8486322024707362447522) (lf 963856087936040988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8929206034056162730178) (lf 1004400583371014164) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114389) (lf 134155183489116) (lf 16712114389) (lf 16712114389)) (lf 105564055535632))))) (node (node (node (node (node (lf 155655) (lf 113262784528400) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 819740899189112860) (lf 3825541159) (lf 3825541159)) (node (lf 1744981) (lf 12819152934) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 7674674294856513683506) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559947) (lf 864786796906020910) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852171285) (lf 7896161319033439420456) (lf 7852171285) (lf 7852171285)) (node (lf 12765696388745191374874) (lf 14764703752) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105595) (lf 9002956971651933814852) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 131952334995532) (lf 10537312403) (lf 10537312403)) (node (lf 532543) (lf 837765193303277614) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 8117504218126684389388) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 14832378013) (lf 102259682131984) (lf 14832378013) (lf 14832378013)) (node (lf 51132458688581) (lf 927843783054819386) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 120957688315946) (lf 7584211051) (lf 7584211051)) (lf 3277145))) (node (node (node (lf 1089541) (lf 107212853116956) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 7896161312436369653788) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610133) (lf 14094426194) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305946681) (lf 9002920932959310135346) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 94568470126724) (lf 13086851124) (lf 94568470126724) (lf 94568470126724)) (node (lf 135801968418983) (lf 94563100688428) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820749) (lf 7674512144379207122956) (lf 6241820749) (lf 6241820749)) (node (lf 8658034801) (lf 9003074068540780544074) (lf 8658034801) (lf 8658034801))) (node (node (lf 1761431) (lf 1117024662070427760) (lf 1761431) (lf 1761431)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 2040039) (lf 108861583835156) (lf 2040039) (lf 2040039)) (lf 3391797)) (node (node (lf 1269911) (lf 963886874261880848) (lf 1269911) (lf 1269911)) (node (lf 100344237589254090412032012) (lf 8855419045659984740416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132323242064) (lf 11946098738) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3244397))) (node (node (node (lf 2617319431) (lf 774711499381112872) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 9150359772062875484200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1098999269653364932) (lf 1098983324787834936) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8255135803) (lf 8117450199120411656248) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389073414974177288) (lf 981891933365026870) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023593) (lf 8855274919476792344620) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585337443484827680) (lf 134149814779916) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3285391)) (node (node (lf 3959660571) (lf 1080956277062172688) (lf 3959660571) (lf 3959660571)) (node (lf 1026937276495052932) (lf 963875879145439284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255283307) (lf 8707745989688981749780) (lf 8255283307) (lf 8255283307)) (lf 3522881)) (node (node (lf 1319069) (lf 9150341751067296202780) (lf 1319069) (lf 1319069)) (node (lf 8781650092566125297806) (lf 1117024657037197388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 115461874925636) (lf 7852679219) (lf 7852679219)) (lf 3424633))) (node (node (node (lf 1138699) (lf 1116985077504344104) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 7084387486198430908456) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 666609712007053320) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985325) (lf 9003074058645175894072) (lf 17248985325) (lf 17248985325))) (node (node (lf 14161207443) (lf 107215269232704) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 9150512896649229615148) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 7674728317161321299980) (lf 1990891) (lf 1990891)) (lf 3408145)) (node (node (lf 51129237069837) (lf 954858784151683088) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663051) (lf 981902372551442484) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 108862791794726) (lf 62129722466349) (lf 62129722466349)) (lf 3244363)) (node (node (lf 30239724199943) (lf 783712102170083356) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728595) (lf 115461539381256) (lf 1728595) (lf 1728595)) (node (lf 66528306044981) (lf 120960238452816) (lf 66528306044981) (lf 66528306044981)) (lf 92369915805712)))) (node (node (node (node (lf 1138821) (lf 119857706909712) (lf 1138821) (lf 1138821)) (node (lf 12349415590) (lf 7600923335263932383260) (lf 12349415590) (lf 12349415590)) (node (lf 48933972369429) (lf 122606955724842) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 7305793456577180106802) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143965709) (lf 954858789453594670) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239992635415) (lf 9150548923247225389096) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 945853783786012680) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 8707854102468317904964) (lf 2105535) (lf 2105535))) (node (node (lf 14295474325) (lf 1080977171206242382) (lf 14295474325) (lf 14295474325)) (node (lf 1581247) (lf 9150422825756193669166) (lf 1581247) (lf 1581247)) (node (lf 1958119) (lf 9002956940865608237068) (lf 1958119) (lf 1958119)) (lf 3227941)) (node (node (lf 14832345229) (lf 981890277923356688) (lf 14832345229) (lf 14832345229)) (node (lf 51132458688525) (lf 954868679756578880) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 7305739408983605051434) (lf 7449731119) (lf 7449731119)) (lf 3178845))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 8043744272225569259548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 1826904) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466033208) (lf 9002947954557074407474) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3154255887) (lf 119859854393396) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 981879282806980652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 93467883945996) (lf 14832853205) (lf 14832853205)) (node (lf 8657969217) (lf 990907372917162066) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429642887) (lf 85765396856848) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 1974501) (lf 9932832788) (lf 1974501) (lf 1974501)) (lf 3506487)) (node (node (lf 1564823) (lf 1117024657037197328) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 981897974504865868) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723024) (lf 107764488110136) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 819747502097350696) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 819747494782468136) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653250196) (lf 122608700555332) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056411) (lf 7674755362948341383224) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 864793393975787578) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 8043645201829859950636) (lf 12416639145) (lf 12416639145)) (node (lf 942183) (lf 7748434228663000907788) (lf 942183) (lf 942183)) (lf 3350935)) (node (node (lf 10537361555) (lf 819749693805658128) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504384708614) (lf 113254932774964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 8707773011286746021908) (lf 7181262891) (lf 7181262891)) (lf 3227973)) (node (node (lf 1466531) (lf 6862963500321660567580) (lf 1466531) (lf 1466531)) (node (lf 5436465229) (lf 9150548944137946316878) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 134153572876356) (lf 16443662547) (lf 16443662547)) (lf 3187075))) (node (node (node (lf 5033517067) (lf 819749701120606252) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322978) (lf 7600923341861002149928) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553853078) (lf 9932275720) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443613405) (lf 7674755369545411149892) (lf 16443613405) (lf 16443613405))) (node (node (lf 7748434236364146507923) (lf 963877535526600768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 9150548925446248644652) (lf 12550758555) (lf 12550758555)) (node (lf 1990819) (lf 8707745985290935238668) (lf 1990819) (lf 1990819)) (lf 3178773)) (node (node (lf 10478164982626875818004) (lf 105557411659792) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129207314800843) (lf 864791189114060854) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749316948012) (lf 120957419880486) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3359055)) (node (node (lf 100617059377319) (lf 8855220867485170778140) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020455122562727954) (lf 129757338238984) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 120960372670546) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 95668450738192)))) (node (node (node (node (lf 1138823) (lf 136350381572112) (lf 1138823) (lf 1138823)) (node (lf 10994736874783114616842) (lf 8855301932278463594524) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 64327135158341) (lf 13154902084) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 7453376416366379712562) (lf 16577880247) (lf 16577880247))) (node (node (lf 81000834017453136196747268) (lf 981880387217866798) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407855638) (lf 6715398563727063498796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 945863679390810120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 9002920943954426413126) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 981901280086278228) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 9150449847353957941294) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 8707854071681992327180) (lf 16040911047) (lf 16040911047)) (lf 3309863)) (node (node (lf 221199) (lf 116553870311440) (lf 221199) (lf 221199)) (node (lf 44535388872717) (lf 1116998268757835840) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 8707800044979138199594) (lf 16175194287) (lf 16175194287)) (lf 3440993))) (node (node (node (lf 172037) (lf 927831143905607708) (lf 172037) (lf 172037)) (node (lf 7315234859) (lf 6862963506918730334248) (lf 7315234859) (lf 7315234859)) (node (lf 121510330785941) (lf 16376127604) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554745) (lf 1098976173398622258) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813353) (lf 819749695282135084) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 107761535320076) (lf 1827035) (lf 1827035)) (node (lf 2105537) (lf 9003074072938827055186) (lf 2105537) (lf 2105537))) (node (node (lf 101165808402580) (lf 1116978477548142608) (lf 101165808402580) (lf 101165808402580)) (node (lf 1613893) (lf 1080963973643681844) (lf 1613893) (lf 1613893)) (node (lf 1876137) (lf 6789203541226405904404) (lf 1876137) (lf 1876137)) (lf 3440955)) (node (node (lf 8191210140627507527822) (lf 6715371533333206204444) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858300615) (lf 981901273039798348) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 115461069619256) (lf 16175194321) (lf 16175194321)) (lf 3506545))) (node (node (node (lf 22541129293831) (lf 92369916100648) (lf 22541129293831) (lf 22541129293831)) (node (lf 1071961176664260750) (lf 963862685005807656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 122608834773062) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250203) (lf 8117504242315940200504) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570224147) (lf 954865386523361338) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 954857684640301100) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 7453313345080875483148) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 12550627475) (lf 927836086473162768) (lf 12550627475) (lf 12550627475)) (node (lf 15503909063) (lf 131948912148532) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 8117513229723985657876) (lf 15906726059) (lf 15906726059)) (lf 3162439)) (node (node (lf 1315106070263595048) (lf 7822194192156302082076) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 5436465169) (lf 122604941836296) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 134153707094086) (lf 16846315731) (lf 16846315731)) (lf 3359103))) (node (node (node (lf 13624254603) (lf 94568939356204) (lf 13624254603) (lf 13624254603)) (node (lf 3825639475) (lf 9150449844055423057960) (lf 3825639475) (lf 3825639475)) (node (lf 8120901717) (lf 11945787400) (lf 8120901717) (lf 8120901717)) (node (lf 1153058959936815324) (lf 8707773037675025088580) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 29139004465157) (lf 1080971125838446656) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581243) (lf 95662612316206) (lf 1581243) (lf 1581243)) (node (lf 893029) (lf 9002902897670079692812) (lf 893029) (lf 893029)) (lf 3375389)) (node (node (lf 86322065875085) (lf 117653515960336) (lf 86322065875085) (lf 86322065875085)) (node (lf 981897982089117834) (lf 9150449851752004452406) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057873069) (lf 8707664934791293583398) (lf 132507057873069) (lf 132507057873069)) (lf 3539279)) (node (node (lf 100617059360903) (lf 85767007666204) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361361107) (lf 1004417075508805644) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 15838576728) (lf 136905641320661) (lf 136905641320661)) (lf 107214597963792)))) (node (node (node (node (lf 1335435) (lf 774704902311346204) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 963856087936237596) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672078421) (lf 14966931530) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 7674755359649806499890) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771370446980) (lf 1116999921649516590) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669491) (lf 8043564137036567134252) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869909) (lf 115454627168264) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 8707809069770579001418) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 1080981569252753494) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 981880382318805038) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 93468420816916) (lf 15503777959) (lf 15503777959)) (lf 3359023)) (node (node (lf 1319063) (lf 136347495530512) (lf 1319063) (lf 1319063)) (node (lf 59929625468997) (lf 8855392024062220468288) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 108863597101106) (lf 16040911023) (lf 16040911023)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 981891931620196380) (lf 13221601413) (lf 13221601413)) (node (lf 15906218155) (lf 7822194198753371848744) (lf 15906218155) (lf 15906218155)) (node (lf 134705007206597) (lf 1004411580500721714) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114361) (lf 7453367412465659838520) (lf 16712114361) (lf 16712114361))) (node (node (lf 927837190347636870) (lf 954863187500105782) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524279136297) (lf 9150404810258172526636) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585337443753328720) (lf 115458116829196) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3162371)) (node (node (lf 12349341846) (lf 864783491727163408) (lf 12349341846) (lf 12349341846)) (node (lf 11953940565910645915652) (lf 1116994970222805044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2039977) (lf 7453367392674450538516) (lf 2039977) (lf 2039977)) (lf 3408193)) (node (node (lf 270365) (lf 7822176177757792567324) (lf 270365) (lf 270365)) (node (lf 131405666967695) (lf 1080981565829988428) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731837136) (lf 134152767569976) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3309941))) (node (node (node (lf 9740061023700435124228) (lf 963862690173468712) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 819747496258879528) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104419557713690646) (lf 1062972121565462608) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846332125) (lf 8117513249515194957880) (lf 16846332125) (lf 16846332125))) (node (node (lf 10403094675) (lf 1080966176089964602) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1116987273641558060) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 14698373275) (lf 1116987273641295888) (lf 14698373275) (lf 14698373275)) (node (lf 1630405) (lf 963886874261880884) (lf 1630405) (lf 1630405)) (node (lf 16846250155) (lf 93469628776486) (lf 16846250155) (lf 16846250155)) (lf 3293511)) (node (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 62127843418129) (lf 1826824) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 129755928952906) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 13624369291) (lf 963877534184423468) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 981877083783921704) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978123) (lf 13556596744) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007735) (lf 9002947964452679057476) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645553156114) (lf 116559171977292) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1581229) (lf 819750794793762862) (lf 1581229) (lf 1581229)) (node (lf 1941733) (lf 8117477196528920117260) (lf 1941733) (lf 1941733)) (lf 3490077)) (node (node (lf 88521223348365) (lf 864791188308672528) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535388921925) (lf 9150666024534118629430) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 107763548586026) (lf 16175177901) (lf 16175177901)) (lf 3342675)) (node (node (lf 8486285992611741450374) (lf 981870486713958428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8043744303020015894674) (lf 1004410478975811604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 134156257230956) (lf 136905641205973) (lf 136905641205973)) (lf 107215269134352))))))
set_option maxRecDepth 524288 in
private def p28389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72c1504b6980821da259cc117024a049c5b48b389ffb14541004b6996d2182c14c4ffb81c604527fcc039067d3fde7c4833e8de71e4437981009feb049c09c472d8f921cb27f9c12505b604f27f8c1c702713fbe2f7833f1fdb1d4c3df4feb81a63efa7f4cf8b0f7d3f9e0268fdb03fd3f9628283469fc715d42bd84f09fc305742b94fdf8d4609440db4fdd80a6147c1ad4fdb817202d4012433f864e0cfa7ecc4e3003607fa7ebc3130c2604941564fd58d62130a7b4c3db1ed1350e6a1840d084e108c6a04d439faa106c20b8d429fab35542178e8088030cd42004fd3824e3eea7e8c1bd028e05ba7e7c1bf0f3e05bc380c7490e013ede0e28fb69f9b053432383e9090d3f2e2c9859109e13f26189812505513f1e3cb87c78f921f1a7e2c1bf0952130a7e1c5150a81340e1c483a31a0535266a48e8d081e3a1a7e0c6890d2219da7dfc327007204047c4833e8803176c2004fbd866a0cbc2264fbb897218641ab846e9f73373c69a84191be5100607684009f6f1ac42618f3306393ed6199856109e13ece0ce81a7026d3ec607184029f5f12dc25c83fc9f5b147428c86a29f570cd407184009e4b1ad47924fa9866a100236cc7910db13e9e09282ae9f4b072c28a81fc8ec702bc185858d0d5a0f847a185af0e3f1d8c38f4fa3815e09227d0c561010208ba12cc31504b13e7e2cf859b09e111e6229847886770c9c19d4f9184723e427cecf9d1f3e33b41c48d169f3f3e747cf838719dd3e7e1c68f9d9a0233fc1cf8ce49efb0e6c1cb83851ce91b762a5806b1efa08643b286dc9f3731e40628cb49f33049c2364f97871e0e2c7474f95833a069c09c4f9389ea0d027c8c3a309ea152c193806b006a086438d83408ea71e443a94f8f833a069c09f4f8d81aa00dc143841b1de23be27c5c7910de53e263aa86f58e761bd2369c51f0da53e1e07c816e9f0b13fc28a8f529f0711dc2614f818b1a0c3405782469eff1ab41f084c49efb01ac789421789ee152c0358f0b042e3dee3b2870a9ef3171c21380d30202098c377c7250ddd3dde7a986b30d453dd631c86410d453dce03782168e4b1f3c3924f7189f613dc74941418412359209ec13d033e05027b7c0ed08090a5e18582968e9b00bc19e805d0daf1b5c3a6431f860e0c7a7b6c02f067909ae14d86d282530094094826b05593dae03b83769ed30f841ea89949ecf0c1c3568f311e863d9639e8f638fb21c7a7b0c2091a393d7e262816d1ebb1e5437cc7d50df13d6e0e48f59824e04fa7abc6ad0b160ed47aac5af0ec61dba7a9c64d0c9613c27a8c4a315b53d1e6b482091901029e2ac85a28147028c00780a683ff072c0ff46d383961b4a74ecde90712376273ece9d1cfa3d1c7374e9d9d3a0e2c1c48d089d3b3a741d18cf8864b0c3c1924f4f8a0217f42a04f4d8a0218fc2a04f4b832e03227a4c14909113d1e1c8838919cd3d162c685ae9e8716340f08248878f12ec05e83c69e8301dc1bd4f3f8ca60fdc24b4f3d9e7a39f41d08d089e7b0e7c1d28ce69e77341c75683a31cf53ce627f85550b053cde0e2831f1e6b1314799c7450f371e743cd4f3186160aec18fc1c5063d3cbe18581e10b1a09240cc82989e5b00f406e80249e5704940e482cb027d3ca6323814d05c93c9e18886591e4b16443514f238bb603b41384f218b9613c430786029e1f134c78785709e3f1434025834e9e3b082478dc1d90fa3017c386c70d0daf1f4436b4f198b2e16fa78bc6b50ced3c563d3870e9e2700a41ce80c501293c46360874a9e1f1e943e787a09e1b10b42f84f0b806608ec0ee46f18a9215b2363c7510d8e1bc407e4177813a05dc0bf81b69e130bbc0db4f07867a15c4780c74f0f4f1f0c3d3471b9e021c6a782c6c70f7a17c2781c61d02620ab2780c7cf0e953bfe2dc85b30d453bf62ec865b04e53bee20d80d502053be627d828703b93bde30e813108d93bd60818ef38e221eb43784ef18e221b1c37881008c7718d431d86a29ddf16542df4eed8342067c12c8699055d3bae2cb82588ae7193c24b456f80ea027206fc33301bd0a8628a820d0542013c10044c98ae613242b74ee9826a3b9e09981b69dcb15241c6857081bf1584040837881bb037c06e81b688cf119c30f4ee38e4a1f3c3dd43c78b420f1a12bc31504ad3b8625d85a107953b360e78ecc9dbf171c131471989760f1a367c6cf0e311c5e38b875f8f221d7a76ec6850b5e1f5c3b1c7d90f5d1d5e3e787628d831b043ab4769865e1da23b2c7cf0e351b0e36187648ef70e346e54759824e06da38ec6c70ef51b0e36187588d971b2c38e47698a0e11141a34253862a094a365c6cb0ed13b6e0668ed98f321ba63da86e8825304b409480249daf048c09080249dab193c0aa84969da702bc06546d380a6080218ec30706391b462c683db0d5a02bc0e184c50f261e6436986d10f121ba43d9848901920e442d64b7781c209c2532c68f0d16087412b4a5d94ba0b0c15a82c114c9297652e8b77056e29da52ec2b9058a2972768ccaf04763622767c23b198d269e4d58475134d3b3607085d104e13b2e0e38125027d3b267648e53074638fa764c39107163922763c68f0d1a3b16026804f036d3b0e167812502793b0601f83469d7f00f408a4eb9881610746ab4c67805a00dc0198c669a23344468983a11d7134461d1839f1a21) (ReplayFast.packedGroup 6 0xe841c78dc2a0e7372c1c58ddca0e302bc2c68f6ca0df172c301506d815e0322835c7990f663d12834c55704551d6625c8758a0cf07040488b3ea0cb043408380249f673ecc0c84b6d831a04f237bcb6d0a7a1bda831c21305cd409e0e29026a02340442d6506187e23e6282cc08d20b1417e07882b30279417612982590b3608ba82dc7150ea94166057821301923e0482bcf630dc9415632383690911414e10f8562a0a302cc1da504f8d7a2aca826c65b09352ace0e48ab2a09706fc1f0808d1efe40ac3cc81970dd203222bec57d09e1408e0d081ad026d3cee305811f08bd32c61f0902696d704941564b658b16408a5acc0af167d2d3601e809e967f0c7481880c895fb163457e4b398436095a57ed01f202a16b2559c2d30649296e0af8498940708ec658497d829a191c17346fd82e23f9c06446f79e76296c5ac86f714060c045a68307038a409c817849d0942129c3a0874516d62d9439686eb02aa071c0878191010a25f4066820b04122ce409c46f79e7606fc25586f7204e2d3237bc4ab037e3cec5b682ff05ee2acc59f8093028e05c437b86fd0df21ccc3748795098a19e4173821104262bf42cb8257015203244be5049834206b409c4f4b9e9605c2823c51503fd4116818831ca087055424c50418b160eca81fc4f704763c2c81ecf150ae140ae0df902aa077071c0878190a07302c42c585ad0f6e1cec1da834906c940de0af865b093140d61a883c90b631a6423745ab8b6219f42d5501f837a40ca5b6cb5916da1ab41ed901f14060c041818b4d1566071481785670e861ecc2d8501f837e12ac26290270f2a2d3437c901ea0671abc18e50318dd61d12817c6b1063940b62c283caa0573dfc7ae8170a05303c409c50278d623cd418e5025824a04ea811c0b1076540863d985aea03f0bfc17b8ab3167e024c0a38170a03b372c1cb8cc2a0370e5465b501982e23d7426250178c9e126280ac7470f71404e6dc84231b5d404680584c6a01f162c2d7500d898a402e3cd87b6a013165c12b50078b42095a802c58f04913ee66a18fb89ffb032c7f7c6ed0b5d3f9e37486fc9fbf1c743a84fa7821e04e279dcf3b12f93e8e6de8d7d1b5e3e4465a4f978d9a1e4a7c9c6c90e0d3e162898f8389fe15027b9c1c906493b6e1f08edb1efd1e860cd87a09edb03242d686ed8dda1ee27afc4f91fdd3d5e27f8fc29e7b0d442374f3b87ba2d6279bc59704a93cc607685db04e53c96006801902293c1e18a8fde82ef00f40bb4129862604a2193c3271e0d1b4625086d09e3b072c7fe4f0d86263e9a77cc1bf1ebd1d36193874c9ddb00b478e4ed383963f9a6a4cd431a911f7e3548f828fbb13cc78647db860e3cda3eccf3d1e751f5e1ea8f568fab0e447cb46dd84721b723e9c64d1e491f3e1868fa28f93072c7c247c3864e3e4a10bc23b042d1ef61938f6c8f6b153c7b9479d83463bb23c8c0371df11dd63588f30848f0c34123474983823b4a1a7c329069d0a66185829884930c34124436b86560daa14ac30b05290c6e183831a86330c1c18c433d864e0cf219cc32706710d06193834087db0cb41f6434b86520d2a1a6c32906990fae19683ea8e071d2438147478e921d1a398c7490e611bb63a486ec83371e740cd46ff8f3a1bfa39dc79d0ee91bae3ce86ea80171cec00547158e761c52371c73b0dc51b6e39d86da8d931e4436446e18f221b823bec7910ef91ece3da87b28ee71ed43b947818f921e02394c7c90e511e163e487848f171f543c5476d8faa1db239ac7d50e691c9e3ea87268e131f6438446cd8fb21b323c4c7d90f111dbe3ec876e8e671f64399472b8fb21caa3d6c7ad0f791e1e3d687868ecf1f0c3b346df8f861b7a269c7cf09a51afe3e786be8ef31f3c3bc46858fbe1a123d1c7db0d091e863ee86848e131f5c34246498fa61922269c7a109a51c1e3d184d283371c1c0cd47058e0a066a381c70903351b36381819a80171b3400546c98d92002a362c6c500151afe35f800aa0070104220834685c70c2417142e586120b92173c30905cd0db6195836c87df0cb41f74eb9884a3ae27f2c32f1fc93f8625b8fe09fab07147ea4573896e15ca760c32f1d813e6625c8f989f6b07347da4fb1866a3ec2135c51f04d53dfe0e18f7ea0031ac418f4f6b86663daa7b7c5db1edd3d061998f409e1713dc7854efd839e3bf2794c3091e513c7e1948f1e9e7f12dc79f4eeb862a3baa76ac4b11da9095618a825484b70c5412d43cb89760f2a114c1cd045108b60e6822c845707341154fff86663b02249c4b709250d1e197834686fb0ccc1be437786660dda1bac33306e92dde0e78b76878b12ec1e243c389760f0a1e4c4bb07910aae18982aa855f0c4c15742b186260ac21fec33507f90bd618882f48403072c10041fd839607f2101c1cb040508be0e6822e84db073c1364271839e09c2202c33508090ffe19a83fe83f7072c0fd4471897211c2237c4b908dd11b625c846c85530c4c15442ad86260ab2532c0b514c909d60e7827484df073c1374273839e09ca118c1cd04610d6e198835a86f30ccc1bc437b86660dea201c335080511a625c846888d712e4235449b896e126a24bc4b7092d125625b8494893312dc24c4fdd86623f727ebc2d11fad3ebe19a8fae9f4307347d04ef789723bda791c1cf1e453c0e1898f028543)) (q (ReplayFast.packedGroup 6 0x7aa8d9c5152321460e036838f230546c611d879089a313441f751af85d23e828d6cef51e1546ae3278492a34f11f45db4efba34e3bea8d4c5570b05469e7c587bf0be146962708200a34715541bc51a184663ce28cfc56106f546760368391012901a619680d900d21afa8cdd03d03b1461e0368549230d4666024834ca3230a6c100518787220daa8b0c29b04e13bc67788f0aa293049c235512787460cf2877c61d21dd426601d81dc98db00cc0168c6c9fd33f7c1a04f9389163ec2392c01d01410796392870a83c7078c0f28f9298c306f484c4c4781a63bc261dc0db0b920fba613c3890a9215c25fdc31b0f9b1d1c3e642758dea0402067c25d019e13f427d8c3a819f305c8c68bf317f6033c310918722920a1c217803b04ea08cc8c8879084eb028c61381630b8a3fa477d40cfa292033c20c842f22c23182067c03b04ea462c067828703b61c4c7c58c4702c60412623c3110626465c13640cfa31600ec0678c47224d465e008801d013d311e18883130502311a8c5d18b180d45c61a08f010ad909d68c38311062609d42e0826e84eb0c4c18782db050e00ec1029170819f033c13a4c47a27a311a8cac01d04d9461e1888313230d46468c88c26a327301c1048bdca323106c06a8ef0a31f17142f8518d86220c4c867518b840e30528c4c4e704dd461e13785d1186d461611d81d8a30711f41b651819e2a15b28bfc6c306d545f6386910ca2db173c7d45163a2da076a603d163180d45ee2e784f084eb03541888313229209d42e88c608113022435f5167805e459a8bcc6db18a545de3b28218a2ab0c441898315045645541144feb885e3faa8bac02d0092440a8b9c5cf01c610f47d4517183b63c14388516fa126076a629c04900c130ee188831318a644f461d516d8e261d4c19e516ba2ce0cf28b4c561010208c28b3c75522cb1b6c030515da2ba07628b1c1af03460c4c18a91631f4941d600683468e5f41d43975163841a04fa8b0c311062644f23aec71d0eb91b460a686470da1457e27d827d03b545763868060a2b702cc0cd51598d7e1b5403051578a3e014c101515589be005c1014ee589ee077478a8ee4a2a7005c04f5097a12e05ba8a8c50320050ede1db80dea29f122c7a0514d80de153c1b6514b8a0e10fc760514986220c4c8a3c0ed0bb609d28a2c5031d811b7e36f8094a2630c4418a9130a2870c4418a9068a28304047f4cfe90bdd44fe0c48304a27b1744137513ba10e025a89cc06b012d1b7e36f870ea26f173c89ac5010c0544ce0c58ebea26301d4114512f806e449a896c6270ded44ae2e480db07d944a6347869d0c85449e77881daa24b0774891c5ef22431eb4388511f8b8e17ba88eca5505762d1288dc1af034604fa88cc5cf1f61445e0d781a3027144563578b3f83822cfa889d05b03b144460e681cb04a941ee2ec907aa21f182412f82b9052942de0128fdb216d443601b81d4a217023c0dd8170a21317e43008f9ea20f095c12c821f03e613c283ec0b320f94416016820b09f60a0c881c0610e1a076a880c6d7067543fe0af865b092d43f635985fd0c8540c6818831aa1f712841b483cf1d353b1e3458ec704b142560e183d7212943de305811f05310b5616a90f68f471cd43d150f989fa0cfa87bc6bb0649169e3cb87990f8e1ecc31886830b4d3cb603a81cd1e5943d611d8cb4a1e7024c66250f19bee08ec66050ef826211c2767cecf1bfd3a96303862c9ceb3e743ea8e7507463a92876c0eb01ce06da751cea31a260e2c7454d119a223a2284fc00d002e02924d2c3dd079e26920a9c31102a606da5e6c0bb0b2a427a4d5cbcd07ae26aa5e8cbd107c20f544d250eb8b4202f41e44fed9fda17aa862c11f218925f6109897ca05f084c323814d205e0b9c39a873e848f3d9412350e9838a40ba5e8cbc7079e2f424d7d0e9135e0f6c4cf50e987ba0f845e34983856a260a873c4450c0543962e88602a1c707047c086af1ec61cf418d44a5829212947c350bd8c8e42f27a5c1bb0dd61bfc7a550e19db20322848c6ad0386424286fc11f0c16066c3978296a1bb02e40fb8258a1b7042408880248e0b1c1406450d987e211b2869d0d302b209b2863c5a1218d435e12981ad0561434e79190d304dd435613e8c8aa1a7176424b47738ee61e62868c25f1e510b9612f82e48e63047c39850cf81c209b2866c13108dd1cc6184860b04be0a5c3988684a1973f6c12c50c9866a0ccc24a50c7817a096285ec2131f0242f417350c58c160a5a861c3c71f42401a860c15d09311dde09f813d02223b5a381c7030eed42fe164832521671a2434590b2a17b1cd439050bb807a15ba85cc03d013942de10e8256a16b049c79e50b183de09541298699216142ce0f78259216306b415750af87e23bda803c0bd200d42b604a90ab8dc61d52854c03f1fc9429e2bf80a2a14b3b5c09f4e9d9d3a3712851c4d709ce180a52dc22d0452158452d50a18f0a1e5a84fc35507914276326822ea1371e2c3ca5099863a05c484bc6ff0e89425605880c8a127416c19f50918b1602c47b6508f8baa187a846c14f02a20092845c12708dd1c1637487048ee31e2c3b850898ae2421e37187aaa10b330c65b83871975420e1c58dcca1031854351507f86d241f62c783b2a0f7175435150798b1e091a83bc74520eb1e6c2635073a0e6) (ReplayFast.packedGroup 6 0x70c1eb84c6a5d30b0c8fb52e789c2139c2d152e5855a0aac09681fea5c712ac56e4f87828e3e1a970c6930d1612cc96fc5f90ced4b762558aa6a5b73f1c31752d98a1e150296bc5510b0548ce2ce9232a5ab07c402a52d389e24b4619a833108d142fe0e783350bb613c23cec2c9217e07bc3ce52cf858628ca33dc5cf0c0518ce1f98f988c5f18cc33d862ea59b0fcc23452cb837e24c28dac6a90bd2129c8da4f35838a3cd2964c3a519d54b1e03c822c8ee341543b8907ea58b1cb414b51b5a36a12fa961c4b120854b06174822aa57f18243d152bd8d52131a95dc01d003202fa95cc131056149761ee925c89a7134c36a527d823e117282ed27d20b91e8e18587a29f9f3f3c26252b787c20f544ab52b58d522a4a959c38719cd4ac624c849302b23ea279ac4ab1e6a4002957c6ad098d4ab635684bea5574a0c0db52a981d206da764cec919be334c1c48cd6a54f0e243e142af82620aba952c03b03b54a8e3458ab282eb00ec0ba41eb8a1a07aa950c1c701454a2e074928a832743b42014175a22649820b9c173032605d2218c3e708614a7e0478a3aa53b2d741eb897aa53725fc15c896ea5234a445425299809e080294bc07701412f1e79882b0977f2f1c23a8bbea52b2e541e78b9aa527057c17a5291879e2a02947c05303fd017e023805ea4fb02d493e49a393460f3c4ce528d86361f34318528383524a0c129528b85d609ca93fd27f157e0ad4569528987121ef2052c00d01494a1e1c883b2a0ef071483b40a580e605ec05252858e961b041a7528385de01f482e528185de08ba93fc2b905862ad293ec07504a549ee17b8272a4f312cc05150778d6241dc80052778b420f9293ac1471df149ce8768404a4e347a426346ef83de1bba937c3b901bd49b6304863080bf00bc02f4ae587ae2b9202fc05f0dae1ef2753cfc7098d1b1603686c49a373a4c753838b1a353fae13f8feaa4d7152419340098012025a76fc0d31dbd49a600b822c8e3b106c38e51ad806646b2778c0331de142de88890b6a20f3e7c883412989da04a2193c4f5064d3d960e08f648bd713cc2f5508587124212848c3d921212bf63578afc96b307045ac4f7984fe3de2933c42324b1491e2879246898706fc2615231838648c28efc4fd23bd48962519224a30b00cc8c251e1806a4782613c4f5184d456e186915a9d8f02e4763507f816641fa82ac14d20a949960e0906c9963070c6584f43861a3d0a930c4fd24c1498e35e8324a48b04b49224faf880e3eba377c1250ddd46de2ca91b698db00ec6365119887a44625e6c3e317993b5625b8ed4a4c300ec19e525f802600547e5521f8836487a92ec3d714f1496e212833ea4b313e419f525789160dea92ad05d0451494e0c68114a4a3037408a50cd8c3a4332927c50f0a221a8a926c07500e2095a3b9c4c50ee60ed20c2c01d0022061404f4fa7838e3e9a925c6990d2617747e55249834e067c0c852478aa213fc278524583ea0aba1d8c0b107ae0ec2921cde5248332140628cc09ecb0c647b287ce9deb034c77a4d539aa609ec1438e2e9aa7354c13e8d3aa47f39b413e8e0ea47b3eb47628200a47741ec139523983960cc428f8f528987128c261522188ea488291bc25f051148d62b0808109620dea919c59909e148c605783e121c23dfa3edc6b10fb548be05883d90b160ed2247c07f091e0dea8efc03b23bd48b603a822ea4571a2c3498676a3731aec8dc522989423dfa913c58b23993ebe2078427084a31547d78c4ca44b05240b85223837e05ba0b8c1bf02e148863548ea4a43f00dc143871ca43b12e425b84ab09462ef2517c4b9096e287c2508a2ea437114c8955219831201d411e90b8a307034c13d8fbe950f11d45434f898b9e101277ac0371dea076a081cf8902052f2e5e583d71351447688e8b3489a311f426891829ef71e447bd87b4a42f12e425d8c1b1fba302290ac0e10229484e2838ec0a42344840ed520f806e0402906c0750141482e0c480a2a4130a6c17490cea2df00ec8b7520780ea08b2902c1891d7d480e36d8760a34f10441c391a6a207011c8814edb83863b6a21ac4351f5d480600e81149ddb011c77651fb896e47ea8ffc3ad1df547f62218c38a3f7063425a51f98aae08ba8e2c437238947de0e286b106363ccc7ea51f5894628928f9cc5b097a3162381c70307651b1619591ef01b61b128f8c48108fe1e8262bc4b90976302c7ee8c569fcb01047f251ef88fa30ea8f6c5d123d70384139509989fa426277dc04b0a1a0d3238ec5c51df51b1638e86c4a30f1d9c8c351e99f8e18c28f3c4b7031e12d28f2c9f709462d528f1c505200547861c58340a3bf0d0482d909884eb09d43aa51dd8ba209ca33ec3b50cfa13128edc2e90609476601d9113068141e60599078a3af06c40d2813ea3ab472c262431f8d620c7c123c0b30b1e091a8e9c1b1034a04e28e8c6af0b1607041ec91cfa0420c6a8e6c6ad07c23dfc8e5d00b0b5d1e8e32387a321a14726357831ea04340843a151c781c610128e2c4b9096e470a7d7c5cf1f5d470e07183fea3830cfc782cf050ea13dbe19a8f6ea37f0a1c0ed51bd896e12ec8ddc55506e945c612080a2a10b152427a9170a0e741cc84251b983920b5c19251b787c60f228dacfc70c591bbe16782ae84cb034c2e3827f02021bbc13241eb8096))) (q (q (ReplayFast.packedGroup 6 0x1864237509d866a0fd47ed42f185e242729e4c5971dd64f2412a53d3a0f609ba892c4fb2249353e6ae8d47070e353a9e8c017016a080477553cf847a028a9e6c5d70ba61a8a238c6150d46175c23853cb816a095a9e4c0b5045d17362e685cb0d454f1e32882f4a00b1ae478c40b3816640129e1c58f03c21f3a99ec60f0c1a13c2731c579267939762c583d90b590a5e0e082969c8b397473184171c8904c630e8130a0630b447864297a062032a130c261052d488629393c28e631ab43984bfb8d520b0c5fd9220a78b0dc41e553c38a663d4a9e0c6b30ced3d0e35380af1e8a1c7c7a153bf8d4e0f8439887970f321f1c3d98629277b1a0c2d7473183860f8426340658c2211ba031c2b50e610006032800100c54eee6fc8dfd083a373a992c4d709ce4c929dcc0c5198d4ede7ca819082a3043408383151fb606dc0a89064a64b193499253b58396096a9d9c1c127253e262278f8908910c760e0831ca74f16342d6871f04913bce81880c881f73bcc07d53718b9e0ff29b7d3a726e24dba822d04501994e6e9cd8dcb1bfa10bc69853b187b2445220ccdcb1bde106469853af8aba0dd29d6cc87071a31fa5e3c5230a5e3d4a098c131219a3bdc28f8bc6a7571a4c34385be8a6314b42908f528a4b04941584105a0f241f439d872281ff14942988f528007041400180fea75313fc26f85531eea15028eac6ad037e475228bc3310a2d4b36254849f14294b0e2179092a4b700ac92d521f89f6487a817c1c5205d4a3e30a92cca0a3163c8285267805e499a8c2c4f7230940e632792c28c67185431942af8c3a0aba28fc51f251d2dee1ec90388de703543794a5f94be2dec9d48b9696f70aec1638b7aa7530afc5b75365a6ca4aba66bc39d0706335a73ecdbd1b5e0e8c65a45178a2e13c2680ce7d19bf34041ca839d0706339266cccdf19b20e541ce8cd299b333641d18e4099bf3964724839719bd4e5e78083389c7f0e0c71f51f587420e4c66c4ed1a3ea2f126cbc3930702370a684d3971da208d46624a039406365c11a8d08a74f4dbc9d2c423084a34d29d1cabb03c22a7273bcad507aa2b726acc55906e934066808385072e39da680ccef06fe34026a4d0931b89350e6a48d43084a102c6ac53a189fe160a9cfca1109462e7273fc41f083a39fa9cec38719f1458e27e803b22c54e561cd83a11b894a4694883db27294e6e9cd8d35085234929cdc42d0856373a6cbca031b2d4e660de93548a3314640fe500d8d5a40342d65355a6aa4d6a501c2371405297e5418a6d057a297a9cbc2371da14e561ea8a78877b145c1de85a2a72740cc9aad01526a94e4620784211d694e3e213841f081a355a9c6cfe123454e2e28292d6a127426427e803b21254e2616382bf15694e1e1058c72a70b035420c8fbea707426482d9260a7030d541b2537f805a017438681dca6fb13ec6ff537b8a3207fa9bccdff085e34ca9bbc4fb09fa373a9bac5c70be14dce6c282371bed4dc66fc842f1a5d4dbe6e78dc9084e34929b6cc85041235b275ecde9046e360a75bc6ad23a93ac61e080a69943102c2118ca09d273ac47458e93081a3a12758ceb10816108c75b4eb19d7a105c7584d678092011c6b3503d847640f24c1c5db1305422627b81da812b152c11c806b211202529b5c23b19794da61c183951b854d9e11b8d7ea6cb1ab48e550218d5e408480f5363857a3b229b0c4a3176d31860a38c60a6bf337c1c28e52a6bb43b41ff52238292128c911535b8d5e0c6a9acccc11b92376c1c5817589fa05d29abc4ab19850a563048294a6ab1abc2d651a79bea37246ed91a71bd940463569010a6a7071435884c726a33ccc87445a98d5e16a29a7d0152065116e303845aa69b0cc41978364a69703b422653498e5248da969c63325a54d1e35484751d4e48829a2c55907720dd2994c6a10d3e156c118932900f206da9a1c4af0ced40ee078813ca033055481d4f9d8386406273ac4751e351f567ce8e750faa0e941d08e76a033023c2559018a55309b400e92a8a6833cc487741ed809607b2954c26d00324aa299fc1c5098d4cf62c084f0a6674ccc4c84f358d623cd2938c6a90c0e11d493852a9817e4aa294dc3512199260e076840292db25b494d899292db260c16182bd12d9260e4c186f6a677047c0cd533987c20f745ca5337868e0d9299ac1bd1e354cce1ed8988a663004c00f809ea65f0f941b2532d86aa01528a9c00d22a54cae8cb8272a5bf1a4c34592dea5531a8434f80e525514ca603e931ea64f128c5c953258c0619da991c51706b54c862e882709e371aac94647d1805a3c6a0eac02d0fa2075298fc55b04614c6626a9318a63b1c9c39f52ff8ba24bfa98dc1cd04854a5694a83d507b62e3298cc4d70b454c5e300922aa6071a84349869f0d164c0a988c55906f149760398071036d250e92e931112854c5601f809ca5571a8434f824d049e4aaa989c30101453c26350869f25ee4b1c7845311879e2502987c0e905d609b2986c55b04594c2e0719204a613097c8625307895629ea982c07d036d402e80592aca6073eb410151b588ee46d2980c335065e111a97fd0bf08994bf60d482f4a5f707340e788f12526233a97cc11705614bde2ad822aa5eb12ac77c52f38566083a86bc1cd0396073c86b52f183c243da977c1bd06354bb60e5820ea5d7) (ReplayFast.packedGroup 6 0x1ffc0e1945911d6239c1e98b7b01620c5435a8ed50c9e12bc41786a3093623b40478147033a069c45b88f90d5240a477c48b7a7be184445b88ef08e6047c7cb84c0a0ab516447588e706d2518c24e87ff03860f4c5bd80b128ca13143c9876f0f120ecc82a868111a23d2417d882ea8cb1aa429c88f8a8c7516447588e700420054199945f013e432447984a106d23772a30c47528ae23baa2fc32f066641ca5bdc8e70ffe516447588f707b20cbc19983e50d5a2dec2b28e9ca60317f4980545d811e3b6aa2cc5a128b1516e32b88f2a8b30cc419980bd07953a267578e89082e3aeaa2bc331066a4522a2ac21320ad514e2ca83c2a19305548645057a12a415c83c4ee1817a3b82752d1dd1e6203a42b944c3828e06fc354847509861e5c3c987950f8e1ccc37c8f2902de09e413f8ea4a8a30b4481252cf94724b3c5234153838e054aa27c1c90d7a0b2c192544d829a12228bdc2cb1f913fde0df84a31f9d28a625084ab094e28a21abc33106ae45ec7fb544b8aa2154c351415189fa0542a24cf9f09e2155c12b5447933e11dc4cb54438c2643f2572cae512b90c8e863931128850bc617883230d4551160768ef69c9f0e24727544381be0952a20c12b1fed50fe2e78402a87b17d42fd84f082a300ec0a8511387ba25ea0a8d113067d04ee0e38151027550ee86380dea8730c5405a807f036d2a3e23b8473151d5076721840d1c95342ea118d0b082e3452991c48b089946c62ab91b0a57b11dc5c752b988ea2e42379c40f0de546c68fc822b00f209628b7c4fd22dd46b628f86d3200e3c0c7ee410380720e8421581030679426e2ca9322a0df37ac6f284231b893fde308846c9de3052484d4e3b837e128c2624e378a2a38a233ec3d7016219f271ac2bf166538ae0e192bc9c53049494c40039fee000a70fc61d257138666d6827b1a6936960e490249b27399c6c98ce09b1b50747ee4d3b8772029a64ac52d267932468cf900706ed01ee03d83bb06ed3236280906e8eff08047d2804d04ad02261d18d9d01120e741d283631c56454469d44cf875611ec1ba4089811246b41ae8d9e8113133c70f80890866101c1ce828723621c443d6943d09e6463a267ce1f011210cc21f84071c6e38cc2678c948113387c1ce83a51c56022471d8439192238d43bf8e3081130e9464883a501120e4471180811b1a08e470f84071b49022670f8407073a0e441d29439191a022421984391c4638ac71d85611b1a08e41ae8e1b1b4b01242798ef0811346b46d28c8d1c5238640248e1f080e0e9471a843f011238da70cce2906ba3862714cc8d1c3e0e94714877e899f03541968031099d1dfe06a832d080e00c41ae943b099f0124229877f099e0d3c3b086f50db6002c07e808700b950ee70d843f1c3938a606a8e1f080e38a23bfc0d50062012422983ed28761dfa8d6c39d1b453bc614391b126fe1c4c0478f8b0005022606a832d00620a1c8d891ad01121c2a70fce1f002238be28183469c530a1c7784e1fa87e0e7470f83631c5208ec717543b8dea1b6c07e808f00b9387ea1f943b073a0e4470f543f873a0e94a1f4e1fa86e0d8c70f543f86c638aaa1ec3631c5150ee26c8347001e139ca1cc39d07220e9411d83631c56387c92b8e291c5f3e343398e2e991b0e741b18c8ca86f122c20150318c2640c2a1ac4a90fb541160e0808d208950ce1ed91d4a6834d0478153e3813a280a84dc1bf09464f9484d8486845308a405b93e2a27f0c441878241227d50c62459118a10312e4840514187b24e4a171c14705c50fe62e280d5228106560ac83f9092903362838346818f031c0ca80cca85f108420f8d34a76302c49d84489898a426c244477b87121dea7cec3dd1f39364e11c8d92832702f49e68192a60b08a403c9304a85b0b1c800542b840e082463c5387a70e358aa14c58d284f1ab439883e1239541660dd905899df137c273827325c9238e47388e30049098e1cd839919dd079606d81e504c514d62aa837a8a5314a429a84f09a2f0e5468b5425839a342443b54238816108c687542189be135c2a0541f89c6136c2a044e589ca13742a053b5839a4ed2a0ecef70da5506e866851f055d506627b91812309016e016805a9a2f0cdc3ec83970726345aa0bc54b0ae1505603586bea82702343a650ada15a1ef2908c4fb2422463aa08c3db27c94d2601f809e9e674d2439b478b8e623ccc9ad4783815e1c122ffc78b0f0517de2ff85f709e1501618a859f0d4505760ae9404a81f0f341b2540d824e3fc2886c65309e20dbc24c4c47a21a00dc623540386a2500aa05c6111e791f363e6862aa813173c7cc540780820d1aa02c1590049500e2358469035a1a641e454018352126a826c64f0935195e0af904c8ca7194c32b84f0a7ff01fc1bd53fd8a22185427853fb8d6a16fa9fcc03f27ef01dc04f53f58aa6155424953f38efa1efa9f8c4df0b054fbe217828700053e4e21b8f92a7db01c403b8718a7d718447cc42638b92098a1ffc48d08060ffc9f4c61521154f9e2a4836ca143162c25483d523a9117e95790a108bd4f9635684c4a7c74bdc8b48718a7c317d42fd9232a7bf0c4c30986a2a7bb077c12c457d8aee15f28cfc081233d4f6e296852109e11c960088724a7b3004c00f80a09d8b3b1410153d7a7ae2534049892ea7af023c04889caa7ab)) (q (ReplayFast.packedGroup 6 0xba416e832f06660cd410c871b08a63a846878d9906823a1a38dc32f06620ccc74b8cf71cda36541a0c06d071600cc27e82350a9e1c6c1a04219865e0cc4199821909f60a0c7268cd51b1e38f403691e1046a153c38dd1770e9508662298283065e0ccc19a8e5119b63644721806d071608d42a782190e364982444c82706620cd445b88a7088622ec141888891770cc419a8e3308a6387245bc827065e0ccc45784430cea241476482831c4e33441c58e14915f19cc7de48a786620cd443a82811113380c2298e0890eb0cc419a8d3d08a634e2413c87910ea063441394571159209e276802306660cd4444882704e209cc32b88af01e20524795934d0da20f343588ff6913711d437b488986660cd444d88271112114c6678e21191e13f4849838b0092504a444c3310666222470b489b865e0cc419a8e1108a6383a446c20b22dd21d6339887910e92226665838b114d21e62038023065e005419a867324a6350a42dc03b09fa216a43acfbd115521966858cea90b70e1c7f491ee90a3081c6b6484d89fa4a92155c613055520e627e91d8906b043c22447a39d461e8c739839119d520be8dc86d090333bf4249481585a209c2403c023002a494a3d1c389074633f226dc549071215b20dcc44d0ce61122034d34d037201a464287a309b51fa627a928889b70cbc6e4802f040a006c271820b041236e46b684db2322369a3d1c5bb100620bc6fb44db866a37b42e4832f1b92138ca0f8f4d0c4237e420b845984fa3d7a034cc85065e372401783311ba601241998ddb066a37b461584db269a0f34a2b890508b21e8c1f185390b7623f44858df7038638ac05884f50f261e6494486cd0dd21d2c03480c88f47136c0dc8205283e242440391b911761b4415d878a89b70cbc9a684db004213a400a8333066a37246f68ddb105e0e1c1c58df71bea33042dd85830cde027c1198df91f1a062c697462f89fa07620dcc815269a0f3435681b90b4e472c356933f255e1b440df83011069169e2c6858b111a516447e41b98fd214fc0dc8815269a0f342d392ad0f321ecc35685af0b1a162c4899459113d169e24e84a116f624920dcc8150d5a1fa49a683cd03721f2c3cd933f11de1b420dcc8150d5a4d341e681b90c0a1a0c30392d10b4e245425387a28b4f06e430292d10c0e19fc40a86ad065e4d341e68335103218bc2ef8fbd088e03c424e92ad0f26169c3c484af0966247441e81491e920e4477c48198c1218149688607118a206479586d0903318149688607058622b20dcc8150d5a4d341e686310566206499f92af0da206e435b8324905f0cbc1998dc90712376a410cf11067d206619788190f321ecc41083891b91208640a934d079a16aa40cc3331bb520563f4853d0a7e4d3440a892712120f340e18e2b07ca1e64a2c86e9113602bc19783331b92376c1c580c8902313d411c856d1e021ef23ffc6910d0e190a3f4d34d0fd21ffca0f91b90da2201c42882b51099201ea0f934d20620f94a2c8fd88fff4d343f4853910d21ffca2786d1058621323ffc86910a20ae442647e9879a0cc419a87ff0a721fa443481c30d5238ac938879710c21f1c877926d10a11ffea0f886523721b443f4878b83821e2a3d1d00b0b5d07b628681ec8da31e8c5bd88f30da202141d7881111ee22243ff80230036008400a92310942238a3d1c6d1010a204447b87ff075e222424e92308da3204447b87ff075e22243d1849d24621ffc19a86d111e63b5440346d18ffe206423d83af1112204447b87ff11ce12d436882fb11a12066259880791ce023c41747a38ffe20640e183af1112204447b858d065e0cd45bd87a311e615944039011093e518447684470bfa23e2408c0230036008400a88e310221ffc40c8839093a20841d7888910b621d4479877105f2234243ac57f075e00842748333066a195c118824290b71ffc40c81c3075e2224199833510ea024483690570dca084c3b788d120fe516a41cd45f1043008400a809f06060282408c8eb07c6204240cc3cd07c20f5c47b88eb10230cc41999452900f0ebc444858d0ffe070c1f0900c8f470cbc19987d511cd0ebe45b83af0f460c0401084e9002a0bdc17f8675045e20843fdc09d1a111fb635380b107b2162c7fe47e5854608023d1c8b7075e1f943d181630fda51640b18021002a0274274832f06660bdc33a822f10b60f9468093e310f11fde7f392248fe71adc7b947ed804213a43f6926303420bdc11790088fdb13a43f682f712211fb635b802109d20ccc19a82f70cca08bc7cb940120111f9617f88b68f470bfc180802109d200543f6809d05ee08bc33a8d08875f22dc41c8cf9289e1fdc8dc88190c121aa4a2c880709da008c198833306022dec3f28811094649ec17b87f30ff6097c3d18e1b075e388a67cd459065e0cc49974839916e0c0441c4911841a4f2241cc8b70042005404f883890b70f5c1f08910907f36a413e8dfc9073216c4779459065e0ccc41f8b7b20520f941ee8839011e33e49598d06a0531adc2bf866305ee3e5e011801b004213a427193c9045e05841009009034206d40d6832505463c1a5bdc333066a46aa42dc32f06661f5441fc8ef05fe216c43c81d1114d20e61998839106a43ec41f48ef8d6e2aca45bc8b70b2e2dea45bc33506664154479865711a20c2425b9463093a) (ReplayFast.packedGroup 6 0x4442147c88f0fde20bc0e581cd0d620b7c18390e90522444412986990b0a02a486b828f11790c1e17088af10c602c40e181cb039a444412986990b0a1a4c0d481ad21ae232497986b1060e40043ed8745093a1cec1da83b306920d9c2378499123e248c305811f23e10b7e3f782df039e072c0e691111e6e094c34992fd11bd0b8641781cb039a3cdc48742df8d6220bc81390e9052223540af890d09460bec41b42918e861ecc807428f8616073c0e581cd0d5e07046d18d831ad20b7c170828f05221e82457c1cb039a3cda447c7ef0396073479b888e912f4f1c182488f8fde20bc447888710260f5c487488f83963d1a445c1471f390a5e0588296910f1fbc41783e107aa20122d4c5a9202a4722424c2c7101520560e08814905f02f42d093b490474c6ca1245ff8bfe3f3226ec4eb09ba160c0e693d91a111fbe4458849110e1fbc4179027093a12ac25384a11046223c80c88968fdf222c1ee87ee905f4f641819331105d22662b2931a905f20bc2bf931a910b15fc998931a905f20bc1818822905f21244438899105e32c43f7486b87b612ac81348498d6e0724192888505a621240e882ff10d520be255888a90530adc417415f82be20a2456c2d71eb522ae4a484751289229e00a9220913f07141ea88958b16202a444c18b10ff01dc5a6487d88ee2a1a363c0390d8d21e61f0897490eb34bca178d3090d3378c6f58f8d1a5521861f083db12a91b1e363833e90bb21746cb8ddd06fe372a42ecdd91bce0e1c6e2484384fa449241ec02f064d20ee211840d1d0520d620f841d08123a1a417c72d261120a60e781cd0cb60bd2413ccbb1b860e8c6ef480b8d5e473a403c1c307c241c237dc4a70fb50cce30583328da312a47c345ad81220322276c08d042632ba261d42b270d12fe017916a87d31aa425f43af9bf61dec6ee43359a36340c73c839119e10cce1f4927c86630f842d6432f85660c92034c4a30985008e6be82371b79006e6be8235196900560349457100e0ccc00d832f066a11cc23a80151236210c22480f10dee2dec4928149065e0cc491180230d62503c7fb40238df61cb436886b715661b441d7889f09da008c4348fd90e6e233409282cb24f60aa239bc2b725e10056403847306660054414883a802b209c2518829100e11cc29f885d0d66006c619833309da008c00a811511561cdc3288835105e09c49ef85390b0a202c8e68918906b006c1988335106a114c13d8d56906b09ec6a5482f80360cc419a8e3108a6386a39bc8ab09da008c13988d91fae230408f860b21a2097c39b482980364c02413c827100e11cc00d832f066a111c5bd8916904f201c239801b16f617f448b4737856e4b1439b480780360cbc19a8807122a111c2fe8333107a201c48a81bf066a006c197844901e224843548b7b123a05242518fcf065e0cc4a074807880e0ccc41e8023002a12a408a801b065e0cd4286ceb91a8a103c74143338666201c00d850d0a7e432448e8915093e209c4628861115a0adc41482d70da24d341e687da9053006c19783351cbe102c723482785a23b2a286c473100e14fc42e83031156074443e4333900e143419948158b164502403c01b065e0cd441a480388123502395cdaf1b660e246de402182ea36ba00dc72b0036008400a809e8e57063c00d45a7a83a108c2058e608a1b11cc23a891a8667245423b8920863b110c09e401b80360ccc33a831c89d31abc2d743338036127423a890b0a7224242d391cd10050c761978331066a13a418e83330722143467444e986620cd4274872b071634342298cf48a1b114c6714333865e0cc419983350a190c761d18389063913a61978331066a3a142298e6a863b0cc4199833519e6114c67d401ba8ae006c48a849d08ee248418e882e8037006c24e802109d20cbc19983350ce619d425984af089a20f448e890501e206fc0a48cdf1f9e1ac435483af0da2248417b82ff115a08c443f82d704fa09dc6c9472b86620ccc19a8e9f08a63a5232bd42319d21034678450d9ce2114c734431d865e0cc4a0790268433425c18e416f811e48c200dd4570cda19cc43c801b02de246c48a84ed0046086445d827105a2138e3098642843319d443c801b02de246c48a8827100e240c2768023065e0ccc143828310ea2054764416f90f2006c23a8914803722bc0b7818d003611d441e401b904e110c0b788790036138c10c8317075e3cac101850d05a613b4011827102de11d432b471b841231da32bc01b09c60c5c1d78203118a225443082ff03c2241443f809319591436276802304e20cbc1988333066a195c3138d751c0233247028e031c12012c286834108a64a1232bc4ed004609c470688bb0572231210cc0f1093a1b4416186ab037a0c6c3a286ff08ea20a20b7c49d06660cd410c82b3115e03c40c6871b0da21cac168884320021d1437f8fd102de238432b89248e57063438d86d101e20acc24e872b107a06f4414873f8df21cfc18c482986660cd47e8816f11b6195c48e472b8da2127419983350e56431441481bd06321d1437f8fd102de22cc32b88c68e571b44395873d200105be0de814902dd1c6e276801b09c60c5c16982cb05ae0ebc434820116ee233444f81e11ac10866413887909da008c44482710432510c49042198ce608621a0c4fd23c10866276802304e6)))) (q (q (q (ReplayFast.packedGroup 6 0x23520b3c1c3051e02bc37580c902ce23a417f830110f6023441b4167838602bc37580c90d5a1e6c2628731061a2d94917806d071e0bd422b84730336059c256878f0eae4f9c8a6833085eb02bc2c68f450f5e3d8c7c08249229a1b0c78f4213820a1ab4147880505ea1ff418082ff05ee1f8c3f587f90fe206fc0a3821320f21c8c3cd86ff0e76456c9578e3b0da2414408b8457101e20241a4880d09db0fc423542f5851e0414123d0e90e861ecc27441ed89ba1faa0a5c28f015e16340a5415f9a6a09f4690414ba7661fbc88a4105820a052c471815f05fe0be4467415fa04e12ac17c88d282970a3c0f680af020a052c17a815f103a20b435890671061057e0e1828f048e057c046906d0dd21d0c87488cf0ca24bea123c4a3048e409c43942f5829607b408282f505ee20aa17ac1c3051e0bd40af808d20da1b94373876f0df20bdc46a88dd20ae41f4450836709da12ac46944ed8c9e05c40b9814301f2126425788d682bf21c40af888085eb091c17b8870848f070c147808d0fee41b20f6c10502961f8c3fc815f101e128c17b90270ff90416082814b110a091a082c1ed02960a3c3f188050fd606fc0a38213020a41e41b387230e421e6c39d915b0e6a414483186790c8a191c26284c7101e12742548457092620241f8880c83db007c0a58013013a091c0f6828f039a20dc276887a83db0b74182828f03da207417a87230166413c42281e106571fec43742f58dd6223c84a41ed851e084c82b808d0e3d052e1808247051e052c40287fd21d21d1439d907d06ce0a3c17d830320721fe43f5902f101d052e367828f015e1ac40a5830310f6419c47d414b851e1ac45ac90e90e8a1bac3a480290e7a3d8c39d902726a6058c2c7907d20a241e4059838f00da052c23f82f503d9052e024832b21d21d1c39e86b103860a3c057830d0d0a115478f87610eb6002c3b3914d0296127c3668853110e045c7d388be8d9f0a3c47482fb0606233c4398213020a41e41b3872120721cd44be88f083db00a4042828f0396073483e905120f202cc037914d0ed61b3c37181ed012e3d1c2dd8d0885eb41f48289079278645348bc876a848f0bd4420890f051e0c0417d830311ea237c44190e90426091a17ac813121e343c47a82f5204d343e14782ff05ee220c46f808d28a9343614186f69a170a3c26e888310e616344054d038a66149c2784cfd811e3d2a67dc5f907ee111a59fc08d167d249e493819099f302042b0822c99ef071c8124cf58d66138a679cf3321a133c605d802499d70f6c79a4ce9a1fa17f47ba8917245512260a481bf0911338e280843d0b9e18fc3014cdf887a44da66dc07719ab00fc0504cd18d2210dc21e8676999f10dc7d54ccb88e64d4a64ac5cf08723ea238bd1650ec117fe015806083d71c5c0f543338bfe0cca09dc2c11e69005600a813a99230054a244c8f802a50f2615c0151cc52f1e00a90ca96f7005464a4529802a14a22fbc0150bed2a1e00a910c8ca700543294945802a4ff20aec01502b9249e00a908c81ff005407f4531802a14c2492c0152679248e00a93e0924300545e3491f802a4f6a2bec0150af9247600a90a4923700549194919802a492a48bc015248d245600a91089227005485b4911802a441a486c01520c9242e00a90da921300547964905802a3e7a3bbc0150eed240e00a8ed291fb00547f148f9802a3f2a3e4c0150f9123de00a8f7691e7005479048ed802a3d4a475c0151dad009600a802489e3005427848e781be32446ac93ca91c70be4181882a9087171c42148e1901a236e0e28e749183136446046d1837e1b4241dc41f1075216e208885a89d3163427448bd879a345a130c64f2685046608c8260817302e496a44efa55622f2094c4ef025118be01d862e91b31ac499f48d18d7a3c62466c2cb1b49231e0e0935a918b0054122828f1fb5230e0df8fce9183138497f48bd8ab63c2245dc2c3266904a630b8128916f109c9c848b381764cb2252c1bd094921de18182fb11662284180828f039622dc43987eb03820b0418c87450e7a1bac7b188770e9208247a380b307c621ea43bc30307ba21da45bc30305f622cc0e888a08ad313d42b448a1851e2284109886c9167072c0e68d5f041231d20a6c14d21791bee1ee86fa915f0f7c04885671ed9201e356880690a70a3c18681cf03961ac487487450e7a066c42987089133128c7a4488f811e21da38fc09110610cc62c686ad1f021c7c19848878e7a3d8c3a2830d015e07043e782930335214e30292f890974384262482f839e072c16682aa8ff7073c0e5917a8fdf021444c42f5803e13ac1bc8907094212ac491903910810b86093806485bf1ab42c58fef21290a46119801f039a004c3fd428f851e1fbc41788af07c90a3e3f7828f110e0b841eb88af10250a3e44787ef051e073c0e581cd22223cdc12987e70d3216143458693102602a40d481ad21ae0bd455981cd0ffa071414887eb1b0608dc9c942918ffa1fe43fa81c506160c0c3f887e3056a097c0a387db21be12a4251880d10124364407428f911e1fbc0e781cb039a444412986990d2606a486b82f5051e214c42782df10950a3e3f7828f22221a6486b868b05222acc45a430788de230a148c7ef2222072c0e6828f0522073c349825303520bd446788a305bf097c6d14291a546) (ReplayFast.packedGroup 6 0xce2269ca2708ea28b217ec75722990bd6614845318350a366208453187d018e0318303051a018c17a849d0d3e1a540da868d096e0bf426982ff0bfa0cbc33b81c50aca15fc11f84e504ae170c2518a230b164e4a2e1cbc314422bf458f428d80c60bd425b869b05fe0cbc76881c50b860a3423a860705863c6a34dc30300c51a167b78c28865f4c9c506406385ea12dc342869b00c61b3424f832f15b51b3656b86c383a229ea031c53d00c51a1634281b11f4d1a6e5aa849f16a11a16342806305ea14e4512869b0d86283416185c28d870bd482785c3058a26ea34dc68505ea018c4e9869b141a413c2e181d113751a6e0e28a2f05ea14e451286071ce91a1603182f5096e128c90e868517261a6c29c8bc48d3712dc23a860711762d52342c4b705ea128c56d816300c6413c2e1832f83a229fa031c2f50d3612dc031816305fa134c272828d094606fc5e1858b20422e4c3428bc5065e49c2031c6c323a6043c17a830105f6018c17a84b9096e12ec24f8bbd17862ebc5c983d51995018e25c869b096e12ec56b8bb9176a2edc5d58b51171e2e240e886ad0b16191c817806314f62c6c3778b788d870bd424e869b096e0bf42698a2f144613942c586c3141a1a145128475185d1b0e34a868d038a4e4c9a9856508ea19dc2fe8a248d0b0b5c87e432f8d1a069419745c385ea12dc8f245a9850e318a275c4eb180a09f45fe44eb850e09ec62244e587aa288c2518bc289a70bd425b84ad895a12a49b044ad9442127c50e445789ce13642c142fd85ea12dc25d8baf0946286a17ac4bb05fa0bd422b84ad18920e4c1f28c58895b115c17a836323e5115e1c38c1906c60e0461244558db217fa17ad1bd05e90cae282858285fb0bf425d84b706560dd460f42fd897612dc195837508aa0e1c1c682fd06c6314222ac5bb070e0e3c1c081b118962fdc8548fa7214d0cae26f84e709d623f417a82fd06c60cac62e838718a10cae1cf838d18910bf617e8399071a316217ecc5d0702317a17ac4b709763dac17a82fd07320e941b18bf685fb0bd45fc839b06c6317a17ac2f518a20e945fa42f5873e0e845fc428da43a28ba0f6c4771f8907a616890310a2a07fc09e8ecb1e49064e2d084bb062a064a0b3c0b70176242a082c4fd0076105c8e0409d89f210a41cf8f050f85007e21d8fe4800300043f88001003e0734009810510da059c45182f706022284412809d011a32ba0b3c6b110da0a3c05788a507ba419a082c001020a22c417f88a3060620940f488a4820b0c0c442400185fa07b40b3828d0656041400083e3095a0f7414788b903c20bd2146c455039e072c70f8fc90ff6049415982b10c0a0a343fe88e1102d0a360e581cf024a0ac43028fc905661fec70f845505fa0a3442a886710be070473a428d83da041400083e3095a165414685bf09a61a14062845689a7000400f8013048221dc04e428d88aa0bf400081ed039e072c34486bd0a4a0a3222ac53900010cae14787e703c21fd217ec53d00010a4e1d28dcc8493338413e8cc884730a1c69b41e98d5e0a3c1ef808f16b1052e3088642800308e4272814b102609241598239102e0b4c3fe91c90e821f1c39e81ed02ce0814353828f0b1a115c2d482cf0566205c3f0828f061a1fd430481e90e1218ac00085470b86179c269424984724bb42724239829607b414781cf1fae1fd40b3824903c2115416c87e68297073c0e5823902960a4c17e88ca852708e40e781cb05260bf67e482cf09c90a4e17e814b051e22d446481c105860c643a187b3052613a217ec14b051e02bc17f832b0ff623242c686a7038622bc45c414b829607b4147816703c20bf4124845505a6215a124c167039e092217ec14b03da0bf43428091011e0c0417f881c85fb007c00993d905fa027a256c1cf0903368c13e8dea829707b411c828b051a0a3c0b381e703c204141d581cf0396115c10782b3052612040f684ad0d0a030c0478d0b060621040a5882c8d0b073c26eccb304fa331a256c01f00264f64181809e890300b403086d50db61b043aa8efb24c2120413e8d9f06be3672240cdd706be373a146c2db14ba115211cc53f0471092614682831b5908e60f691b902ce073c7eb828f047209240f083e1119108e614780af095a078445a88c9038212042c6814b21c64d5488a823910dd12b614780af10aa218c0e084810b1a052c8719355222a08e44224167839e072c0b3448185820ad44274457839e084a22ac1cf052336fc13e8d9a83db04140f686710cd2091e1f18eee83db19cc33881ed05224cc4411931b103a1fac047935683db0c0c338824703da137444141ed86060c040f686ad051e16349ec84dd1046115443941ed860607b222ad02727660e945ac433183860322183c6ad0b5d0bd63f383dd10ad091e1e68105048e0a4e149881307ba241a149c3e107b62002124c86307c21f9a123c5950ce24fea109d0d518ed059e6b0827d1ae504160b3810507ba0f5c47d4167900a04141e78800820b0a3c082819b048e059a0cdc6ad0b1a3d520b3c1050426066c5b2922f02ce489c23f848103860a3c057942906921ab4147858d061a073c0e585af1dba1edc3d7860508aa456c7b1811704920a4c158830682cf084c082828f0d5a16340b387b70b5d05be255816e83370a3c47482ff06020bdc43d883720b2)) (q (ReplayFast.packedGroup 6 0x13c247dc6630cd612e247bc079017d23d606f8d008fcb14743f248f1811a2832474c1df180e1d9415387f909e1238e82684b491c323ac0db46c7841a3f0a241c42524b61b1c3aa80070905235e03a88d7217121e643c8b6291bf401c1f248dd89fe19042dc8fc291af01d40bb817f009e1d6a46ac42f050e45ba469c1c70eb1233e07088669197249438148c98cce173245fc3cb07c922e63f580a0916b1acc458c8ed0ced22be93f8aa1154a229615e86f69147254c4a782bd12bd22869b58de8911f057424b48878cc61daa442c6890d3216fa441c2871c3122066c382371bf521ee27d8037237d21de87a8dbc90e73c542644871a1fe45a2437c9190b7d21b665e82351b05219e3b2827090c7194c24c485f8c9e058242bcd2f04f6369a0adc2d70d76190a0abc15b02ae009242ac6430c1a09c2429ce9d26d2377c1bf8dcc909f0c4c09281b683d30b4430986b321fa190c29385330a7e323c381859b03d121361748f30908b013c02681b6908303b42ed9160906f10dc8e145a9805e0e5c2d4482d89fa460a415c4f91ff1209613f8ede902f110c899481380fa06da407c287258520361bc83770aba125a404c24d263d201627b81d69003297452786f7057a2942031c06319d11ff603193d28ff7018ca1c47f980c6512a0a9c06302a50bc603182f0802b018c00a47f780c64c123fac06328091fc6031935c88e3018c23847ef80c648ea3f5c06324b91f9e03193cc8b9b018c2e647e380c63b123e9c06327511f1603193de8f77018c92847a180c648f23b5c063249d1d96031907a8eb7018c484474d80c643b239fc0631e0d05de03181768e6b018c3e9472780c63eb2390c0631ee91c0e03188f68c77018c31d46a380c63bfa34dc0631e4d17be0318ee88977018c77340dd80c6037225cc0630d4506de03181b6894b2a3c545443f837a1cfc2524435838e3eca1f6c063279a49ca17ac2c708ee47da146c9250c8509d63138f5e836b09d419d41b1934a2ecc1eb899e834b114c5af40d9a3fe0eb48c3875a81af03141cb874c80c730bc8eb81b500c62fc431f84b880c706c40d2813909f6177c06c80d700c630cc8e28be90b8a103417a85ef0f821c5414680d700c630cc8f391e317ae3c2c5f7428d97c600ec14642f580c630cc8e28be9081a1c0a06cc0d700c630cc20382f509f60fb45f1803b21f21d443d680d9238a463c5f440d98bbe0fb45f18bd9089a0f9c28480d887db13ec2038063186611042198bd917d2171406a843507da114c1af8be4886b101c06b87790f76463a17ac06318662fc4221843f17b22f8c27e806318662fc421a8be901ae4e120dad1d7036a0bd425cc0d700c630cc0d881a50dee04e423b91fd0e0512de0a48ff685eb018c61981b1034a04e48a891d705ea035c27d850b18110bd625c80d7036a1bdc0d885df0d361c0c7d381a5027203c431284bb1fba0d941e684b700c630cc8e282f4896f035c03184b9096e2d9c4fe8149118504162e281048e07035c25c86cd88ea2d7a34fc3650a2615022e1c4d90a8106d6310863f0a66170c34d802d03691a6e0318c331f5e1a6c62a8c0508164714631469b9f5e018c6198423081a2ffc8e28c4c8b8706c40d2813900c6400c61941b5897212dc61c81b50b8e17142e1450b805a0824881450989f23faa275c4f91f7d120e36d85fe86fb139c1be434f89c2180a146c0d717c63d7c5f841b581ae30647af8c3881b312e425b8be11ede2fa206bc76509d61f8c3f380d70362069409c80631866110460c81b1034a04e420380f10ed61cd4390803b09fa0cfc3a587510d821e1c06c8c6305122fc422984790e4e012435487c5069e142c31540d9880e13f401d81b1034a04e419f874b0d82475c34f81b501b21a6c14d90cf16ee0ba4270820d04ae07f206cc40709fa00ec19f87510f0e1d5436d806318660634078804918a601740e880d908f230a206cc5e30c4a30a43a587790d821c8403184b908a60d2c1f683eb07ae03643ed8ff713b20bfc50940d78362069409c806318661f8c22087e70692101c3b284eb0ed61cd46228bd518821b3461e828d0b8a00b402492670e961d543a886c10ef21b6c3c3834f06960fb41f5805d08f2142428580b101ae03640e183d70c4a1c0c24187a08fcf1f8c3f381b1034a04e40318c33088230623f3c40717be1b5c90b47e380c630cc0d881a523f604e23f0d2030d291d960318c33096e1f84601818d096a2fac0318c33080e1104627876518ae1b5e01686d721f11d960318c330882313c2038beb005a1cd462191d7096e12ec87c874b0eaa1d9436d8c530ec208140e88c0b05361d748678b771f4a005c17484e7048a303c1be87b518b51f863b5828718c91b5e36b87608f1f08ec1d181748e1b1c343b0476b80c619cc6194767881605423b0c02d008e0824030475d841a46ca275c06318660f9c21a91c509d51d267c882dd06091c8e070818d0e451cd613e8063186619cc61c472388820452390c2b323ad13463ab877909a11c7e016820b24211c2611b94168dcb144c1ad46cf88a61a543ae912a867313f413b83388d9b2fc413e8be0820705a408140038072000a34dcbeb17b62fa434ac4531e3d1a3601991248b53031485644eb896e12e42758f6f0b523002342c4fb04fa4dd219cc33920b621322e1c6851825139642684fd20b6) (ReplayFast.packedGroup 6 0x39948494e9d9d3a420c6624e9d87120e4465b4e979b9233041d18df6845308a468441f9843e07e274ad0071f423b82743d0eb01bd3a16695842d1bd53a0e8788e27084e3b3a73dc86115b939e61e48e758d321a4c2ee891a9ce733e46844e71a1e238822e1c4e10b8539b62088eb29cd73b841f24e69932e0f845dc4e63a776398c6e484291be939968098dbe9cc7108c20f8dca8d1b4e0c65b868d1b9d3986a178875084e37f272fcc4b11f539662a893a09caf246c1e44031996e00c46924e5395020f844a04e51a1ba244a727c4d527e1153e6da8daf1ac636c46be854f1b6507e60fc84f08f6b4e0c6d746cb8f6a1b2c8a6438b9b6632d41c58dae842f361466082171bed235e4ac83d715c1025e89c809700da360238fd15511ad07a618981e889130a0c38f43d58946122216fc3d505bd32460008c9090230e8c40849bf879a26fa233c51b08cd304e11e8c128e1313dc384419b87c2066a67dc4af19f52f1e8888bc69183139c4604911800224426a0c5d91a81237610688dc83db1aa40f64e4d807643e25b2c3d916c902e609180b8921308fc4844e47891610cc26b837b003a136420147278af615d400084f086af077c393421983760862032c35700c90bc618782f09023152c40843f988360fe271ec6a7201d19f60e1867c9c7712aca1943ff84765062075c0eb07fd2fee0e28bfa8fa7071c9db45518aa21f4a6edcd231b5e203c6df4dd3878e147a6b6c1e11ec92a2e545898880df374c6c28de51bb601bc6b64e35998237941c28dda9c07380c6da4e339e0607e485f4e319b9a08ec65b4e279a6608ec6524e2395be11d456c4e21a70637221bfc37f072a393a1bfce5306fe39626cbcbab07ae265a0dac0390369363e6c78d969c3b35c46ea86951be1386e692827b1b3930260008c089c2f4ae45cb48519b9221440ba4e159b9234bc4078df89c27373c1438d249c2337dc6e48d851f22330261cc39f1bcd0aa661c81cb05512f964df8e9b1a0e0e2c73d49bf937e2f92707ce0f1c220b0c6858a829c2329b41628b969c1f294c6858b408463090c70482309c1b3834662901b197938367068dc5074637a2706c39d072e37326c7cd8f07260e647244e0985d2090a702c1511c81380e6d983851969126e24d8ccf10c515ae780856a9b1f3964720839f1cad334e66b8d8f0736334a6d2c7e708d9367e4658c8f2251366617c82309b2f399472383951cad365607481b69b27467484386f09b23049c845869d07e9363e66b8e469aeb139c2af8c510971351e6a38f98981323e46044d5f990e08246b74cdda652090a5f2ccdd1efa2f9247ec57b0d6a23f447690808c33186425c4d57824e13b26a5c3130d6a31242df488381e2220a6a3c6910c31350e1628d0b15a53506176826e9a7b01fc1bb4d39908a07fa48fc2ed0fdd21464288db88d371a6c48f4d378d5217a496d81ec9a43173489a4d0b85820b1c37b4d018c9e12e25f5c69117d52bbe6808d0b08e62bba680cd0115d9346e2e888f8957f4e2456982bb157d345e27a93970ad9345623a941b148133fe98b8cfe9a1f077c0fe8727980e1c9a556c89b1559342e23b8d0188ea2ba267fd2df11f133a62fd88f899cb10741d08ad699c3014409c4cdd9cf63df46764a29a59a4e7a4e1c4a10956270a4dfc39b07020e4c67244ad945212b2238c4711376129c4df447189524c1a1fac47127aa13c2095c12b07e9335e8fa8e57072e3372103cd69040e36d2665cdcf04fa3672664c311036d29760a08c7a900329744004caf996e08d46bf435b807a1eea028c051024e0d6a632ca5f063d318e141916e80bf13f4104805e8a9f0dfc037c54f00de0eb48bf91fe98bf157c1154c5d862613c430d876525c9316e8fb8b40863f29b453c831f1495316666b935e98af2fcc11d8c349003200437b82c71c6931569b38dcc98a3144430f4c4fa7a208aa626c4b3089d312e1199143188931262ba857b11da2f6a622cc0d046a2fca621c7db171d310627b937c987f32cc0448daa987b118c2244c398c360ab2619c1c924c530be30d8b6a985306b41508258984b14b42908c1f8c721c0a60dc07d2501306605a877698270ba413784e72459303e30d82b0981741247754c098ac613c23f1c7e3041d301603e822e87eb0fd423546558cb219546814887910e3e0a601c76b1e99300635386308fc714543f1480d85d23c8c406856297ff17343f3844c97fb481c75e4bf9849a083a5fbc6990d16190a5fad4451e052fc6915870297df0c4425c8baf8d362eba0d7c69d035e11ba5f5c56312891f7677187dc97c71a445f14be98aaa0f2a5f2c37f19fd2f8e2b1861a8cb7196c949487d831204f205fc01d017d129643e84a497c321140fd4a218cca28825efc5750d6a15ec3318bdb8c3612e25ecc31504aa095c0268bc297af01341004bd58d661f125e2c597048a0a3c18a86b9124a12e25e1c72704012ef625c87270c3608025d9c2a309712e765ce84a1171d2ebe32a84f08c33420430c84f096cf384c13d8d4696bf139c1174b59885e3452547c3dd15170f5c5c64a4f835a068409f4a2f87aa2682513c74d1f51288633684b88c37186c30b84f091c309141478315044a0bbc47049a382ba126231ecf6907ba268a31bc6370c7a12e24d2cf23229125f68d88254921f155c278490985de01f48fc49078fce))) (q (q (ReplayFast.packedGroup 6 0x11d43038e97117639c22a9c3612842073487881d3094a3f2408881090aa607dc735802491eb010c527813d055201d40bb88ab11ea228452bced31ca522ae0928fd3055e43342a08f1106c214042ed41778fe6010c0bb8fd30a82140c6768a47147228d415e8e7d0041176e81a8e0d2522228476f8db485530734291852f11560c4c09285db0aae16e42d984f10eca0aa22edc8ab0bb604f452780750fe6010c52b836307c6037c52f8a47148228ec23a87a294bf3d6c43b4a579d96010c44288f503a62daa455c13d149e01d42ed81770b761fcc0218811900236e463c8cb51b6a031445541778fe6010c6768a57148e28e451a8a4112720f340e0881080eb073401e8075226223ac0bb4a57808633b447aca47148224e423a92428bb714bc3f9813d149e010c7ac81a3038e42ec52b88f5055e506c7818bf51dee176c6698e3291eb23d41b183e301be297c5238a39146a4d8c51d4a5f90ee157452f4a578a5e148c0e685570b7216cc27887e71a8d23d6093903504222214237835f0da623d47758c6491370d8445f4811857a49c23a4c35900a91c7e44d8a568aa749a48234043808633ba045cd0b1a862a92021c4c30086022c0e581e883a7209c182408b9ea6130c28a80430a6638a409f81c70e3e006400681cb027a3e940458bf70b3617dc08a408b9f4a1454714813f038e072c3bf8305044e367a021c4c30a2a38a409f81c70e3e427c02980171ea6010ca108f571e22022c0fb90cd045a34245778407155a350c6be8dbd196a1d246d7408b89861c7c02980431e220d9428a85410a023d4c7ab94211c5204fc0e3909f002e3e9446f822f19da2afc7328dbf04fa0ba46cd404389861454714813f038e072c7a9852f0086165c2c888f903fa0aa4134830480871c7c5e684c30a2a38a409f81c72316427c02980430342072c09e8f53011616ec2dc855306ca31242dc85bb0a5e14548c58fa50efe324406f87650fce074c55f8e031c45074e8f18fe5080e200465a8db31b3636dc6dd81d30d89022e2d284c30a2a38a409f81c70e3e427c02981cb1ea639dc0fb90cd17622ab40458d431afa31e465a8dbd10223da46d7408b955a130c28a871f179a38a409f81c7213e33e40458363070a388a045c08b0aba0b1456f4bb190ee2ec46a583631eb539de38f8bcd09861454714813f038e427c7a98fa50efe33b455f808b06c61ad478c408b8b4a037c7648adf13a6255465a8dbd1b5e36cc0458477210933b640088768e3f130c8c581cb1e3a411c38f8fd70a6639dc6768bf69cef184c28a81cb0e051c7e26190470a2a38a409f81c71ebe3d5c788871f200e028c684932f06c23cb47068e768e3f130c28a8f5f0a8214047888f531eae411c78e8e29027e071c0d081cb027a1c7c7b28f6b06c243345778e6b12153dae7968e0d1cf53d9643b8e311d9e189c21183051a1608944858ba09ebf130c8238f1d0a2a38a409f81a1039614bc2cb8f651ebe3da61b18d4a9ecb165c28a81cb0b723244474861716d53d7e26185151c5204fc0d0813d208e165c12b871f1e3a072c7af8d4b06c20f8c86680df0aba388a7afc4c30a2a38a409f81a1027a411c2cb82570e3e3c740e58f5310ee352c1f180df1eb715747074e6b810239aa7a9c1c9027e048c7958f1d09851b3636686f69e971734873455389fe04bc2a9851c99df33bc6dc4f33879202ec8234f2d9902082c6da4f279f3636d2790c76b09e13c462818fc2920f024c04889288eff14543bf45538b2e00042dc89070b2e16e42a985570ff218745ec41b5800e06d2774cc89047631a275cc02f00b917ce28085408bdb156c2af863a85e7147c1b2416185e60582265c5f3099617b26e9cdd31fb9120e0e884829d1f09f472d4cef84163212676c5d11209335e823801919dd334e113827297cb18d4381451d9dee1b4c234846b0a3a4a62097d41b03f6147c0fe812f27a92d762c69010917b0394139480399a6335c72047d992360f0a286ceb90a1a108440142638fb222f4131498b87ba0f3c4c5426384c63a3c1ce8cec937f26fc5f28ee916b93c2e3ed8acc9e131b0477d4f0789fe149c4654eff8f12121277ec29d05d606da774c3a1273912160a4848482fb061c0be81b6910f19ac4434d95830605ec0db4be38d322f8a072c0e51b293b9e83b8a509dc7495c27394369da340dc7984d279a4e0a1c6eb4cc9a6421744074c0e901ca33241374d239da2348c1438dbe85273b8c65b82931b953b8e771839f07423312771cdfb0746330a74ec0df0ab9209e1748d088abb3a7441345598ab2157439094209dbf37146f5906f0506477a76bcbf725b1214687888509ce7348c13d8d9a9a031adc6804e6fa646113a673d2e70b9924f649e83e114b12ec61198e72807347dc5a24031806200e401a8ca496bb339c1c78e6e92e73da44ce83d717610f4e1e983df07a225ca1e9c97b07a62d72769c3dd07b6251a768c281050634d271acf69253901be71a806e9087210c6d14de19b4209f46f04ec581c24d2a751c3c5078643ac0d081ad26513a8670482729d3f34ac1438dea9aef157c2ad8636997750849d0488382ea37222d8cb5707c225c20afc88302bd0fd62d883f4870b35dc65d8385198932ee1ce8383197535de65e8dd9072237a21c2c3851bbd32b665680891aed06be0d7861897b70c4c5ed4e659b5e) (ReplayFast.packedGroup 6 0x217a032c6170d7200042908bf500ca16cc2bb857d16f6190c88d85cc80cb019430b4bf58c2e14ec0214b7d97ea2cd416182b516f92fd659a8b7105722e825f4c01723f123c64788bcf8fb62b22478c7db11e12f2672084171ca925e649784b712f118a63548ea70d5218a259ac6f7168a0af459a49ad9b7a36bc3c78cb48c2f185c2dd89ac91d70dbc25a470d9ace45aa02ac8eb00a9185e619820f157e185c400870c8c2f000478686170a2215f4442470d957e08cc3864bb18c363c32386c4c31b5e31e46b1870d0c5d2d664008c14957f083c0214813895247da03cc07910252ab65538adf05862b22545c7eb21711fbe07087ee94fb36bc65a83a11b7503fe07f8f1694e323e42df43bb877606da478c8f11311298649583d713a9241e48389bb011a2502032c53b00c91f0e5ac8ca88ad315a43e14a5f994a03146954a2783162d324d6c20f00c907ae0f58efa867b3c0419e49a78ca20c1249ac9d1011e254a48ecad507ae25522b4cf010ad123d62fc860109e122ae3f5809e8b4f05446d743f38b4e39120fccfbb09e225146d241a389ee46040ee4065808604f4527911b00ca14540fc852d0346289c0fe85b720120aa44d641f980ca1454714813f038e446c527813d00860fcc7929047040214bc804821f0b2e00040fc8c2f0d6a1d921f9c0650a2a010c09e8111021230cc1f98801063e07fc28f8e29027e071c45580010a5e0d942db85bd18ba383c8a982430ac215721f9c13d11560fcc6dc48ab888a11041b193ab1e2d0fce297813d0212044420380650a2a38a409f81c700021694021823307e60c7c28f81ff06ca005c2db85bd1156317404f86170a86090c7da8ec91b7a345c6d743f3808604f408880650a2a0fcc714813f038e30cc88d8a4f00021b4c78e81fd06ca46dc00b859720120f342de8d7506f2027c2788ec90b9a1f9c70b8447093a1f6a252c91d134d0c7e2cb8e5083f300040fc900880cb14e4032813d1866010c6dc893510023c347e4861701c23a8401e86990d22000429782230c35019609e84c311ea0c7c1af8363110a4eac8458065094923d609e84c3186600040218935100214bc2918f0d1f920abc30b88f909e21a4407084a51d420444111c223013d0dfe700827d1c950c7e09e84c3149e3bac619911b1f1e000402182330a5e148c35a892106fe16dc1f1836109720c7c38f84a5080e042447a8fc905f21fba47acc5110ce174c2e681511af2380472186cf247d0c7e35a88d32292420466f80e30cee10dca1b8ebf18123b24108831e86ff1ad409e804304660dfc47a8eef1285289e29680010a421ae480288850b7e3e949728d1b0c8526b635c80010ffe190c3e28b7b135a07f2111c0770446158a4c5c98b15150fce000812f0a3a0fcc84e84f1043e40222b5c4f50ad60cfa4d6c21f0efd0dfe1bf8cd90316363a4d5c597178d0dfe1bf887f19b121ce27b887303b124d6765880091770f5c45d847708e62f3a48ec47708e626b247ac1751c8122ee4d583d708ea2f22455c523000214bc7d28c5d17de335a366c6f708ee1b321bfc37f1c9238fc72048878c4e3432428c8150126024449a4815943a02344cb4811870e377a34dc3571a7111962328a268a2f062c05143f5824e18641fa86992812145a2edce8f1c0d155e02087ba89d3298453882b514a905de2548cb080cb11142208f16808705dc03280432236293c000867109d22fdc783836117d113a63388bf70e321554783421786c20f2a021c065042e05dc88d804309d246e40008557252215942ed83e510d9176e5228939147a205451c455789fe155c49286b30c8619743b58c8e89d3019410b813d2236293c7c780a3038e234c087813f2152073609180758dca4cba032c21702ee010c03291b9039a401c03a8d09148a24e451c8a3107c2070c1ffd34f09d107360bb91b900ca085c02180751a124a445228939147a28e435681c30b164d3c2d74075a41604f2032c177027a293c02181cd00ca01d41ff8ecb038e043c086813f123a048c0408f1d0a660d1c2ae885114fa11cc53d43ff82ee14cc09e8a4f00ea05dc10b81cd00860ffc2ed8cf90ac2431c2d085151b3d176e09e804302ee085c527807507fe46e42ed835f06c60f122edc55d1ca626ec5408a6d0bb640841b0902c87ff037c1ff45db9142154e0ba8dc487ff4a441ff836311420e1451d43ffa522157451d83e511410aa60e68be480cb085c0bb813d2236293c0218f8f024e0b8446990bb039a14cc1af83610bb617b403242178a7205da0d1c0010d723f5c309864323da174434d417782ee32ec0bb85bb0b6600040d185231a95068e3f981770b7604f402181a3042e028c4084217821e12944008db8834700040bb85b3024e3d647dd81a311f905de1ff82a90fe6293c02181771d96028c68488ab148e28e45208a45127226c423a8607285222ec10b41778fe60ffc154804302ee154c44343ff8552293c02185a5201223d47658a5f1a12291c49c89b11a2a36146fb83ff1981297e47a8ecb014523d63f982a90b4a010c4438f590aa6071c68489b1148e28e451a8939057a36f465a8d7d07ff023c2a583fe910f221c5238a39146a290415e84751b71221e40080228aa74a847ac42a98552154c8a188868aa70aa43f9813d149e010c03a81771d9622ac47a83630aa6291c51c8a411362)) (q (ReplayFast.packedGroup 6 0x36e425e8db49cd7083c8ab83649ccb11147f249a1879e0f744d0497788ea25da730c7db16810fb682483ec9ab7356c6f348e991d230ba47bc24b11ed39063728364975b0f5c23a8bac86a70d4c72b4d7589422852680c6d9000e018262bcf2516d64c0a48fc94525a51a1e343891e98970c3c680480d9896315a127c55b049d194e24e826285d70bac406449b8ca6126a37ec1bb0df92fae34c8bea9a6f156c6ba48e9839e23a248fc693123d305623b8d36973b30545ce4bcb9c6a3902517cbcb07c228ba72dc52b09e1218e43184d91f552b9695b8ae49cab458c6e241138226042c0124e5395620f844a64e41a7063902725c9d113ba1e2c4954e498002245c44d4bf5811e2562430c8611cf52d5699c933296932d246b94b35811a2a9a199c091125d093e12792c6807300e45aa8bf480731b3401c9353066500e659a803890c321841ee895c9c0b23144828256979338145e48e5a9743070c4b74a2d945a2f4c5d0886b17753916255945c9c873f0c261412d83ea04b44594e3f83864b2a62ec62718b938ce0f7820e9c4703941364b53813e01cc03885ee966709bc189829f0ff1210e42191e493ff11d45a94843894212ac4ff471da43e378a288c67505f207542888001012e141438e857d02be3cc42258347002207a4136471d812e07541b1867505f20904310851104662ccc4218d2b1bd632f46f38f3109f605a474f871d1bc5210e6f58e03108521d673088751bf210b46fa41d583aa0b6c00080970a0a15e4335866325b22f6a703c9c708ea27020fdc6d31dc207ea701ce851bcd075610682cf0a22025c1198e0304820be433a8555000214141af83630a5623040ea844b217e057c2be8ca683ab08142828347002209b40af86cd03a9380e701820d0a22025c1af9049078a18f46534e0386c6025a6d2cafd12361c6268ecf791b45329e6958deb050e37ac6408da51ad1075664292431ace07525a4c2871a392cee31e8c22966700dc0198ca686672cec5a48b3306662d1a6adcc87018a330a68bcd5b1d76106c7574cd780020d7466b83e48a23144431c82d11c0e042404b843b000214142938d1705f209b2288ce071c06042417c85109c0f3f9404b45119f063d5c2e1851104e61492431d1c302aa218a362cd8f0d89380e04b804106c6478c0008505068e007c295835f080e0b3c12082f9219e345c34c8e01091e18f43624e0182ce0f226d2c4fb0a1535e60f88d78922707c448948bf86ba22fa6cfc91304051b3e6b48dd11b461b3c6f146c5990237446f38da31bb232f46f1802d00921b126c7cdeb1bce104c6f14d7d991634569dc8dea8c37186c16d45d7a2c213848c844698bae11a2176c29f05da12e2669c31104d9328e10e8252993f146c8474c5da126373a5f0c2871a5d0ef61de915724722f6a4bccd730412322a082cdeb1b8a04146f148c1928a422a346c3510c79199e2858d648a3345a4751435586aa242a04bc2ff012d105e32e866718050ee66518417193d025e181809686834db49ac409785f2025a17ec4ad0a3d015602a8024812f090428c8be1012e0d9400088a70c7e08cc2b286751cc633ec390858503d2343415986d305fa295c9b684bd1abd0bf67a38c5c812f000428c8be103d20f941e680010af214645f08d030b82229c31f862104661594159823f0cea237c7d28e6319f61c842c283b920e631746af8097219e23044bc40979cc641cc34684dd1bc2332c1a0803b19a61d2c04b8d8b09460bf267dcc17232605425f0c4ff1f064b6416d8511062623ea30bd43b22d1146616785190cea19c430b4979a1a612b230bc2050466398c30b90cf02a2384a30bcccb1cc6054228cc6750ce208fc120853f0dee1aa42be80010a5630ac10282330566185c203863319f6113c0788d1512f2070c938851916a5185e2be8be11bce237c731861697c32f8441a4253918a094a6bcc24d122518b6354862c817f3c943dd80bf022926764ce89328a1b401c8cf8ee08833143420c8ded082237226a5c0bb0405026e5dd84751769026604c809b0049351e0a88dc89a87339c301461b8c36149268dc1511b95218e7d591c309c2218a4b9c1751b9d18f631e89729a2f30ac47685dc9a2b054465b4d0d9a1a40746f34d0da72a32dc1c98cbc99e310246e34097a6ee398c3468ccb09ba0cfc855809699db231412b451f82ea372a236cf990d3a11b228cc9fd011e25da0fdc51f03f6146402683ca99b33b34791844899af0f2c57ec0b719e126764ce898915fa2592292c52505b5123e9c691ba8777123c1dd4cd3a4b213e47f64ca99f0a0d92632c151182d31764dd8a6d27322a02624c76b1f053056253849f17250efe13687fd04de03941df92e6907700648c846438c8620ea5facb6109422d4241ac9fb09562d42321c83517ea10a43214bf5906a39b47464b55894e127c5aa4b7ba7d63bdc16d446d824e11b43448b7a90773a2441d8e9108163ad25f0c4a7095227da5bdc6910d3218622d8ce690b61185e30b8b508f072ddc138812102710c3618687829173023c063485f8aaa4ffa074c0e904e1190e2098e808c2f2be44fd8b6302de25d22d8cb1b132e2de45dd8bb91e8629ea2bec57d0b6114d629a84b5137d15f61ed91128117022c967417f82fe22e219ec33d0ad915de0fe83570ca2077c60381fd03f62f841ab80170032) (ReplayFast.packedGroup 6 0x16dc31d8d20995f0e841cf8d129953220c6428dc9040a4db46549383185a176c3ae829b261e01342f74ca98a2a372427e8f4d0b4a07d43de8df70e9e1e9c2644c9789720a7c3fe4c93805a4572635c36303e905b60dd808f02d9316e42287e498934de46e64bb3a18e16845d94bff8d522ffa116c55f0459311666383a31b9d30ae5f182b097ff1ab45794383870637725f7c29b01d12f2e83b8ad2979339bc8cf451b98d60224649446388c6146c2e9861e977f05e425d4bb18b8644d25bfd02716812df645393c096e313dc81e9184966f03e45194a5181c6205a4ffc40d192d27e68458aee937f3f1c6004535896a14d413149afa23a0b0415b8b70935736a44168dca934b13f47b8499d85820adc55a434f89aa0d3a478c64f2561230e25488c28b4f008c2d348a5856a0b0c5bf4887914a2cda437c02f22023ae23d1d08b229210f47e0471f8f463b244438334812f025c121416189f23c12072c313109e03940b046198e3e3b9a0b0c07d02c108c6704918904610dde3df8f8b241d0dd66ae827b1c710cbe19784ab1ae90d063cb87990f8e1ecc9de862a84d345bc6e6406980d207d435a8377000214e44908677031a04cc09a811102120d048c688ab0a7a463409a8133031a0b6c14d829f1356288429788f904d2337418243418a7a0ddc35a806903ea00044908677086e063408881350266127429c826105662dec16d8313115614bc48c8a210b7e0a8c1e683e306820c141ba855d233e34f49e343759cc223c426e434184660be412186170aba0d043ed8e1680d307d41bb8133026a0b2c16b82ff209e042417b826d061e043c54586b504c200044908677086e14bc43785230d6a00044908677093a0f341f185b706c228848a4861f09ce0dd40348bd927a208ba034c7f71a1218642ae806915bd23ee03d8d3d0eb11c365f787ee87db409c528437783ea0ddc29c853d0d6a113400085bf1e32148c297859105e642fc1f6861a880b23a462d43ed83ea1af41bb8eef0a460724670836486ef0ddc22784b303ea1ad4130849d089a0fb420384051ede3c8c1b090cc880b07d405183e3079a0acc7ca8305278e037c2ae88f10e190fb60fa86bd04c20c847fa844d0d7a0c3c2db83ec86ef07d4227844d05fe1ad413084b30a720ddc8cb853d0b6e0d8416d911717fe43342024377889a0be479881f50d6a098417f823307c614e429e85b706c20b6c88b8bff219a101400e83771c2a057c2ae88e993fe1bda401c80d0fed0e4e1c98dcc8e1b32dc652882d1965160674e8d0887130e7c1c48d4c8aff37145e48de4847f43344d241f583ea14fc3388581100607d41b2820d047e19d42bf83511cc628bc6408dc50dae35a21decc6f050e322a11fc3bd03ea160429b852b06ca200c0108001047e19ac33a8447059e043c182831111be247c23187f88a23057c28846678fb62d122c0c6710b020b640fa458183ea00840008675059e15fc09386671cc614dc10683611182452484585551e461a740bf90730b01199e2bf880303ea0004824853706c2230427385551c9115fe401867503ea0b3c01086671cc61c348a1913f0afd1c3629b802111bd199e40181f5059e008488b853711bd16069bb820506c21604665821300761c322c0c581005a359c8b5866691bf393c22b92d70c3e23ea433cca5050e331a3ecc3510fb1200e29e81f48ee3334c433427f9a6236a413f8dfc80d32b6456d8ac300d2274a30ccaa9154e2a5455787711545176e6fc827d1b4d16068b78c7a82ff028c01e817e8a2345bc6928ef51b390ef616981f583ea14e40108001114e14441de457f988a33ea288c6410c7e13fc96b84570e421f145bb8c17185a30dc8c98c11084609f48b743bd83ea14e401091171cb10bf65ad83d712e90a368048bd704a908fe33a844e83eb08fc65486710b66198c33a80210af615d435a823f00022f6c16d830f06420c0417b861911f607d48b88577236231442e984470c860a34657885105f90e2e4fc83d7125d0a36577828c85fb31a436b8caa851b4db49218938847f00842dd8cba83eb0c545ec897d12121e82010c28d0a7e144433a867105fe15fc1468241046600841b1835f040a39b45d8857d135e0b0c5aa40218a22160417c86750af219c417f857f051a0814120823f0466000401081f5200e14ac719863d05fa25b49218d5b041e0d9473f81f10dca247c5be42fd9006176a0fac0210a2219ac2c085790afe0a3400081f50a5639ac1b28eb111d107d633a80210a220c0c1468205048208fc1198001137e04f47c78a4f041e39ac80b808303ea242c17e40218a22198c33585810cea15e433882ff0afe0c0c1468241047e08cc2b28001041e0d5c61588df041e0d5c0108d3b03be301c1ab800117b61f9c10184470c863c945be8dda8043000410783bd041e0f34102800107ca26741c58e6300424a3c94d8b7c933b0d5c5ed8d4b07950e2e102858526b241cc4ce8bbf2766385a010c38b00412f262128d2a976332f46f58dd109f600cc0ec87130db2314c6404977a0de35222edcbcb17923cc42ed446992ee1bda0d7c94508d206ba146c0010a2213fc2bf82ff0ce215e43358663051a13fc00092d918922f6c5ac48e991d22ec243ccfb91a4621e200ac1ad002914462bf8510933311d44cc451185fe19c428847f5991e24943fa4e6d9b76))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc11d86df23091dc62fe84b308951aee344829f0ee1138e35d82cd09c51b1635582c7251905fe0d6817f209116e61ee91b48b6714f4037c523004214e443785bb0b7216cc00088d911c207d41af86130e4e1f9c3b282db0cea13fc000830105ee028c44791b1124e501c700848f11f61b1425e806e924f329c43a844b02be41241e482fc91f7379c6af894291c3008402148d98b6621bc0008bde919306c44c582c71285223e78e8be90efd21be29c853d06260c3c16d830f06262d62415c42f105521962819406872f13ec01682830416076a02fc397018a017a42fc049192506d60da886e8e33122c8cf4003884a000a326c189026a04cc545464b908a3c72274c1f500850e263269052842f085c38c4387935e13a21bac0470412324a134c2690ef6370c1cf8ddc84d309a41c4827b06ea38941c38b66871b000400880190e4a249a1c4cd4f071235141c68d3e8a234e6c28845298cee19343258528907744647d8864b0ced207e019802d18d1207689c9087282d1f961ee8aa68f473e74553471b97ea2b5a32bc65710c9134e252808d09a5194e2038fa90c8518ce26c84d510764582309c6b50a0219742ba85b311923c822c7cf2321fe434a249c71b1ac10e3e10687e486830b5c16a804285330a64131c1df218d096e12d813d0566412413189d9071e124c1a089df05b20b4416b89b1139a27444e590010e821cb439b90f727ba272212dc26313b2184c1c781090222272c2c782b3026a124c1a089df05b20b4416b89b1139a274480087410e5a1cdc98490f71392273c0ef88c511c2096a2c7c04304c6276424983410a7e277a1a0c4750681098e30981270f46277413184ed2292163c88c843b00d20eca2c7c2630c26049c27689db092604e409e81c9056627444e984a10fb5098e093861304c604e488b813d0f4627740e489d10566124c0938fbb071e20744e980a311fa163c3ed835f0ca5163e159835d00d223d43ed8735093a30f2131c7a313ba098c1d9c53d0085098e30989cb06a227541d989df0d52049c13183150d3a0c4c18889c921b227344e7858f257e276a131c1350c261e8c4ee81271f7618cc40e8a8b13a61c9c09a811106b20d44131835d00d210f42218f990faa1a4444788fa84c70d7c034844304c51e8e1d989df0c2624ac40f869d0c3a273446c8ff50f4627541ec885f069248bc3b787af1c79217e30983b313be207c34e861d139a23647fa87a30b4a452421d932e8f4718cc093838f103a0d440b384ed079645243ac8f9310be1e8a46cc6a7024e24ac0e489d1057a0f843ed88c70e8a1d0c37588d913aa0d442768cad13b523663d9892b212a39741d289d2903f184c84583491256049c79e89d5245e1dbc3c990d913b648a44e9465186d22d92309c9d709260d0423b847313be27641d9c611071e207435988a709720c3c188830486830ecc4ee83410c26513c4e84613868219444d888d920ee1e4c16387890c26277a1a0c9cd0ca226c44e582b720ee27448dc89df0682274a328c3b313ba413c4e890770a76344c4ef43b38766277c2d2865113a2344c725465191de0ecc4ef892b03864abc3cf87470f321ecc40f89b1285a16ac4e89365277e0d042c3858909e63c3c2f189ca876724ac0e192af0f261e242d28613139a0ecc4e88e4b056a272a1d9c92b03864abc3c987330f12184c4e687970e5a0e3c0e482f71396273c86889db189618444ec9309056e0eca309c6131fae0b441c78bd521fa194432789d7139e276c4c1849f1f9a4fac4ec4a618a622f521d9c2d513610e3e1c789dd076614e44ef43b3876629844ea8d1112550e3e2d2838e8b3b4d543a286eb0e764a1c064438f93ba24ac1d989d507b20e3a1d9c699216a16721c7c92b0162277435685851a7616bc16f87b70e760ecc1c789d29a7724ac2c291cc8b3b27641d585950b4216742cc84931a8634ec4954d439256277c4ee86ad1392207405781c30a7e26c483591b9098e27442398f6713ae27342fb82d117ed34ee4ea85a1139216544ee8699216a276423a94289a23070c0588d1113a60d044e890771a270b0c4e54d118d52161434c847508ee27644eb8f9921160fc41a489db0ee632b625089d28e5f14fc02144939a22274a1a0cd3b13ba1af449581c911de34441a0849d094e12844eb89db0c9e32b4397859717b2344c17b8fa11c56124c23a83f113b132b61a084a113b6129c4eb8d3b13ba24ac0e186a91a2242bc4ec84751a26131a397c9c9139624ac0e189b10d5234444e6857703c232b44ec84750e5e1cda656c9cd1396028c31983f11fa643fc39389cf04de097c6564d3b9256070c47789b11a220d044e5849d094e128416289d713b649c432789d907e242bc83090ff092e124c28e89cd0d3206a47d0876304b627221a0c6b715661aa4688892b038613143cc87b313620d042d58d1313b90d062b289cb058a1aa4688892b038613143cc87b30f261ccc35b82f71a76273c4ee8e3d068249c44ea85df0bd227644eb826113b64a6c86889cc9a771aa468881c3098a344e3c987330f2e1cb44e582f7139e34448278c33289e26c415989cd26124344304910f13b2276c8da81df03c2193c4eb89c9095e0fc494184969a230f744954cfb8d5a4ad25afc26d04de00745af4bfd97fa2282657ccaf1a21338698c8d42995f32bc9648e8a99a7) (ReplayFast.packedGroup 6 0x17ba08bc09d05a63964989830105ee0c8435b89b1154e2d5c4fb8b3d1a120c240a391b9284208bc115812300f2168408b8b4f12e206ec04680b107b21c124d8c09d02be244e3308c029103003c00e8880916f003c45b48f7837606f44c448cf89da143245bc01d194522064898bc690f716cc78c45ed813a17b2437cc8b083e321242bc6770c9e20ea429c39f23bd21462d986da81d7165407540ef81de12649b8481d817e0b6a40bc40b22dd20568758cf910dd20362ca90eb1e651e8e6848de9197a360c01984f710391c6e428871b04b51bce11980428dc702bc198462d8b2e49da1d0c2870de50c4627b850a813b445c04e880d17ba0c4460383a1088a30dc27d83748743219418843158c1218b2188d117013a2fcc1888c35062a305c1d0867518610c568c9809d101a05d460b4311982e13f48c9809d17e600d440681d90e1e1e9c18883150dc630348b48c2718391b8e27e803503b21c3c3d383a3282d19ee19591b7234510b657e83c4882b33140628de881fb10e433d4009801203f20c2c185116e10b420a8eb282c3171c0b092588db70d8c2df405d818a00a436d86e300ba001478947a18d4e16ba189c3130c3a1cd2391c0410e451d6e7238433068e003c0088ee28317062c8cb88168de700dc43d912f1a021c4a140c281041644ba35ec40d231d1aee3898037050e1bca34ed18d119d193604e864c8d2f1a7462d42fd833e0bf2343c09d0eb508b61168a5a8cb31a6435d45b9816e4f122c9c04d11ed160634b868689d70cdc42941c5838a38fa175c65905d5088e11180a288d714045f241d38466074a232c2051c850cf627a833c8773141c7a5438b9cbe342219ac0011c090c3e65083b885fb06b423242a98a020aa2142c28509d507e664793c083c317f49e040eb8b6616fa05fc0bf05fe0c0417b80eb13962a8c0a3894d23721bdc35487a281d730cc17f82f7060202fc2d991b90d7a513c0e4830f01d619843b581e10b6e0d8466989b10b9a12e421e813308d631420f0c673000216fc78c8eef0b224bdc47a8bfd11020bf4254838a824708ac1178c2900f103ae17f82f7060216cc35e80eb06c6048a075c5b318660bfc17b8301017e1af403480eb024716fc78c92f701463422075c3e3014643c476785811c62108c5a840bf8b6630cc159904f23721af4a2781c9061e000417f830105ee048c078864d219e02fc1e685b712420d8c1b083e3097218140f087a117b234dc2b0914919be3c5c034849d01d6192c0fc8e3121e23b3c2c084dd084620520fcc25b03f229742c98adf15da0cd4211936c8b2730543548ac50e3649d20fcc939148e28ec2dc8a3e83c302fc2db86bd061e000449084b906c20d8c17b944f0246433c61982ff0c9a04cc2d991b903921fdc68481e109ce158c628914919be3e4c78b41e18a5e148c00081f909e217340348aef0bb5035e0f0825f1ac102fe17b944f0246433c619830f05fe193409983010b6646e435e81c90b7e3c644428eef2652342406b852f017d035e66f89af09ba084c24089a51996035c00285a8817f16442c9800112323e6447a8f25017e01047204123a3722724280830f0d7a19843b585b30392513c4d88885000216fc47c85cf1f32164447a82f705fe3c6497b8eef227a0c044e6813910ae048c5778e41262a34222a9cf470aa527368dc89c90a020c3c35e86610ed616cc0e4944f1362221400085bf11f2173c7cc859111ea003c00b909b266d26c62db85cd136212e24e4c6bd05ee513c18781c90b6627242db87fd02bd27262df8f191dde4aa40af48ab807a062445549b19fea31424d7c04108763fea483c90704b64a7c49c47a1a09e1af4a2781c9061e165c5ec93c918361e824c1c5371cb51d3627f91a8836713fc0d986710cea19ac01085b325ae3ce427f853f0e9a16cc1028ab313060d841f2898b949e0f2a4c1ce63177639a45c78db5058639523a6d407027906ce010806f808613fc010806f08ae393c79c93a119764b5c72c8f4d0d6606cc1888217166630dc608827d18d638d461146ed8dda0c1a245c02d006e31c2201cd990485061645b8d1680f7453c24584e700f6100c0c2874c92af00b40ec8eed0e160f64784492b9e7e2a1a493c3911b2523ee1058c9290231c84021471185862ac2372c2771b5911a61ee84688d43096c2558f508d1f20343b2815e8c5f0e7c4084411882233c46e44411882210746f643898b360e2226dd0071eb21b920d5cbe316d5033e04e803d16a502760d58c37019e027426d8c16819f06ac61b8085013a033c608809d182e00ec8c9915f0e221eb434244db884630b204ec189013a1a840d993f9169a22fc9f68b3a813b16cc04e919309b502760d58c370d421a3c04285bf186a0d8c60b80cf007630442e3827d013a145c61844db846606ac350868f0b7e0d8c60b89a50c5e1c3c3d388fb0b4a307426d8c3491f7062443f41ab835618fc88d41ab8356446c1898ecd180e077c34e830f0a4906ae47d83131d9a06aa48ed0a903e906ae89881ab061e062444b48fb96d208141198c07182e319427e8c2d083a102c1ba8be714a22fb2470ccc3047637ea46cc30313e910ae11f8400884b236421584251be92366697841d1a610f3e48e83dd079e255a447d02713191bc61c886f100da44ea42acecd10a921be1e1824f07890cae2aa832a8dbf)) (q (ReplayFast.packedGroup 6 0x3141b18d8e85bf0614159830306022a944a68aa70df62aaa0c2c30300850276684849d060215f44508b7f06c6027202cc13d0606000418080590966313428182df0d6614e429388a70d464e2c4584059860606144348891096219d402c8d091d9e389c718809d085e1b0c5a848918fa621a60e380010602063c0bd891d02fe213c5be82da82ff0c0c0bf477196d620020bec2fb00f2092c8fc817d0ced15d60af829b1a45153629887c4830b15d40af82fb06063cc476a818505f63cc441b8303060215343b88acc8a9b0c0c17d8f31106e43a439e87330ee21f920c2cfb9030a063c2a6483786020b7a3f2c2fb158a09747988f291daa2baa2bac3010aea0b7a2cec6fb154d15d61818301154a253400085750d660c0c1808aa5129a15ec87487450f36000433b864f0a622abc5589229154d15ee24e87e5204d15d687487430f66159433185750fee2ac22bac5750af624942ce4821954a28cc04582bb02462a823fbc3e10b551c76695871d1bd51fc624091eb1d3d1fb614d8d0e8fa314042e684f08f6f00b410481d88f630d448a444cda3da0bec90a4327899a0c9a2dac5b525ad00d601a84f5224d1dae1ed9364818319a40604749883e1a12324c8770bc63c9c6de8c79135a13dc1af87d1009236c22f1c363135916b682483c88a9b11fc0c6840708fe01660e3800106be0d8c281940d00b23fc409e9049068e04941508673001e0bec4898e7924aa19d4000854d123218f450188688a9b19d43fc8ca7110a18f223fc40708fd0e360e38107071911fe28194070fa503ee01b80fb03b90d360e08ef285bf3fcc7f84059906e41243b540258a9a0f3416f8b2b004a46e4589805905a22c0457c834d164e0d84170434d92ce070435782b306361d043968025051e4c2458486390c821954405858508dd016601280590a7e293202cc967004a46e458981c105be15341e6847f00422cac1b083630b5a47444058c791b7a36c46d7858900ae01641a684f5104116b61608af88a9b11fc01082df165600944b383e10a4e14fc2998a4d0a9a2c4c7968025051e0acc31f86390fb612744d8454d85fe11fe0128a9d15f214fc0e88a4c85bf14e4012c2df004a2c4a16fc96703820b7c59690010e8a1bac58d83dd0fb641dc25584a108ea27ac5948b2702aa1fc405483030b5a2a7216fcb2d004a1fdc5894025817e2cb40128b130fee2c6c59580251626259c46387430f660b7c54e83df0ace16aa16fc30305bd0c2e2ef8fc085bf2cac01282df162627ac4b388c70e8a1e6c7bf84ab16350b7e0128b130fee2cb2012cb2b165a22444b381c307c223bc52689dd05660b2c9388b0115f22c9c0f18b25216a1a6401241e38c120c2c1f081c30d4e162c16f8e3d0fda489c76e80290f621edc02b872d0f8e1cec08c862b16ca179c2f1806d08fe15340f186c9221e1922012c2cb1fa607f4093802501761d22012c351229208fc30a81271fa6072409c8af912ce0a3c7d880e30b720094486803d13d63d3458d808f09b927765968b2b11de29344b383e10386072457c82c524e23d6459347f785862be23f3c7e70fed276e31f8c8d13f1235e46b8f0a93b32ec44ebc6b511a5275613d8c46934f13dc8cd4413934e19da0c2c413030a4e3c69a42399c3209f411c41bd84b606f40dd89528827061468b8d35082635524bac97516c62d149d88b5a90df21bc643409d852648d42ae407b813a01ea455c09d115501e604e807882ff02740bf4613813a184a325c09d0c95274e04e8c9693a3027477e49cf813a33824e6c09d1765272e04e8cd2939302745df4557813a155a1adc09d06b526c604e8bf08fc702743f14913813a388a176c09d05d923f604e8d388e1b027438648df813a237a20bc09d082d0efe04e83be877702741dd47ef813a1fba469c09d1a410bf604e82fc877302741dc469b813a1a6a1fac09d07e911ae04e846a917b027445e42a9813a0aa20bec09d02f9156604e8558919702746bb4845813a3652411c09d19cd204604e8c248ffb027447e47f9813a28823fbc09d178518de04e86368fe3027446947eb813a232a3f3c09d1089018e04e80628f7702743fe4783813a1fe23bfc09d0fed1dae04e87f08ecb02743f54759813a1f9a2e6c09d0b99154604e85508e6b02743dd4721813a1d62382c09d0ed51c0e04e87648d470274390463b813a1c0a2f7c09d0c75167604e86a2897702742f744b9813a12ea06ec09d01b911be04e84b8836f02740db432187c24d4a184c09d17790bc604e86b50c9e1daa177c09d00023c5c39a88f48457003c9004143a3da04f2091c00103d1045e0e0858b0162167446340c3813a204205ac691175d029616980a5064202fc8dc82cb0b861e0c05a40c1813a244a052c0c1041a145405280bf1e9a0b2c5eb83212372170c5f78213154d030604e80a5041a0c849898515017e3d3416589550c96050c55b830b17ae1b4c56e82a123722b7c2e1942117de2a9c3538c1b09ba1dfc06180c501821a642c2846f0b5e2b6499d87b6814b0c8410681170596027478e80a50c95045e08b809d041a16cc72c4117813a0a8410683211a1213bc03c82f10c721a5c1778c05017e508205ac117013a4c4c1698e5910460bdc05a8d09154e2b0c51d82cb156e097c24940b5813a02d426f84d72842156c60f40b5813a08bc1158c05016a) (ReplayFast.packedGroup 6 0x71c01c801505b6049442280b703520d3c29288fd04a204c2028c0d7038e05fc01c8303002a177c1808051020e054c0db8155029e50fc0c291dd026213bc684808b032239cc0c38ac515d62b34800873d0e66434455d82d115da2fec7cc8ae8830f005406b8051038e041c0db814f0ce60554a1f818683230c0c0bf81c7002a035c0288107036e06140a7813109de34243398155287e2aac0c3c47f0831060e4a6859d154905e62f690a2820f06a4339819081af0c0c01c8183021a041c0e38015031213340c282fb01e205fc01c8303002a177c00083010cd2198409881790166161427781b704a60ac46848afd0116061c0c98aa515362b0406b8ab48327400439e8f630326253454a8aa927862a820c9d0010e821ca4144819304be2a646b689508327400439e8f630d622ae44a78a9707ae0a5c10487ce830f022c5198a39146a28dc800931d246d061600a80b78d121a4405b41838266010a0bfc671002905f651d8ad715be0bd45644039802a19c401c414d9b5609ec69941318cd2198423741139b7a0e7c6d740ff831243c204ec5b707c9014633992488073044c07f82d9013a062400a80010a02503429e80390b9e03f448d81cd1fe100e607f8113002a14f4000809d03120b64a06820d0a020c0c17d82cf227a19a401c82051daa0144863891b0b324b848248f41029a0d8c1b08419234e09a40128bb7177204c44ed414d878a0d7c20c91a710ba00945db8bb915de04c6a23814d1711014610682cf227a0b640c4850f038e04e4824805120ba18f41f289cf1bca101c3674113838e02740bd801501fe19a42e6866108de044c0bf81b682270b64167812718a103fe43e809c817700ec01b8d24813b00e43e981c7002a00040878107021a027416c90a3069e02ec4e488c515fa14f42d140bb813a005408782d90cd2234a04ec015021e0bec18186690cc20274684805917f24bda04ec0150cc219a4087809d016f1a6402c409d82f200543308669021a043c26681c7060600041808b6b08de08143f185010b361fd4457864880b317bc46940398ce6005200fc01f1bd20e4c6fd401f803e37141cc8dca803f0e5461c4015860600e40c680390cea005400f8d22802b00e40c7801505be12cc02c853f0dee027454a894d15562ac455381c308ee16343b540398072007c09e4039816e02ec0c4800100b2007c098830100720f9431e8de91b6a379c65e88a1074a2ab205bc18102f2016400f801501fe02dc42787e281ff016400f801501763f0407f8001121903fe0c0817901fd02ee27f803925ae02ea07fd2450fc502ee0c480ff0072007c0008f39042e02ec05b81131fca41cc0d940ff85f60054834803900b2081422b83e50c7a37ac07f840723d61fc46d184fb0d0a1f0438a81d7031221b207fc03907ca0054180863d1bce41a46c18deb08ae3f946e284290fe225d411a8aaa8073000402c85b301fd005600f8059000200e417d8303002a14ec2cb817d086a041c0868ced1f4240e42d9818282fb0c0c00a85b30309005617d8039003e0164000817d2456061c00a8254830f000402c801f00720bec0be81311f4240e409e8183838e06240bc810f020e0434462872110c621941498e63176a2eec23a91a682fb1d340be859b274105f600f8059000225f400ac25703e20052098c6b30a51042e80388e680732db400fc30305f60b7c098801f218618f4152401f8306007c3e983cd02620b7c17d83030306042c00f82b30602127425884b30cda19940c3862d07ca064c3fc9007139a431c286817d06ba0d442338fb900721a3c785413185be0bec0c1810b003e016418082cf038e04c41e687d3096212cc33683bf02be503401c413185be0c0c09882fb030608a4152c13105f60c0c0c1801f00b20814180816311421c747988e9f054a25342bd8aa484532184114863c8263060c00f813083ab0d8c1c2418385f6060c18180590e4a0b3c1364183830601c41818cd503a90a960af8da31a56380c6208ef483ab007c0c781d500b208140b182a4830707540c7922b03060bec18182df003e01641028163059e244c0af857d054a00fc90680a100ee22fc6f38dd91d7a37a42458ee4854b269428841d58cd6042c16f830103aa198c0c1842f08de07d42828cd50eca0a9409388de885f042c16f830103aa4e2c0fa42df8a7a01620c2c0590002063c07f41318cea1f4a00fc303003e0164000818d01fe04c4281810f280d04c60c6818105f6007c0c4800102c6041c08681331392231457e877f07ca18f414987a2803f007c0fa410b85b2016200fc50523c60104181805900023f9400f84070a7a042c9c584570656335c6d282fb0c7a47ac6f58dd91b46379c6f1868527e647ba045c08b1042048c4ce8a39056a28d202cc059030902ce39f869a80b3016408780b31fca07d2059c30300b206240c282fb030202cc68489c9020e043409988c5100502ce02c810f00b206347e08181030a0c0c0008301026228fc56690e90e7a3d8c39987e51392041c0868133118a2bf40128ae10166077c15893a282630b7c02c818d24560bec1818131085e1acc9e087ef0c9e20fc24f895a885f257c2f484771bf104c602c8185031a0c0c43782df02f2060417d82b303120c0421782db109e041c08688c502622bbc6fc92410bd22f2a217d22b0d66215c3f7864309ba))) (q (q (ReplayFast.packedGroup 6 0x2d211ac1a11831001e8978713000e1152035c06b09fa08d42d441e5916e0c8a05ac6b90a5a1484061828d016a157c0f242718b8e00ec22c426384c61b4c17b8e9484c7008c2bb42279a824c3c3f341e389522eea03cc22704e2098c4dd8079143e181c49981e3141a070c36241e3817e078a138c079143e11d411341e380f2287c1138475044e288c0f18079143e181c60087cb0f36020c499426391de28340f1822700f2287c30388da83c7078c506822711de26ec16289f683c70a3c113407980f202fc49982270c4220cc51188ef024e07244dd8f2b1eb2281c159876313ee279c0f18a1b06a202f477091490e421fec248942106f5089e11382b30512288c51282d905a20b5c4dd8a0713ee28343ba82710e82287c39690f70e6e098c1524227944a14fc1448a23144a26ec14a8a0d04e2287c14b8227140e182c15d87750e821cf43968f6321ee3cbc1314227852a28344dd8227144a0a245118295141a09c450f89330f1611cca218a1c854b0a245118a1b0b1624cc1f081c30576202a14bc28907ca24cc51189bb052a28341f082271b690a568dc8a2484c7098c4f342898a722892113c2c113ed020e23a873080f301e45128539051101e6506828f0d56188449981c106361d1439d808306920d4403c8a1b245e288a041c6ab1266070418d87430f661d143cd87410f8e422c302822708ee28740418a231efe0f8424e82698c0a16ac31585650615020e84586152292433404189af16ee10f44fb80690521089e49981c11e35020e0938831027a04e48248f9505660724506822720ee1f6c24e8083143a12b420f842108ee193c2b983fb1a6a289467486368107283415980830d3214e403c908a844f24cc09383cd07ae40d450d40839fa620c424e87fd044e17f447a83130a7a0b6a03ccfd3144a1aac49981c106361d1439d86eb0f361d04396831706920d641a88a1b01620f5c84a92eb20a20ed41d8867d010a11dc4f3858506ce127450e8079027a412404189bb027a3f4c41887fd044e23d41898268844f1ad403483431161020e41882cf201227dc5038eeb03be0a54887825d1416057c11388f480f320c408881091216231403c819d0106089410e830480f3049c03c9008851f0b0c4fb4289944609c617083491266049c138940b143509c605887d684d3081416d82e10da6302a133cdcd0ef6370a12acc8b06ea35ca128c001123e144c460409b813611dc2398bc0845f140435a861314e108a6805830683e3109469284211b910796627822e83af1c9c33b41cd89fe32420dbce010b5906be22084450ced03fe07f90f08327139c0d74191847613720c3cdff046e362a0c2c0230145060e3818ea082ff08cc32688a082f7012425f8e31192505e62118ece82ab0e8c41c41538936471a07fc23301fe42ec9b9414fa1e2220a0a1c0bb1c3615a40a6413784ee0794402412b80421e0c9d040ed8dee11d44fe40d7828619cc33881371e56035c076812b008503b60a185fd0c0219c42e881cf053e04c447c891b01da0f9434f40d781ae0be48f68ec281af035c33880ed00460c1416e91db028617f420386730ce2209c1678293155a3e8a0a1c5d1226a050c31f872e828714042e882f904de073c0f48602826f03b466c412b85f2050a076c12b0ba203b4139801104de47b433086690e0a141c1a38ec31e9d03b6076812b8ba2141c0e788f906c619a42df40ed826e0044066814f026217449458673026e03b42b98267003a0be417b82e90a0e035c01181cf0bfa0d8c0a9812b128a0d441754153993e187c26f837b078618f450188af0d423ab474d8d0707222f3a0a7c5d10ce604dc070801d05f20bdc174850701ae008c0e7891b1a12096c1f28152826f053c2e88507039e055448d83e5026d05562e8827105f219a409882ed054e2afa0a7c5d104e2141c3348661039e23e43e282ed077204f209bc5d104e2141c33485d1039e29c401182f901ae0ba4684825b0a0e2da42e8813705ee4a2c33986690cc2073c0a987c501fa053a0a9c91b26220e14564895515ba2b541ec93b11bce05a469541378ba219a4283800f05f20ba406b928b0ce6008c0e78d09026e0d8c0668439029f21842b986a11bcd04de47c86da821f38d45e882c32529035e01180d705f2028a083c1751b9a00b44d340d78ba2008c99540b786ae07fa045ced90e61014600088f8807309141478904802b00e400a4023802a008c01cc5fd021e00e441b402380a20c0c00a802305f61c948ee402380a20c0c00a800105f602dc011922d09be135c2ad863b2145008e011805101ae05fc01c8303002a0c040c79213011604dc2128e1a8117041c04541378306041e2128c54816f005417d8051060602dc0bc922c816f1a64348805102fe005400080b7020e141c7ff856311e5041e028818f002a172c01180d7038e106417e8136816f01440bd818f002a172c01180d7038e00e418183010c7e1a5c16d86031c3e141c20c838d22d9008e17d8051002a02dc2e78107004618fc89a40b381661492083c0150b9e0c0c0008fa1245a40e426f84d70ab6428c1fe86110c75008e06b817f00720c0c1808107070e39cc0118aaa820f035c67b40b786060c0417d805101ae071c0bf80391daa02dc0839025070d041e6db8e73031e2aac5b08dbb004611f47d08db2816f005431f830100a2) (ReplayFast.packedGroup 6 0x35a41888de90b66105a023cde5020a34ac1038c8102aa37ac13d8205041a14f46b4804700c21d8418886d51bd21b048d0865d06be374478f804b08a2378c2e78439192a19bc20083fd02b2039c0774207820a34ac6e2857f02aa37ac41682a0834b17440e585010c7e08341178fc282ab0414695828709f605546e281a5040e3d1c28493851b4621046f1420782aa37140828d2b050e3794213916e834b05546e281051a560a1c6f28427054e36d20aac105027a04142ef8ca71bca041469580370a2a08340aa86211e2216cc0d2828b053634720d2c1fd11a20b6a0aacde5020a34ac27d8287006e109c1fc8de31082368c0698377223d04166f281551bc604142058409034a3712082c1551bc637940828db5040e37ac2e282b0840f081c6f381051b6a089c1358dc5054f2234640426b840e379c2218501020a36d48f18ec106be37a44508dd1190213dc1754227850619cc6f5417f80a61d72082c227020a081c6f3815506ca05fc10682a704d6110c240417f9b8a39343aa871509fa32046b4817f0f6d0a9e106851d1b1a09ac6e983c1054e1202113c207034b45446f341059902081c6f38105040a08348b78d691b8a478c1888de8820b081c6f381551bc63794082844106be37448a481a4820b081c6f38155044e04120bfc1f502fd089e221863f176229544eb80231e8e165c792937a840f089c1038dc502aa378c726874b0ef2035c6d18c3b08f60aec8f78d83233e376215dc74f0f4e12743388de9003e1c22113c1551bc637946f585c5044e36d4158c2b11901089e1038deb1b8a379464092670ea21eb411386851b45089e6f581551bc637941038dc51902499c3a887ad0e9e1e9c2e2849d088e308407092051a1a07d46f488a10bd620f426486230c4a151c2a28edc840f05546f18de5040e16cc7328deb0b8a320401682b11b6a089c6b48f47008e0d7c6e887170d290ac627d82830c4e448c1cb42278a2a072c281820d11ba15447ab87c9124a13c42ee829b026a089a103c041040e1da46f542079bd213dc0aa8de31bca177c2e28c81091236d410387130f7e1af42f584810c420ac46b4817f0f6d0ac607080410a2a083414d92091e22240c80481fc840f05546f18c81091236d42e28de50ebe1df41af8dd10092486c22986951b460fac1a58d6901c21d7423d847d0756458400b837d1bb105566f281551bce0ac46da82bb040e37ac20f862709961f0438a83971901081e1588db50576081c6f484f702aa379c6f282df083a37141af8dd119023cb48ba42df8562081c6f4815505be379a175c04911f50b7e28085cf087a36d415d80e3240a22a466f8cbd0c6a1acc01181310cc20e9481f8705022a248c92f89050a86168a15dc28304ee0a846f542b1840e05546718deb04ea379c6f48de5083e371400f8e4d0ea21d3c3d687a70e921c246d1884d1b05081e103827503e9081e103827588762192103cdb502aa379c6f28dc5083a3cb463186711bd5055616f8155056237ac6da82830002478c6e2803b20de13fc6f2802118c609d44bb8517040e17044368515121d0ac68f181f482ab0b7c21b80e3057645446e2906f1bd248141b28cbd0562383445081550902154c102826a85770b7c6f58db505d63714640835f05764412175c2df1bd636d41418de5066e108c17584eb11123832175cf2d09c90b7e3378b691b8a50c46ec8de90a9213ac88c847b24c21d2c3ab836d00ce01b45138cbc857701246e842b19b8a3834450938284f703c413d8e9e82ab08ec0aa427b84f60a8606b8da2851f486c7ef8e4c844b023c048825a83b7163454d41af80f20ccc12d41ad84fa36aa04cc28f0c79013e05a90468037006c15085151c5208140278c791b7236fc01684fb03b61c4c36c875324ce36bc1af8c531b61013e150813d0a2a38a41508205024e006c8b9804f035a067c22280230aad013e6dc8db7102e36ba00dc01b05420a440278e37054208140c286710c91013e71b853700360a840d3819f024a1f8c090804f035a14540e582a9122202640d785f906b604f20d7c1a7033e04943f181ad0242026401082391d7e242c343888114ca136c47681af0c5a0d9200dc2a11c6e069c0cf81250fc60484102804f035a072c664826d00460ac400d82330436008426d8c791b62310442f401b840a1ddc11284db18f236fc6d884fb0092324c051801a856338dc1508125024206b40cf8cc91e46049c102853f027a3afc2ab83f31b7232d42698db91b5e1d9c6db42a9840a008432442a78a2a072c23589d8854b170c5d88291004203849028ea084b307bc37790b321623f2434c821b04b21fbc81142978d66098214acb5716820ffc57b4061806e45f4030404b80961f842ff428f80420cac9c583c2851b0e641c08dde8513274445e41699286514c52b409585061b9202bd0eb0a3100263708f8b02d20e9400440338a9613dc019857116e202543d280572829064e8ef8dce816b1ad409e82890b663c6429e80b50b2e000402183610a5e148c1b183e300ca0a3406f821d043e13c43e88193017e3e3c6178f1d0c9600340e3809f051e33bc400871f052223a2147c8010bc50a368048243034206b445542898b2e1c0c29e8001008614bc29184f1043e293c80440b58b2e000440886b90b2e00042a6852d0a4214f42cb8001051a0aa43ff8bc5043e)) (q (ReplayFast.packedGroup 6 0x322441c885b051e08246ef8dd51ae21584029909b061100261498279001237340a691de8013132400487a884f3101c89b841880131d4c018833b1b9634940048cb683eb07d411cc363003602661af83630b6602620fdc8bb094904de6e381371b39075e823907505e507360638a52835f008c12d41a7834e0734011825b12ba0bdc0d741cd834e2ffc16b872e834f008c12d92e3034d06be56381471f3a2b720d3cad1034e06bc3888af2835f048c55e82b51561069e43087da82e706bc9eb82aa827f08e4141827882570b1c424831b0d061f32063c02300c5030e05580ad22b1018e23889c30956127449483dd018e018c40d80c300420fc448380a31c0e34141b184e8818f12744e184ab08e224a41ee8063054a070c32780c707e2381c4e0812b0c0e177c314412b8cee3c5c35b89c5064226e2063c0631252193c40d80c3018e19dc7e08f170d6e41844e289b91c0e0c82063d1ab0c9e125c0ce81a7027e0acc87f8063054a24a40e185df0c023a944da80c706de4d1c4e08b7b017e0952063c9290386206c23689c1268e0acc15c8c2f136d030e3278497035246ac7f0848f0ce20084223844b06aa19ea031c81b0c9e1acc2fe81e100c63f848d584470896123c9fa8505121624945e6812a80c7193c0f085650bfa1acc494881b07ee018c307802103ae241c4e29091100e26f44d980bd0399002e0058a3b07ba24e2005c00b04b606fc24e8939095e193c51d8907147e2cdc06380c9212a065c0578a3d25ea28c42d086a901860a92063c6e70df205ca005c939096a096c5218149093a28ec48383dd001619e435886a90d5a28e41528a45018e3d243c687012215031e0a4836706d228f42ca82f503f61bf405480af1dd628c2005ca3b07ba290c0a481bf108e127477c84c50f2e1e4c3cc87850f121ba406480c7212a066405680af015600b451e8a3100160d9c7708349093a0d5c243867f08c20d445204357908e03548ac400b837e13143ca876d0f261e240a48ef9080e12141d383a901aa13d40058755067d0d4e438919e869f008c06741cf81c219640e7430fa5360f920c1c30f03050d1e0c4824286870f94199c63d00350cae5538ab715b633cc56143139fa60c4c48f88f5068601a2147c40b051d0ca61f086e2822f0f4408b42e589aa0b9214bc5fd052d03f628380fc864715e41c44307904613c20e7c1cf0e190bf634c8c5685f702541bf42f5905e2982175c5bd13950b96270835285bf4e943e142799a6a36b413c82388493025412442ab966a25c2049c22512be024c49b42a585560a9417c8a46854b008c4e382a509562a0a152c2a51526008c4e3904b12910aae5358a83054a252401189c7028e33ec7ce42a982923e72152c94915060f7401189c70956409c05f8a7684ab0f9400d41b1836209161b1801a83630d7c11385030a7a09146dc813d149e501c8db843b036245245d68218848b02fc4648a4f236d089e1b1853f0a720d7c00d863d0a0604f45278b691dae0f2210cc999133d0806011830483ff091482341e3882237bc6fa840b1b95064e1f0817a830732644ff8c9a82f705ec5ba8b4b05722ea20bdc8a5110d043641c8c7a809f013c032400d821a044400641059c421ed4896819281f7124c13e8978802736f463c8daf1b66152441e400d807a08cc01082430306003400940b382ea31ec6e68dc109ee05ea009c041007a0a4c0998027002602cc32780fb0cd21c1411381e3214614041fa40fb808200f41498fc12782398c78b81e31cd23cf41f28104816712b48cf8dcb1bf649ac6ee400d807a01040108243030604cc09a80fb0cda199417c82ff046612d400682d1059e02cc0f140fb9c1a03ec2ae41e38082026c65440b39dee1874798848d01650036020803d0306199433687050ce64ddc24e802104860be417f8233004e003407890cf03c6080430b82550aba01e40ff8ccb035a49ac6f041e3893a04d409982b3007a008412182330082081416c81e3079a03ec2ae935912e6398462184231995078e0108233008200f4706801b06ca14f4654868d0135060e01e802104860be40208013001e060c70682930aba19cc336856124ae0edc30b926f229214543f78e9705221b3429987ea830701e401e802104860be417f8011001e03c40f1849d0ce619b40ff82911d42060c13685d510123c320ffcb4112e22cf435881470431078e03c803d05fe08cc02081ff040a0aa429f851f03c612a45c782c316a107fe0208233007a008417f80130022003416f84c30a2a411c78e81ff03d20aac70782a50f690b7e238851e8523025414842ab8b2e1ad4490852f17b507fe12184e7043e3a840ff80650556508215dd19f0e3d0ac64958f88854f000421642a19342365a13dc5970b2a4aea135c407019a21d2117c02300f1089e4658c8e840f1aac3538ad0834b138426c81ff181d06560a382e482b30e7c64441558aea2d2207dc0df0ac20eea077c3c3085a038473a40e78d32118c1e5406182ce408a023c1951031006e0828d2b0036417c6da401b840e05546f581051a563794159827b0c7e3204245804706be3744194804900c23c4400d81a50b6620346d18de901a613dc07381dd01f64dfc38587130d7e3e2c043920f197a10848a58de681cf081c1198ebd1142164c01f88450add018664081551bd6011c0828d2b04f6) (ReplayFast.packedGroup 6 0x2dac7e08ccf006612bc15d8e0e806702cc0198291145a317474b40338cae3a4c0c183a3041600ca059c1050306082c059410585220412180ccf505e90ab617c830305ea136426b85150396260c2978a4f027a38a48f5887f055a1a6444d42f585fe136426b81cb1a06260c40042d58afa006a15cc2d11f490ad600085310bdd0aae7988524852b3c540ee4279924604c20f9c16f01d507a60f481f305fe07a60118a2b04f22e7c14a809113522d8c16081e90fb50a5629f829483e7008c0f98a2a854312ac1344295935207a45e9802314562d8c4778b9f05863cd40754279895603aa134c1c310950856093940a83e703ac0f9814705ee2e2a0f9c9a903923e74354834117a507a61ee80ea83cf19e434085ae83cb0bb434e414383e6431a08cd03720860c1207bc3bd14be0a1c68a40eb828607a408c80eb05f22e24011807904f22eec0a182b304d22e3c4cb81c106321cf439987450e761d0439680f7004a2d44119825f21a2443c17181df05561b2c0f28da081ef008c07b4119859e2de207bc99716a209a45c781c102860acc0f48205120201e418c87410e8a1cf4396873b0e6609e45dd82cf16f2182408c829501ee0aac1508b89221e097c0f38c7705c608548ac42ab83d2050c1678b79132e0acc12e8f23218a2ed48a4853d06920d445dc922f17550a8617c80ea852b07a40a1899704f20b3c5bc8bbb056609a45c781c116a20c643a0872d0e5203ac11982050542003490a829505f22e2214ad10f04be48dc0f3829518ed0a860f48143132e09e41678b7917760acc1348b8f03822d4418c87410e5a1ca40758233040a31bc17c8b89221e079c91b82958bce324a13cc14305b207a2134c1e905a6050e07582ff03d2050c29e8bb882872e3c87487450f3603ac0f48143004a265c2d283e11efe008c00d849d095a293c09e8f8f07ca18b412b800d0ae6431c0718d78828707a45c790e90e861ecc29e8b8f0d622ee47348f4481d7050c1348bb90d6a03aa134c1430b4a39a20a1c26917722b5c0118079028607a44cb80a30e3609e45c782d3196909e60df86ad03d20814480901f167e41143a28197015602b401691590dfe05ac0798b5084d3008c4cb814300f21c6c0dd8269171e0c643a286eb019202c45d583e3003509a682781e8828707a40a18b8f04d2413c5dc426982862e3c56b899704d20094180807905ee41645c44269839207a43ce82d516f22eec15c8b508287265c1598ad7004601e438d81c10d62050c8744263893a3f0485a41e984c646e45c786b1132e070429c8bb91cd2006c1f281e9218e0ffc01241e983be008c03c826323722e3c53d88ff16a207a416092ef16f21b4c3a082e10e5a43dc5da426384d2006c131829511fe16dc29783610b7602fc5c782790fb641dc24e809b264a3642134c263052a03ae1e680eb0541098e734801b17762ee4353899707ca098c5c782790f161f6c463809b093a1d043a190b50f8e1ecc134426380360f9414a81c9064a0b2c17f85b104c6431a14ac6b50d6e1a245c7827917761aac4cb81c106361d143cd8bb923a22eac7348e2b216a026a13dce35003507c621281f11b95001e27b80072111036e06d83ae84cf2fac5f18c50846b1574148807911ee0a52044cccd011238b2030c0611cad036e3178266806300c43dd40918122008c4e2409181222a244a381bb01b60a9411a8a6909521f7c3ca86f90da2296206dc0db046b02445448235151a11cc25482f704f5036e0488a89046a2a3423984a914d2296407c80db237229d211ac9470376024454484a914b208d415582a50fbe4ba43ca8a750df23e1c15a42ab928e06ec0488a89095208d44568091151212a413dcfb714e908d609380911512251c0008477054a502c45688a70d6618441708a85252229d4237834901621ac42c28772832b065411a8b38832b166c5fb859f0bed02460488a750046271487482ab0e8902460ca82ff128e2a040d38091018e0c040518cc2832b09ec2fe8947093a12cc2578a8114ae2714548814905ea0bdc7ce8cfd14b229a433c873909c6065217ac9c51502251c53a86b11f3909ee01189c519f6296413d894715023e740a382b585ee29a213dca7504f640043a28023138a0aae4a38a8114ae031c67e4195832a298a13dc2b305860ad4152944314c509e653d82c71775093e24e902682872cfc3a281970dfe40ec0b5413780462842081c60d0bb9036e7e88f5d1fa9014e0119214806704dc6e6403184da09ec489400983ea169431f867301ae0a4c004803104f200cc0298543028615a481f8cb680a718fc339800904f21ad4330870500021f4447a85b70b2a0a8400d40339b9a33146d58d331bf6053406984fd0205002631f86b50ce60a4c06b8cdf03c631b40048dcd1b5637ec6f88df70676172406d885b051e1d2c6ef8dd50ef20d841f785bf1dde11ec6ac400998da18fc66f867303c6002435a86610e0a0a4c06b80010b4a00cc7188d090ad2150c3e88c1b049e12ea019cc6d03c60a4c26487a50f521de43a9833b1b9632dc6ce8dc718f60cb42e480db09a20fbc0198dc308f6467c6bf40098a0218fc35a86610ce60a4c06b853d0b4a08cc121881d0012337c65481e31dee31b402984c90f4a1ea43d587790ea60cec65b8d9d1b8e31ec02e921b00360d846e04053800237346d58dfb1be2)))) (q (q (q (ReplayFast.packedGroup 6 0x6ae00081aa846f000449042358002268a118c0010c3508b60008e56844700045ed422180021faa0b3c00102cd081e00088a683ef000448d41d7800224620e5c001122d071e0008914834b000448541a1800218ea05bc237052a1c2204ec5c70fba209203dcdaf041631ea027c56701d500ce733827d1c1500260c2800905fe013a004c0b70012452c29e80230065013e01191530a7a02dc35a85b30cca4f3c03d85971e323cdc2378363071e013a03dc52f00f5004e395801280f7008c8a9853d208e067c04e80cf00f5067e35a85b3048d027629e806509860d8c4a1801a80f716cc05b86650d6a008c0c282f922a614f482393cf00f602743828c0909ce1274159853900d20d8c128801b1dde250c9b6814d08d2101204ed3f900d2019203dd1530a7a411c3829197093a16cc89991450a5e0274273859104e630242df807b079a01947dc82b302be199a04ec5b3013a01dc1238378813b45148cb9133096a454c38285b3181202747ca88e2813b14f482385d307f61d6484d8595013a006c29c88c90556153a066c2c105860a9205bc53d000216cc0668023232e454c05182ff016e067c78b8fc10a621604292419f8012033600085b30046454c9e780b700ca00fc9fc81a1000216cc06685070bfa33fc2fc8267026102de35a81a50cc2067c05b41a5800216cc0d0c9211e2d067e00480b4818700b4061419399f2225a0c1d29701b505b681b822d18be43020aec62108f1056627e848300050346a268a72808b011406886be82af10cc8a2414fa04e24fa09cc6070386023c25580c90152065c0cc8629079605b422e836701aa106c14283a681d32da4074813506be0d8c0d08bf707920cca074c0e90022149c07481f5000204142818641116103a609e802301d2293c1af83630a06000413a8557088a006c73c863c81d303a40208023242a04e4074844517ee00041b1835f1c020cca09cc10501d20b445bb85d903ea000427084e703f103a608280012092514409c813d03ea03a427084d9116904e6a288cc8826708c41218221232904161b181330c82004416880010a720d7c8a8904902720f2435186550f76041209cc69322a2149c1af853906c6140c09980110c8218e416c800102721d6c2ac84f10bba1a4c00d82d90c7a295c2be90eb0fda05361de8209169104e61b1835f22a241241e28539066504ce8a8813c824b103c2068d348243321c0ac8c7a821b00bc19f41078d5e081c56940fd80462802060c4650c91026e8a3944104d9025e05d81dc80fb004409e404b9d0e0d4a013c599042d0046339804b004e00040fa8501013606740d081c70392004404b852b125601f448d8217233e090c06b889680fb17e401340118136071c0d0807d004e140400880c10b9e11241af836302490306000891b27ee085a008c09b0342067c0ce807d004e00042808011068a030417290350561030604d8501000201f401383450892173c00881c7033a18fc004840703ea0d840518233018217cc49582b109e2081411f8543020e346c4218e1b073e0532060c0090a56030204dc07d0a0200240138001012e14ac09c8ff51f2a0484158835f06c604340db40978012030203ec0270a0218fc00486c7000207d415985df01e204cc09a84450222012c0b388b30972242c0ab815d00fa01cc03f91ed1a1230ac12187d50655012e004833300120f92013c5010c7e0024000802719c6008c5d890a3040a11b402581f5019e0a4c04d814e80972da4013c5010c7e00243639049004e0d7c1b18f95012e081429580fd004615cc0c190c7095a18f474c8ea91aa235ec64e804b1d55060e31f85012146002400081830cd20c1c02b82f91029060e31f80090a0243947ca809705a6008c851800103ea225c3348243060e04969fc83c4812f18fc0048bb0804f18fc2808009004e170c30140279f2a18fc28090e5000214ac301802311da173c24b84ad03e226ac698400981ae009c04b84450046033c0044097804e008c35a80bf0a7a18fc16d81250002234c85191351e4a060a013c501017e14f431f82db024a000449086b5004e234c85182eb0b2e075c6074027817e14f431f82db004619cc2918001124207d417782a311ea150c1898cff080e1ad42d282b3110a21441e680090146088c1198027012e29742b5814d2125025e04b86188307165c0d2410d91ea16641a14107820e0432089c19312d902ce2c58f552081025e11981511c35007618184d709fe00741068097208e005c8a98402812f0074106863305fe140c27f84d909ae072c1818d030a5e0b6c15180970ff208340e58d0305b607dc15181130486092c10e8343042e42d4059818317920a4c0754183826a00344858734822708f48038342812f16841268097019e0f94082c63d1aa609ea059c6530c86038c9cd401d8a6e0be426c813d23d60a4409e800d003a140c27f8303046602cc0718115086e36ec08987b4816700746dc82f909b204f48f5850309fe02cc11e91ad1b62366c6d7828f1b6d02ce1198e7d05221ed2019d153009d007617c801d0a061364297803304e63cc48f58ec510f2006a019c52f00360a442be401d855a0bd401981ef09fe136426b8403003a3a8412182f922d214f41e682ff0a060c0c11a403385ea0a2c27f82ad04860bfc17c850309b20c0c11983010a5e0d849a0813d23d6) (ReplayFast.packedGroup 6 0x5a208fc039131204e408f814101d5047e0978b111dc20d9c2d083ab131204e45ca86ad038600e426387930f121e5c3968785023e2e440b581690b7214320b5c62100722e544c481390386383c09041699622081405c81a5027a3b0c1598b6f1e7607ac87b411f824e008c8a484ed00f20f9c2428b92807304bc5888b950d5a262409c81c3023e2e5c70b92bd024e008c03c816906a200e48a48ee109da13141f3836717263bfc3c9411f931204e412a812f16222e5435689890272070c10a8b91014e048c5b7811f02da13143cb872d0a7e05aa0cdc12316dd05ae536860b056e0a62079c0f302d5034e4c481390386008495784c1172a127406980b70202193c5ce412f972a2624a148b950b1a262409783e5004600e48e6416d804600e60108079065e12a401c80eb0292385a0b4c3e5025d05962c691cc825f2d5400d410d8c42385c4c48139004204f4097810d171a0d4485a91490d123342097c1b100ca02d409741578c42383c6dc4141931238ac3cc87b311ca2e543d087f7277e161c2c485e50bc21c1c78787530466008c1228079014612a40468edb0f7a32da09cca8f033e2d52098c021040e4f02086c3ab04a9040610381e0814f04045a5896f014e0f7c5a040a7821a04045a586ad12de2d04033c4ab011e019c7ce408382622d0c15986f712de008c4fa8083168e00841a890b522921a6430a898b027a3e4c13a887f168232bc04784ab0c4e337c68c40838dee008c4fa80a712de008c4fa81bb02022d2c2d0808308ea1e5c3ca87990f0a1be43b686e91682023c09c8349011504c65a186f7004627d40538141168a054c5a384750261054e1a88127119d05261a88d56828311dc098cba102022d2c090896e814f04045a5896f014e2bd2090d427255e1a0c4df410182021aa429c86f68203008c4fa896f0202067c5a08b43011e12ac0588268821b008c4fa4107829240aa081c037027904064b783d707c22d0c0cf8b4a81170f8423a860708be066404540a782de2d02028c861033e0f3a01cc29701d50006008813d002214fc02180d30c6a000409885f50bf600e435986610e0a029c0108051020217f40118f25001a03a411a883b03c501462fa85fb020601440fb83428207197c2f741018cc217bc2fd85f503ee17f48dc803900a207a40128023038a28bc1ff85fd0bea17ec02881e9020212748dc8039004a07dc011898d14522e640cd8b65245e0d9c1a482e111e104062fe91b90bea17ec02881e903ee161451791cd111d034e2fa85fb00a20ad2067c5a5020d02ee0f287ee803b140400e40b78b663c5a04ec0e110a902661048956806300c41df40978dba362a045c3e101160cc2049c4a3209501ce0318079011a1aa425b899a80c7024c03c8adf011a267a010c67103ea018c52785b3004213fc2c185550b6a226a031c063047216cc33a844f088e00847278457003618f427f81cb1e72085c12381a902a501c69bb8dcf18f60a0c2f89121072d01be77c8067832e09a2031c0630cea0d8c03386711cc5019e011806306c600840c2867100de08141b0871b196e331c65c8c6909f201248b3810c80c7006c04c80210046028c03186751a19018e0fa81b2808f33e40b640459da2011a00cc26d04de00648d240378046001e0038205019e028c11981f50022083402289a526de054401b4045800e14f48cb93f9007e0d8c1af801b054e18f201bcc7b06ea3592003c045000e4fe41af836302d2006a003c045014608cc0fa80111882033c05d81d90e261d4c01b919700c64dbc7268c7b002208cc0fa8c4101760764389875326de393470980071b99018e00881f518de34cc69287e902a234a47dc914f09ce15640349436808b00dc06780a3279e465c8a98011008a4d24038806718de018c7b0407192f2018e0ab806280cf08cc3c8815700c64db435d8d6b0412320a031c503007e411c3ae8f1d249a0c7c19a869302063c42022d153014608cc067801126de01140fa8c4100c6025c3898f8b0176019c52e81010eba034c6ce404580ce349201bc0cf014608cc9e79153008a01c49fc801103ea00dc0398209010a0274699408586c6006c1cc838280e74eb4644403783ea31040428c87191231bc1de803700e502160fa8c41005a082403180851a6601cc6984085988202740398d871abe37740428dfc813b37fc6c48ddf1ae202160ff8f7a80e7077438787a71dca505c6c0407183e207d40388a5d00221d742278063013a03aa038c1f100cf424c0088063829a1d740af4045819e028c119804503e2346c0f8806314f600442274045819e028c11993cf03ea4fe49a4803f00e609ac090806300f229ec0228439092a128c53f4045808a37dc6978d850a9600dc4d34045988201141de8c8918ea31bc01b80b6808b310401681d90e161c3c3d380451a661c2468f4045928206ec42c807100ce02140b28045097a006c1868a4b200e40241f24121819e00fc13580a30466465c8a981f51a6237ec64384f713aa36a42eb83751add0276090809d1bfe37344078d32813b4e6c0a0809d1a62214c69241419b9e0e7c6fe409d813a372c2848da8813b018c1cf81411b3a3c74145809c8003000413c4061800201820cac0010329092e000831280ab000402a40ef800203ba0a9c00102a506de00081b6848f00043ec423d8002260a0fcc00103f1)) (q (ReplayFast.packedGroup 6 0x2047d0829118360bdc0fa8413026a3b1c0d24045895e016c0af91af0089016e043805b1c25021e00484af02be348c2c7804503ea0a7c66d922b07162184122405b895e0cdc2274049806a1d3c3d383a309e6505a00cc021000500160028dcf1a46012410281f500061e3c00c40499a4607d40af80051b9e4dbc64580490dae3b3c0c3815518250126004800526de37e4691815f26ee373c69a925b02a21d440a687870a2a05fc31988410a82375c0ae8df2800b348c0fa804906c6006c0028019806e331a002c15f191603141ce8005040a05342ba801905ba0ba404b4005a30a1b7c38980050db2016a035c03700d501b614d801880d701ac004806d010e19a433087050be5021e17c813d001201b42e191eb052101b600086b32886348c04e829080d701ac000860105fe01b4008807780121192036c009127a07341f6406b8206002417c82ff06060904119803710fe15f4527801b00d62fdc44d406b801215f400d8a4f0b860d8c44d91eb00261a643b8406980120d0a02fc00907c9013615380e301dd00be0508347013d000e0018c88803f209c8f64003805e007c00180410a060d8c717900306be006c21d8dfb07360a346628cdb27f2012c1a34039801201ac6848233104e08045af91eb05920b342e1402f80d2000c01783611baa00e41058dbd069e01a46e6802f1bee0d846ea8039041636f41048d7124c21d443d680111bfe108c4d28003009a34240e8920926ea36aa026c0691b9a00bc1b08dd50072082c6de800324c21d5438a80111bfe08246b89099035a1d7414d804d261e12ea017c0691b9a00bc036840706761d5438a805f00ee36f202fc003069e017a035c2330c99017e0348dcd0036000c6628415010e36f40088dff00d6017c6c48d71241206b44b8408780d23734017806d080e0cec3aa871500ef082c1cb83391bfe035c6d5406d803601a46fb8365001201a46e6800301d6102c2118df11bfe1a348b940698006140c8018dfb06c637dc25e801a800704f40248011189237fc6e68c891a66007c0018cc510561d5437a880f050e06d404693ee800704f46448d33009237340088dff11aa08246b8880f04660a1c4d28df7000614240b18dab213e1d72024c0091a6604f40088dff050e0d8c16a401f9bee373427e801f1a66496c3aa871500d2056402490f280d313f401781d9101e082c6ff80111b790126119815902c6028a00fc0491bfe01b40348dd5003e062c06d401f807a01dc43f888901420d1c1db801e80db01246ff8673052501260048dcd24ce108c3a587550d821de438a83971b7a0d3c6628e0d0aba0a4c0c6806d1be217141b08dd51c3a0124229820d06960fac2ac84ce80db1c6421b82430e3501a66e684fd009200f41a78dbd11f608cc28b81828073373402484fd097d005e8e193e91f61003e1af8814801301a401c86b510a216441b1887b033e006c281806d002214f400485b3079e250c6848ecf25ee4c3496082dd001e005c0eb8e2f208e10ec203849318ce099471340698a7201b401c853d002216cc06980090aba01a40758e63093a02fc0be90f102f238c2036c0d3001216cc036855d00da034c00485b303a901b611980390566034c00485b30b4a02fc0148087191231fc634854900da207c27b81a30ada1bc449387a50f5223dc3ab875306320dac9f38745016210fc37580cb254e0eb463d835f18f9021e11780bf001216cc121802900720acc47b83190e7a3d8c39982f9010e00e4159819f046e02d424e8011016d02d635887db018a0f5c6308b86810f1ad41088971130e051c17182e704be19144c0819f010e165c10f852f044500e605f853d0de600e40d880d30a7a02d429c8e0e816b16cc2d28c791b6636bc6de8549017100e601c80d306c600242d9855c807302fc06f81b1007214f405a82f281bf067c00d80d3001214f42d98c590a722322069c19f01be034c00485b304860eca069c02301be02fc06993af1ab234f42d98009048614f43518201112e207435a82ec81a702fc2d980df0012090c15980d30022080435a864f016e0984178865b093a0f3c46b801b0a5e0d8c2db81cf26dd034e06980090b663422069c19f01bd02e6017833c81170004098408792ca41e44ca4083820a112a032c6f7010625b415e808f13e500e60d88064805300e40458b97010e00a408681568053022c0438e0f172e262409c81c3005249c45c84029810e00a4045881d049600e6043808b1c1e029c5cb89890272070c07592bd0bd200e49a3879717221e040118db900f22dec25480f90861022e29c8028810f14f40144039931204e471580d3172d00a64c4813904aa008c03c812f1622021c770836700522e5c2d0898902722e5435681c30072131c3cc87b30a66149c0f383d517260dbc110408780522e5c10a8b91131204e45ca86ad038600e426387970f0a0d2479d819a8053262409c8b950d5a070c01c84c70f321ecc37487970f0a239405c834906a22e44303808b08b6117c0cc811b023a032c011802900f2021c36487f70f424efc2c3858909e6171438340b9825e2c442d0811f02d602e40a0813d004601e419784a90b7206940754141823e05ac24e812f162216841d5898902722e5435681c30072131c3cb87c70e5a1e1401082b3059e2dbc05383150bbe17a47e080eb004642d41978b910b72) (ReplayFast.packedGroup 6 0x2ec08e80f9026204bc057858d023e070c356816f074a4e9c5ae935503be03b415982af00c904c64f084ab15ed04be2c686ed0651047e07183ab0237017c00d40ad815a046c01189fa823702b401f80bb03e6009205dc0f501f2127405d80ad007e038c01080a70236006c011884300be193c0a19007043e07e408f80d301d60c840a988e8823f008c9e7411b8236047608f80f8823703e4056811b106a070c07c80a7007e1bdc08d849d0d5a038c0108843064204bc25580c7023a03b2097c6f7007e1ab4071802114a623a408ec12b0616418208dc303017503fe07a80a681f300fc07a8cb1014d03d617f80bb81f2008c056800f155603fc557894d007e02ec07a80a70d5a038c010825b02e612bc35b864f00de19dc078807c81ff003c4a6803f0046096c07f811d152903fe37b8023001e096c4a6803f01763dfc3cc87b30f261e240718e3d03ce2aa444c8367078e0d8477040f981f203d601f800f129a32c405dc00f00464b7412d40ad801e02ec05681ae8177008c05682ff014e02ec01f8cb1125d02ee253822f015b02ec37b91b9015902ee05d80ad814e06fc01f80e309524d449f240ab80de02ac056802d01ea456205dc0bb05661fca05dc00f01760bfc55340bb88ee06fc01f80e309524f943cb87c7017503f6051811a817730043418e3a807f038c01f80a7001e0bfc08340b3811e0a8201fc12f0dee1ac418b80b30386003c08381310f321e7c3748747285a0c6c04882b301fe096405d926501fa023c01f41318d6202cc0e184c501fa12ac01f412fa04e047e24e808a81f346e4053407580321572034c0f91185013e4c980a10052008c50c84ab009e0be48258ad2809f0284356899311162e1200fc107001f08cc0c2801f00423b3c684800300ea389c741804f001e38c40dc8509109a047a007c0211a1208cc0348363001d01d600f80211d9e43c4001802300ea18848dc80e903a638c408f842304e101d600f80211d9e43c40118233025e00e40b98074825f000c027842310ca38c203ac81f00423ba4001801f1d9e13cc68490f10466101c01c80e30a161bdc00d8cab0c4e01d41b192091c62058408f401f8022008409e87f30ce6000447080d3004621dc0148b6900f2342c71884a9000608ec2728339050632cc00f8ece823f08ec659404f809e0432061c08f1172030c1a6411d8946059206dc01901b5046e00c829303ea29f2069c0190525002600481f50c9a34240de825b020e0acc069811b256e2254a1a8ae08237034c8038051020e0ffca1a802481a7041c4a98acd21420f842548acb1d6e401c0ed400983ea193468481bd00220acc083803900122a9444f880b155216348038a9481a3024401180d3038a1ab4000808b0cca19b45fb849d0e0a14cc110814f1962489c8e689b914de1a042c6904b149228e419182f906ce0dbc0688a668233014400d410ba33e042a004c0091ca503a600480e881fb002407e411380121b1a087c0090225043600481e88123002404841078012069a082c009021d03fe004817a8183002406040ef80122d52071c0090af9037e004863c81ab00242e140d38012295a065c0091f8502fe0048b148177002457d40b980122e6a05bc009165d02d60048990816700244bd40a98012285a052c00916e902860048ba8813f00245c1409d80122e9a04bc009166102360048968810f00245864085801227ba039c0091605016e0048ba4808f0024590403f80122d5a015c00911d60f9200cc0190012011c2b2915106c6140c00d839d007e31a46528385198200ac3ad8cbf01aa103c27b8281196a0044663804507420fe418882050c423f0c655403f8012452c1af803f06c6006c8a88037031e348c9fb9197054e0f4a023c363010a006c1ce83991986008c9fc4045850e001201cc05b0046028c0228407008e022c359849d08821cbc3108021000600e47068c450aba4d1405d8ccb04e230fa01cc0210006018c01c819080c700241598861014a2f3a023c0230146021c023805b008a0024078807304b6069c350809700c6257c0838af080e70024010800301e2028c07f8d090072467c26e8de1072201e4039808d079a18f4a018218812f002412d81a70d422184353801b07ca0d842868009034e12dc8ea858d153d021e010800300b6008c0518045010e025c03182c505220a0c767809d0d421c8c6fe409d988a25ca04bc283198d021e01080a300eb002406085370085016e00480210046028c0af8d2300ea19b4332805b0036218431e88271a12430c97b89d280eb00840018023014601d4225405b9a460d8c01180a3089a011e00481f500060114011805b00ea10ec149804709ba021c41f4075808a008c03a886704fe0e94043c6a100f2128c046899a80eb3dbc11f835100d1016e0048045086e057c023cf6f1e4608fc1a8830f06650116010808707ee0fc432784af052e098435286b70402046403a8045008e016c04b865a80eb002413086b70402193c25781191f82021c1fb83f1008a011c02d865b16ee010c92281a506e201d204bcb7706ce080416e84070c9a04d41448e11104e002405481a702ce2b940598ae708ea2b8a043c64f095e43fc24b8201033a1adc19281f504c1016e257827521fe008402d8200808f193c257804709320464484805b8d6e0982023c045004612bc02391af0ac2))) (q (q (ReplayFast.packedGroup 6 0x24b467589648083003c54d403b858600fa018c03b00620814025896a807700c4102803b0fe60b5c020802313e1010601880970d5a081402083dd00cd00c6102803b0392010402783db00ae006c02686b700461fcc17b803f0146089415982cb01fa19cc01884dc809b081402640578076015600782ff1295013e1028041011a00ec0118085011e072435483dd038612ac03780f1119a01cc15f92711fea02da026c2ff0075012e8dc803a808300ec8dc803512ca008c03c81bb16460134012804707c203b49388b1d024e010458c929b00950136023896507c211dc07681208097011c01a8b2300760724356896507c2008c03c81bb15fe0afc304927101ea2c740128fd3024e3fd40fe81090222010458c8351216a1ec40b3805501ce01fc390404192ca011c05892270fae128c1a484ed163d00ee003803500760b0401f403b8076010402383dd000e3cd402780848083001c35780210076070401a8023008201e41f0801b00be00a459182c724e204ac3ed8b1d0bbe098a014c3e1005205dc0124041800e00ec0e083df008240cc3a2879b282200a42538024808300ec1ef8023000e008401a8d0b0df61f6c012849d01a500ee0038035011a2594011892d07b6029a01ac93b01220f8401a8007204e031c525403585fe003c51840298042093c0804013807e04f429f80210006003c016802323720344003807b058213d401d8c790026016c65a80350e961d54360805d1e5a0d8402f8db107560c9c8cc4013801e21fc009402789ce00b41a8802706e60dbc43f80290a6a471c07584b52146190a016c08305fe012c29f802d06be0d8c0118a4f027a010400d8275229201346dc805703f6014c03483c905fa083a02bc363005a04f400d802106be140c06f81b700c2110496f404d86c600b4025813d0036010452780230a7e020c010835f0a060414087822d025a0f14094808127f2090a025c02d010608cc010835f06c6140c02580cb0036000c0268007007e033463c8db11ac601dc27b80990121013617f80828097089c016c363003600dc0168041005a09d41b1835f01060044281802104860134717402d86c60d7c04180110a06015c089802d007e004404182330042000c00283bd169213cc776402d807e08cc010824301ee09d400c80031afa13cc02580c5197232ac0168099041221ca025c21301161c8c02540578022015c6fc803f01d22f8202bc011010600841af83630a0602241a280370486015c13a804d8882012c02680de80af008402b80de81130044044810d06be140c01f9407024a00140af8427085634b2044c503280e0d7c010853f000600440418503011200fc0028d2709e63b0401f83bd046638240368099169102260088088811731a463e8c7301b231fa02bc24300ae3824044c15f007d020e1b1800f023101a61b190ea806b00d43de8c6880b7006473e404f801e0c0c0834029a7020692003c04f0042003c011800712a624c417c803f130a051c014898f0c8e03bc05a86ad000201a425b8ef1131a03c41f38083037100a605a86ad052e03bc034898c800f013c01180a10042003c0528007020e02a404e82f9052e022c04f802901de043424e8147011e11cc37e805b0162085405c400780021acc01083e1015e096c50a88d905f20a5c5048029142211cc5098123042a052c04d8a0500be001c12f8088815f0f843568067005102960278023001e03bc052810704b61ab406440a585f200fc05780a9013e128c0148cfd0e72434409180a481930aa401440af8d5a022c103849d00523dfc3c9906b0e661dbc32882a91412279450790d10b422f5450240a181de013c01181c50042003c05080b512a624c495782f90f261e5401f89850e661be4368898d052e263c79490d104ba3f5c4bf40a1809e008c0e2800f0142038c01484a109821e4c3cc87330dd2032404780af1269038e050847b009e008c0e2800f032e00a419784c10f261e5439986f92216096c057c8d905f2282486881231409028608d804f0046071401080e3001e02bc00080f90c9e00a49e0849d09821e5c3cc872d0dd2032404780a1126903e604e8acf0e620be410a81230f2e00fc5c08ba310522dca057c04f0046071401080e3001e065c07c809d142a1ab405740f98002193c01493c1093a13043cb87950e5a1be4885825b0143236417c8215024628245098a05056e4c22027c04f014203e407780e30216263423b811d07d21e5c3e3822908ee1ab434180ed0c61047625480231261042e01480f90216129c25581368217070c05080e328221e5437c810b011e03b40e180a101f203bc0908477026d042e05081c30d5a03e40778269032e042c0908477004605c4508410b81da038a07cc029004203e4257810a81f300a401080f90217008c069c0d300d6028a07cc0a101de127425981c51d6e163407c806b24f103e60148021001e01d407c810b153503e601080f881ff007406540f9a33e090a050c00f020e008c05480a10d5202d417c80bb013d03d623b91e903d903b6162803e81c7038c0078a3881c70be40118a67012224fc35689b90177051c057cf9d005100ce04a8032815b04fc01f40a7827600fa032c2c30f1500fe0328023125e03fc01f886b12e10196011811d023e00fc07a80a7015a03e44218065169e0c840a488e880cb00fc07180f5014e) (ReplayFast.packedGroup 5 0x56c00440258026001400f8017219e0ba41698008803f004c00b8021006e04ca009c005002e4c3c5bb80130fc6060400f40138026035200fc005002e2ddc2708ecd007e008410782031e4a454c0998038802f008c00b8025000a009c795801e804f0a6c070801100420034728805304a6231409a868b04c2039200bc023004a00147958017003f476c0044017800a009409a829d01c2196400880170042003402982f900d6337400f4025802e0014021800d00a6101c007803f1e56001c01280cd1b5e054407f84c2804b001400b8043001a510c0294017859e083c0f78205000a0094029800d002d00961028017000a101c102800f02a2035c17c91eb0b8201c46d7401f9e621fe4223400581ae001200dc5010026032a002c103027a07d400f800f00360814007803f03ea000c0228005077a32940248f611a3e0ba4036401b8036054200fce13007d006e16f878f1891005e0078015003e008c12d8017004a24e200bc53f005200c4007802715de008c00b8ec31f2a412400d83510f6242d411f819301cd006e00780510235005e007802715de014400d805f004608ac85c80510036008494d83510f6242d4457801707f61a24348869900b219dc29b823d01821274015807500c5009e00f800f019e008c0e280150b1a00fc01c85f9006a00442228a4f041e08f40ef803b0b5e0f341e7802706c900ee2c687af0f723d8c3a387cf12a6257c161935a806b00fc03e80388063003c018803f007201f420384451a8d00c6014801f001e033c011825b002a00d41678db90062254c01d895e806b00d40678030806b254c451881312b100c61f0906b0e6100a600a82ff11de003c49c80910046096c012c16f14750056012804f12c602fc02086ad06060be44f280bb0029009601a805500460c5c0e28021007e00d401482c300960f843c587db08ee11d424e802500620134023889f1631011e014803500960f8479a811713d100c6014803113da224c0238b1c809b42d43d88fc1087a01f2023c8c70e8a1bac35783df0186051446387450dd61bfc35783df011e03cc0614035806214fc01a4029803e1ac404682f90606005404281471f3a011a00ac08700522c3c4b083e1009e2c1401f82c300ca1f6c23b8025002a278c2558b068053021c4b08021000200a432793c1093a12c465889e3160a412c02b40298052008c4f1402992c200a4026805785fe2a62014cb05010e00a44b04055809600c404b889d00aa009401189f1164612a41f086ad011e391405580b280ab013c58b8097002a27c44358b22809f1adc0188ab30069013604380931615012e02a896b007e02344b182c30046)) (q (ReplayFast.packedGroup 4 0xe42ed802d19960e8c67280628003000401f801f002200941a78017000e18e415c85150486093400e81a0800f005c07f4001807e003c1598017000228ec011800b01f9000617f8037000200440094001802e02441598007006e090c10880191282438c8e8801514f2168405e8001026a003407480dd1ca20b6a000c01701220acc00380370486084400c894121c60054002815f0a0e0002014c00f02ea009a012c00501f50006121821f043a086c00b80050002198433482db046220241114017804a081401f8017041e00b40048671005200f40c492190a021454002920b005e465c43f9153035608ac6cf81c7040500a6016864904ee009c0078005187e05d2013c0051b3a09dc6d74025802e04f2004c00f007e001404a80ad05f60544010840707e64c2c0044017806e07d40168011002d007e002801102bd005e01f82050027001400184dd0f1e332a004c005049200cc3c782fa800b00b4011801f0026001400b90cf05d24c3c0708025001a0bdc0044025918a12ea00fc005002e433c174801316ee1364070801f008600340298253032a032a00fc013000a005c86782e91e463b34007803f0042081400f8a4f04ae1a2c5fb8ab324fe0fcc2d3401f800a005c17c90ce8027008c00280170026433c1748b770baa3b34012801f01aa) (ReplayFast.packedGroup 2 0x8400b8001007e00b40218005027a008c0068003232e21fc08a8009063a036c01440038002005c002802d001e00fc004801b0006009c01484f70746001c1ba8caa800b00fc0008017000a130c00d8290800f00fc000800518f209dc28d4001800a003c0018001007e007c008834f09ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28389 : (runProg 6 (evenMask 217) (s28389,get4 s28389 0) p28389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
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
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h48 h68 h72 h76 h82 h88 h90 h94 h100 h102 h108 h116 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4014 u72 72) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,(R Z5112 u90 90),Z967,Z967⟩,⟨Z2133,Z6148,Z2133,Z2133⟩,⟨(R u126 Z3008 126),Z7568,(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4294,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1302 18),(R Z5282 u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2304,(R (R (R Z6799 u24 24) u68 68) u88 88),Z2304,Z2304⟩,⟨(R u63 Z3238 63),(R Z7754 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4595 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5436,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7014,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3458⟩,⟨⟨(R u94 Z709 94),(R (R Z4829 u72 72) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1926,Z5658,Z1926,Z1926⟩,⟨(R u126 Z2797 126),(R (R Z7403 u24 24) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4128,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1057,(R Z5160 u102 102),Z1057,Z1057⟩,⟨Z2149,(R (R Z6373 u24 24) u88 88),Z2149,Z2149⟩,⟨Z3071,Z7606,Z3071,Z3071⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4374 u90 90),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1375,(R Z5327 u90 90),Z1375,Z1375⟩,⟨(R u48 Z2350 48),(R Z6873 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3261 127),Z7807,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4688,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1644 94),(R Z5478 u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2678 116),(R (R Z7082 u24 24) u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3538⟩,⟨⟨(R u79 Z744 79),(R Z4876 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1942,Z5736,Z1942,Z1942⟩,⟨(R u127 Z2852 127),(R (R Z7493 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4178,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1122 94),Z5202,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2180,Z6428,Z2180,Z2180⟩,⟨(R u116 Z3115 116),Z7645,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z354,Z4444,Z354,Z354⟩,⟨Z1405,Z5352,Z1405,Z1405⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3318⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z4775 u72 72) u102 102),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1737,(R (R Z5533 u90 90) u102 102),Z1737,Z1737⟩,⟨(R u116 Z2695 116),Z7131,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3616⟩,⟨⟨(R u15 Z766 15),Z5067,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,(R Z5805 u102 102),Z2015,Z2015⟩,⟨Z2912,(R (R Z7522 u24 24) u88 88),Z2912,Z2912⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4232,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1238,Z5240,Z1238,Z1238⟩,⟨(R Z2215 u47 47),Z6670,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u126 (R u94 Z3210 94) 126),Z7677,(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4508,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,Z5390,Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6981,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3378⟩,⟨⟨Z669,(R Z4801 u72 72),Z669,Z669⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5567 u90 90),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u113 Z2745 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3651⟩,⟨⟨Z922,(R Z5088 u90 90),Z922,Z922⟩,⟨(R u48 Z2050 48),(R Z5980 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2968,(R (R Z7545 u24 24) u88 88),Z2968,Z2968⟩,(R Z3895 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4022 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z973 18),Z5127,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2137,(R (R Z6240 u24 24) u88 88),Z2137,Z2137⟩,⟨(R u63 Z3025 63),Z7572,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z256,Z4328,Z256,Z256⟩,⟨(R Z1311 u30 30),Z5295,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2319 u47 47),(R (R (R Z6804 u24 24) u68 68) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3249 127),(R Z7759 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4612 u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5447,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),Z7020,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3467⟩,⟨⟨(R u94 Z714 94),(R (R Z4850 u72 72) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1930,(R Z5673 u102 102),Z1930,Z1930⟩,⟨(R u63 Z2811 63),(R (R Z7409 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,Z5173,Z1070,Z1070⟩,⟨Z2153,(R (R Z6380 u24 24) u88 88),Z2153,Z2153⟩,⟨(R Z3092 u52 52),Z7612,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z300,(R Z4394 u90 90),Z300,Z300⟩,⟨Z1388,(R Z5332 u90 90),Z1388,Z1388⟩,⟨(R u48 Z2361 48),(R Z6896 u108 108),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7819,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4751 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5489,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2682 116),(R (R Z7087 u24 24) u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3566⟩,⟨⟨(R u79 Z748 79),(R Z4886 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1948,Z5750,Z1948,Z1948⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7497 u24 24) u88 88),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),Z5211,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2184 u108 108),Z6540,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3149 u62 62),Z7650,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R Z377 u24 24),Z4458,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1425,(R Z5364 u102 102),Z1425,Z1425⟩,⟨(R u49 Z2510 49),Z6959,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3325⟩,⟨⟨(R u15 Z622 15),(R Z4782 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z5537 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z7136,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5073,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2028,Z5817,Z2028,Z2028⟩,⟨(R u49 Z2932 49),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4248,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1274,Z5255,Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R u94 Z3216 94) 126),Z7733,(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4522,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1478 94),Z5397,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2535 113),Z6995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3395⟩,⟨⟨Z689,(R Z4810 u72 72),Z689,Z689⟩,⟨Z1873,(R Z5575 u90 90),Z1873,Z1873⟩,⟨(R Z2774 u62 62),(R (R Z7313 u24 24) u88 88),(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3668⟩,⟨⟨Z935,Z5094,Z935,Z935⟩,⟨Z2084,(R Z6008 u68 68),Z2084,Z2084⟩,⟨Z2981,(R (R Z7550 u24 24) u88 88),Z2981,Z2981⟩,(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4032 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5141,Z1023,Z1023⟩,⟨Z2141,(R (R Z6350 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z7591,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z263,Z4343,Z263,Z263⟩,⟨Z1356,Z5304,Z1356,Z1356⟩,⟨Z2339,(R Z6814 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z7765,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4640,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5455 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7027 u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3493⟩,⟨⟨Z719,(R Z4856 u72 72),Z719,Z719⟩,⟨Z1934,(R Z5719 u102 102),Z1934,Z1934⟩,⟨(R u127 Z2834 127),Z7428,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4154 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,Z5193,Z1075,Z1075⟩,⟨Z2159,(R (R Z6386 u24 24) u88 88),Z2159,Z2159⟩,⟨(R Z3096 u52 52),Z7619,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4410 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,(R Z5337 u90 90),Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6939,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7835 u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4757 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2686 116),(R (R Z7091 u24 24) u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3579⟩,⟨⟨(R u79 Z753 79),Z5057,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1999 u47 47),(R Z5793 u102 102),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z7503 u24 24) u88 88),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4204,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,(R Z5224 u90 90),Z1174,Z1174⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7661,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4472,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1430 76),Z5370,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2518 49),Z6970,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3335⟩,⟨⟨(R u79 Z646 79),(R Z4787 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1796 100),(R (R Z5552 u90 90) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2727 113),Z7154,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3637⟩,⟨⟨(R u18 Z875 18),Z5077,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z2033,Z5835,Z2033,Z2033⟩,⟨(R u113 Z2947 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4266,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1285 u90 90),Z5261,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R Z6741 u68 68),Z2241,Z2241⟩,⟨(R u126 (R u94 Z3221 94) 126),Z7742,(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨Z459,Z4534,Z459,Z459⟩,⟨(R u94 Z1482 94),Z5410,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2540 113),Z7000,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3417⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1912,Z5601,Z1912,Z1912⟩,⟨(R Z2778 u62 62),(R (R Z7318 u24 24) u88 88),(R Z2778 u62 62),(R Z2778 u62 62)⟩,Z3682⟩,⟨⟨Z949,Z5100,Z949,Z949⟩,⟨Z2110,(R Z6028 u68 68),Z2110,Z2110⟩,⟨(R Z2990 u62 62),(R (R Z7555 u24 24) u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩,(R (R Z3994 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4044 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u17 17),Z5146,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2145,(R (R Z6364 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z7600 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z281,Z4358,Z281,Z281⟩,⟨Z1366,Z5315,Z1366,Z1366⟩,⟨Z2345,(R (R Z6843 u68 68) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z7778,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4664,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5473 u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),Z7033,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3506⟩,⟨⟨(R u15 Z735 15),(R (R Z4870 u72 72) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1938,Z5725,Z1938,Z1938⟩,⟨(R u127 Z2846 127),Z7478,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1086,Z5197,Z1086,Z1086⟩,⟨Z2170,(R (R Z6400 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u116 Z3106 116),Z7628,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4434 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,Z5344,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6950 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7844 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4768 u72 72),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R Z1733 u36 36),(R Z5519 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z7098,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3595⟩,⟨⟨Z758,Z5062,Z758,Z758⟩,⟨Z2006,(R Z5799 u102 102),Z2006,Z2006⟩,⟨(R u116 Z2896 116),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3832⟩⟩,⟨⟨⟨Z153,(R Z4219 u102 102),Z153,Z153⟩,⟨(R Z1180 u88 88),(R Z5232 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2204,Z6604,Z2204,Z2204⟩,⟨(R u127 Z3165 127),Z7671,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4488,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u76 Z1440 76),(R Z5384 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2527 113),Z6975,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨(R u79 Z657 79),(R Z4792 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1800 100),(R (R Z5557 u90 90) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2738 113),Z7162,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z5082,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z2040,(R Z5960 u68 68),Z2040,Z2040⟩,⟨(R u113 Z2956 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4280 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1291,(R Z5277 u102 102),Z1291,Z1291⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R (R Z6794 u24 24) u68 68) u88 88),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3232 63),Z7747,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z478,Z4548,Z478,Z478⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5424 u90 90),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u49 Z2549 49),Z7009,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3452⟩,⟨⟨(R u94 Z703 94),(R (R Z4821 u72 72) u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1920 u102 102),(R Z5618 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2788 126),Z7333,(R u126 Z2788 126),(R u126 Z2788 126)⟩,Z3697⟩,⟨⟨Z961,(R Z5107 u90 90),Z961,Z961⟩,⟨Z2116,Z6096,Z2116,Z2116⟩,⟨(R u126 Z2997 126),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u126 Z2997 126),(R u126 Z2997 126)⟩,(R Z4002 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4016 u72 72) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5113 u90 90),Z969,Z969⟩,⟨Z2134,(R Z6152 u108 108),Z2134,Z2134⟩,⟨(R Z3015 u90 90),Z7569,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z244,Z4302,Z244,Z244⟩,⟨(R u18 Z1303 18),(R Z5283 u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2312,(R (R (R Z6800 u24 24) u68 68) u88 88),Z2312,Z2312⟩,⟨(R u63 Z3241 63),Z7755,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z484,(R Z4596 u102 102),Z484,Z484⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5440,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7015,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3460⟩,⟨⟨(R u94 Z711 94),(R Z4836 u72 72),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1927,Z5660,Z1927,Z1927⟩,⟨(R Z2802 u102 102),(R (R Z7404 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1059,(R Z5162 u102 102),Z1059,Z1059⟩,⟨Z2150,(R (R Z6374 u24 24) u88 88),Z2150,Z2150⟩,⟨Z3074,Z7608,Z3074,Z3074⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4378 u90 90),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1376,(R Z5328 u90 90),Z1376,Z1376⟩,⟨(R u48 Z2352 48),(R (R Z6877 u68 68) u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3263 127),(R Z7810 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4698,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1645 94),(R Z5479 u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R (R Z7083 u24 24) u88 88),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3542⟩,⟨⟨(R u79 Z745 79),(R Z4880 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨Z2855,(R (R Z7494 u24 24) u88 88),Z2855,Z2855⟩,Z3773⟩⟩,⟨⟨⟨Z88,Z4184,Z88,Z88⟩,⟨(R (R Z1125 u82 82) u88 88),Z5203,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2181,(R Z6432 u108 108),Z2181,Z2181⟩,⟨(R Z3120 u108 108),Z7646,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z364,Z4446,Z364,Z364⟩,⟨Z1407,(R Z5354 u102 102),Z1407,Z1407⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6955 u24 24) u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3320⟩,⟨⟨Z618,(R Z4776 u72 72),Z618,Z618⟩,⟨(R u100 Z1752 100),(R Z5534 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2700,(R Z7132 u108 108),Z2700,Z2700⟩,Z3617⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5068,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2024,(R Z5808 u102 102),Z2024,Z2024⟩,⟨(R u49 Z2917 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4242,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1259 u17 17),Z5244,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2229,Z6672,Z2229,Z2229⟩,⟨(R u126 (R u94 Z3212 94) 126),(R Z7681 u108 108),(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4518 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1468 u30 30),Z5391,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2532 113),Z6992,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3380⟩,⟨⟨Z671,(R Z4802 u72 72),Z671,Z671⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5569 u90 90),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2750,(R (R Z7308 u24 24) u88 88),Z2750,Z2750⟩,Z3661⟩,⟨⟨Z925,Z5090,Z925,Z925⟩,⟨(R u100 Z2062 100),(R Z5992 u68 68),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2969,(R (R Z7546 u24 24) u88 88),Z2969,Z2969⟩,(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4024 u72 72),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z984 18),(R Z5129 u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2138,(R Z6276 u108 108),Z2138,Z2138⟩,⟨(R u63 Z3037 63),Z7576,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z258,(R Z4334 u102 102),Z258,Z258⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨Z2326,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R Z7761 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z492,(R Z4616 u102 102),Z492,Z492⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5449,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),(R Z7022 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3488⟩,⟨⟨Z715,(R Z4851 u72 72),Z715,Z715⟩,⟨Z1931,Z5690,Z1931,Z1931⟩,⟨(R u63 Z2814 63),(R (R Z7410 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1071,Z5175,Z1071,Z1071⟩,⟨Z2154,(R (R (R Z6381 u24 24) u88 88) u108 108),Z2154,Z2154⟩,⟨(R Z3093 u52 52),Z7614,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4396 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1389,(R Z5333 u90 90),Z1389,Z1389⟩,⟨(R u48 Z2363 48),(R (R Z6918 u24 24) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3271 63),(R Z7823 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4752 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5491,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R (R Z7088 u24 24) u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3572⟩,⟨⟨(R u79 Z749 79),(R Z4887 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,(R Z5789 u102 102),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7499 u24 24) u88 88),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4198 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z5213 u102 102),Z1167,Z1167⟩,⟨(R Z2185 u108 108),Z6544,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7651,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4462,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u76 Z1426 76),Z5365,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2511 49),Z6962,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3326⟩,⟨⟨(R u15 Z631 15),(R Z4784 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1787 u36 36),(R Z5539 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),Z7141,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5074 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z5820,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4254,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1277,Z5256,Z1277,Z1277⟩,⟨(R Z2237 u108 108),(R Z6718 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 (R u94 Z3218 94) 126),Z7739,(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1479 94),Z5398,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2536 113),(R Z6996 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3397⟩,⟨⟨(R Z692 u30 30),(R Z4811 u72 72),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1894,(R Z5579 u90 90),Z1894,Z1894⟩,⟨(R Z2775 u62 62),(R (R Z7314 u24 24) u88 88),(R Z2775 u62 62),(R Z2775 u62 62)⟩,Z3670⟩,⟨⟨(R Z940 u17 17),Z5095,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2104,(R (R Z6012 u68 68) u108 108),Z2104,Z2104⟩,⟨(R Z2986 u62 62),(R (R Z7551 u24 24) u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩,(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,Z5142,Z1025,Z1025⟩,⟨Z2142,(R (R Z6352 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z7595,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z267,Z4347,Z267,Z267⟩,⟨Z1361,Z5310,Z1361,Z1361⟩,⟨Z2342,(R Z6816 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3254 127),Z7768,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z503,Z4644,Z503,Z503⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5457,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7029 u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3495⟩,⟨⟨(R u15 Z726 15),(R Z4857 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1935,(R Z5720 u102 102),Z1935,Z1935⟩,⟨(R u127 Z2837 127),Z7433,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4155 u102 102),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1076,(R Z5194 u90 90),Z1076,Z1076⟩,⟨Z2167,(R (R Z6388 u24 24) u88 88),Z2167,Z2167⟩,⟨(R Z3097 u52 52),Z7622,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z4424,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R Z5338 u90 90),Z1394,Z1394⟩,⟨(R u126 Z2393 126),(R (R Z6946 u24 24) u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7836 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4759 u72 72) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5510 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R Z7093 u24 24) u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3589⟩,⟨⟨(R u79 Z754 79),Z5058,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2001 u47 47),(R Z5794 u102 102),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u116 Z2886 116),(R (R Z7504 u24 24) u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4206,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),(R (R Z5226 u90 90) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,Z6566,Z2191,Z2191⟩,⟨(R u127 Z3162 127),Z7665,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4478 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1437 76),Z5371,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6972,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3341⟩,⟨⟨(R u79 Z647 79),(R Z4788 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1797 100),(R (R Z5553 u90 90) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2731 113),Z7157,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3639⟩,⟨⟨(R u18 Z876 18),(R Z5079 u102 102),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z2034,Z5850,Z2034,Z2034⟩,⟨(R u113 Z2952 113),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3871⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4270,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1286 u90 90),Z5263,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u48 Z2243 48),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 (R u94 Z3222 94) 126),(R Z7743 u108 108),(R u126 (R u94 Z3222 94) 126),(R u126 (R u94 Z3222 94) 126)⟩⟩,⟨⟨Z465,Z4536,Z465,Z465⟩,⟨Z1490,Z5415,Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z7001,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩,⟨⟨(R Z696 u30 30),(R (R Z4818 u72 72) u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1913,Z5603,Z1913,Z1913⟩,⟨(R Z2779 u62 62),(R (R Z7319 u24 24) u88 88),(R Z2779 u62 62),(R Z2779 u62 62)⟩,Z3684⟩,⟨⟨Z950,(R Z5102 u90 90),Z950,Z950⟩,⟨Z2112,(R (R Z6046 u24 24) u88 88),Z2112,Z2112⟩,⟨(R Z2991 u62 62),(R (R Z7556 u24 24) u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩,(R (R Z3996 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,(R Z5157 u102 102),Z1051,Z1051⟩,⟨Z2146,(R (R Z6368 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7601,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z290,Z4360,Z290,Z290⟩,⟨Z1369,Z5316,Z1369,Z1369⟩,⟨Z2347,(R Z6847 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3258 127),Z7799,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4668,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1629 u30 30),(R Z5474 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2634 113),Z7036,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3517⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4871 u72 72) u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1939,Z5729,Z1939,Z1939⟩,⟨(R u127 Z2847 127),(R (R Z7489 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4164,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1095 18),(R Z5199 u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2171,Z6410,Z2171,Z2171⟩,⟨(R u116 Z3108 116),Z7629,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4436 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1399,Z5345,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6951 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7845 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4769 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1734 u36 36),(R Z5521 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2691 116),Z7100,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3613⟩,⟨⟨(R u15 Z760 15),(R Z5064 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2007,(R Z5800 u102 102),Z2007,Z2007⟩,⟨(R u116 Z2897 116),(R (R Z7508 u24 24) u88 88),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3842⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4220 u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1181,(R Z5233 u90 90),Z1181,Z1181⟩,⟨(R Z2210 u47 47),(R Z6612 u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3166 127),Z7672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4492,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1442 u90 90),(R Z5385 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2528 113),Z6976,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3359⟩,⟨⟨(R u79 Z658 79),(R Z4794 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R Z5559 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z7163 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3645⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5083,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u48 Z2044 48),(R Z5968 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2958 113),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4282,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1296 18),(R Z5278 u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2295,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2295,Z2295⟩,⟨(R u63 Z3233 63),Z7750,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4590 u102 102),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5428 u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7010,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3454⟩,⟨⟨(R u94 Z705 94),(R (R Z4823 u72 72) u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1922 u102 102),(R Z5623 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 Z2790 126),Z7379,(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3703⟩,⟨⟨Z964,(R Z5108 u90 90),Z964,Z964⟩,⟨Z2121,(R (R Z6114 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u126 Z3002 126),(R (R Z7562 u24 24) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩,(R Z4004 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4018 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z5116,Z970,Z970⟩,⟨Z2135,Z6168,Z2135,Z2135⟩,⟨Z3018,Z7570,Z3018,Z3018⟩⟩,⟨⟨Z247,(R Z4314 u90 90),Z247,Z247⟩,⟨Z1304,Z5289,Z1304,Z1304⟩,⟨(R Z2317 u47 47),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7757,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4600 u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5443,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2573 113),(R Z7017 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3464⟩,⟨⟨Z712,(R Z4838 u72 72),Z712,Z712⟩,⟨Z1928,Z5661,Z1928,Z1928⟩,⟨Z2806,(R (R (R Z7406 u24 24) u88 88) u108 108),Z2806,Z2806⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4134 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R Z5163 u102 102),Z1063,Z1063⟩,⟨Z2151,(R (R Z6376 u24 24) u88 88),Z2151,Z2151⟩,⟨Z3083,Z7610,Z3083,Z3083⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4386 u90 90) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1377,(R Z5329 u90 90),Z1377,Z1377⟩,⟨Z2355,(R (R Z6887 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3264,Z7813,Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4704,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1657 u88 88),Z5481,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 Z2680 116),(R (R Z7085 u24 24) u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3553⟩,⟨⟨(R u79 Z746 79),(R Z4881 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1944,Z5740,Z1944,Z1944⟩,⟨Z2859,(R (R Z7495 u24 24) u88 88),Z2859,Z2859⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4190,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1129,Z5205,Z1129,Z1129⟩,⟨Z2182,Z6448,Z2182,Z2182⟩,⟨Z3124,(R Z7647 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z366,Z4448,Z366,Z366⟩,⟨Z1409,Z5356,Z1409,Z1409⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6957 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3323⟩,⟨⟨(R u15 Z619 15),(R Z4778 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1753 100),(R Z5535 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2701 49),Z7133,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3618⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5070,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2025,(R Z5809 u102 102),Z2025,Z2025⟩,⟨(R u49 Z2920 49),(R (R Z7524 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4244,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1260 u17 17),Z5245,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2231,(R Z6688 u108 108),Z2231,Z2231⟩,⟨(R u126 (R u94 Z3213 94) 126),Z7683,(R u126 (R u94 Z3213 94) 126),(R u126 (R u94 Z3213 94) 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4519 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),Z5394,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2533 113),Z6993,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3392⟩,⟨⟨Z678,(R (R Z4804 u72 72) u102 102),Z678,Z678⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),(R Z5570 u90 90),(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨Z2753,(R (R Z7310 u24 24) u88 88),Z2753,Z2753⟩,Z3663⟩,⟨⟨Z926,Z5091,Z926,Z926⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5996 u68 68),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2979,(R (R (R Z7547 u24 24) u88 88) u108 108),Z2979,Z2979⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1005 116),(R Z5139 u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2139,(R (R Z6294 u24 24) u88 88),Z2139,Z2139⟩,⟨(R u127 Z3045 127),Z7577,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z261,(R Z4336 u102 102),Z261,Z261⟩,⟨Z1343,Z5300,Z1343,Z1343⟩,⟨Z2328,(R Z6811 u68 68),Z2328,Z2328⟩,⟨(R u127 Z3251 127),(R Z7762 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4630,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5451,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z7025,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3489⟩,⟨⟨(R u94 Z716 94),(R Z4852 u72 72),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1932,(R Z5717 u102 102),Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z7419,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4146,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1072,Z5176,Z1072,Z1072⟩,⟨Z2155,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2155,Z2155⟩,⟨Z3094,Z7616,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z305 15),(R Z4400 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1390,(R Z5334 u90 90),Z1390,Z1390⟩,⟨(R Z2373 u62 62),Z6919,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7828,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4753 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5492,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2684 116),(R (R Z7089 u24 24) u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3575⟩,⟨⟨(R u79 Z751 79),(R Z4892 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,(R Z5790 u102 102),Z1978,Z1978⟩,⟨(R Z2883 u24 24),(R (R Z7500 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4200 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z5215,Z1168,Z1168⟩,⟨(R Z2186 u108 108),Z6548,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7652,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4464,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1427,Z5366,Z1427,Z1427⟩,⟨(R u49 Z2514 49),Z6964,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3327⟩,⟨⟨(R u15 Z634 15),(R (R Z4785 u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u36 36),(R Z5540 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2717 49),Z7148,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5075,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨(R u113 Z2943 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4258 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1282 u90 90),(R Z5259 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2238 u108 108),(R Z6721 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R u94 Z3219 94) 126),Z7740,(R u126 (R u94 Z3219 94) 126),(R u126 (R u94 Z3219 94) 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4528,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1480 94),Z5401,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2537 113),Z6997,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3399⟩,⟨⟨Z693,(R (R Z4813 u72 72) u90 90),Z693,Z693⟩,⟨Z1896,(R Z5584 u90 90),Z1896,Z1896⟩,⟨Z2776,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2776,Z2776⟩,Z3672⟩,⟨⟨(R Z941 u17 17),Z5096,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2107,(R Z6014 u68 68),Z2107,Z2107⟩,⟨(R Z2988 u62 62),(R (R (R Z7552 u24 24) u88 88) u108 108),(R Z2988 u62 62),(R Z2988 u62 62)⟩,(R Z3988 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z5143,Z1037,Z1037⟩,⟨Z2143,(R (R Z6354 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z270,Z4348,Z270,Z270⟩,⟨Z1363,(R Z5313 u90 90),Z1363,Z1363⟩,⟨Z2343,(R Z6817 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3255 127),Z7774,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4652,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5461,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7030 u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3496⟩,⟨⟨(R u15 Z728 15),(R (R Z4868 u72 72) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1936,(R Z5722 u102 102),Z1936,Z1936⟩,⟨(R u127 Z2840 127),Z7460,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4156 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1082 18),Z5195,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2168,(R (R Z6394 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u116 Z3099 116),(R Z7623 u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4426,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1395,Z5341,Z1395,Z1395⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6947 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7839,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4761 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5514 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2688 116),(R (R Z7094 u24 24) u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3591⟩,⟨⟨(R u79 Z755 79),(R Z5059 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2002 u47 47),(R Z5796 u102 102),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2888,(R (R Z7505 u24 24) u88 88),Z2888,Z2888⟩,Z3830⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4210,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1177 u88 88),(R Z5228 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2197,Z6568,Z2197,Z2197⟩,⟨(R u127 Z3163 127),Z7667,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4482,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1438,(R Z5382 u102 102),Z1438,Z1438⟩,⟨(R u113 Z2525 113),Z6973,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3351⟩,⟨⟨(R u79 Z648 79),(R (R Z4790 u72 72) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1798 100),(R (R Z5554 u90 90) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2732 113),(R Z7158 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3641⟩,⟨⟨(R u18 (R Z885 u17 17) 18),Z5080,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u48 Z2038 48),Z5902,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2953 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4272,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,Z5265,Z1287,Z1287⟩,⟨(R u48 Z2248 48),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u126 (R u94 Z3223 94) 126),Z7744,(R u126 (R u94 Z3223 94) 126),(R u126 (R u94 Z3223 94) 126)⟩⟩,⟨⟨Z466,Z4542,Z466,Z466⟩,⟨Z1499,(R Z5420 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z7007,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3420⟩,⟨⟨(R Z697 u30 30),(R (R Z4819 u72 72) u90 90),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1918 u102 102),Z5605,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u126 Z2781 126),Z7320,(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3686⟩,⟨⟨Z951,(R Z5104 u90 90),Z951,Z951⟩,⟨Z2113,Z6064,Z2113,Z2113⟩,⟨(R u126 Z2992 126),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u126 Z2992 126),(R u126 Z2992 126)⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4126,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1052,(R Z5158 u102 102),Z1052,Z1052⟩,⟨Z2147,(R (R Z6370 u24 24) u88 88),Z2147,Z2147⟩,⟨(R u127 Z3063 127),Z7604,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z294 u72 72),Z4363,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1370,Z5320,Z1370,Z1370⟩,⟨Z2348,(R Z6865 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3259 127),Z7801,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4676,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5475 u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3524⟩,⟨⟨(R u79 Z742 79),(R (R Z4873 u72 72) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1940,Z5733,Z1940,Z1940⟩,⟨(R u127 Z2849 127),(R (R Z7491 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4168,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1110 94),Z5200,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2172,Z6412,Z2172,Z2172⟩,⟨Z3110,Z7643,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z346 79),Z4438,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,Z5349,Z1401,Z1401⟩,⟨(R u48 Z2465 48),(R (R Z6952 u24 24) u88 88),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 Z3299 127),(R Z7848 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4770 u72 72) u90 90),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R Z1735 u36 36),(R (R Z5523 u90 90) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z7101,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,Z3614⟩,⟨⟨(R u15 Z761 15),Z5065,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,(R Z5802 u102 102),Z2009,Z2009⟩,⟨(R u116 Z2902 116),(R (R Z7510 u24 24) u88 88),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4228,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R Z2212 u47 47),Z6624,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3208 126),(R Z7673 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4494,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R Z5387 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6978,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3372⟩,⟨⟨(R u79 Z659 79),(R Z4796 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1845 100),(R Z5563 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2743 113),Z7168,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3647⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z5085,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u48 Z2045 48),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2961,(R (R Z7542 u24 24) u88 88),Z2961,Z2961⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4288,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1297 18),(R Z5279 u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2300,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3234 63),Z7752,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4592 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u94 Z1540 94),(R Z5429 u90 90),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7011 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3455⟩,⟨⟨(R u94 Z707 94),(R (R Z4824 u72 72) u90 90),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1923,Z5636,Z1923,Z1923⟩,⟨Z2792,(R (R Z7399 u24 24) u88 88),Z2792,Z2792⟩,Z3704⟩,⟨⟨Z965,(R Z5109 u90 90),Z965,Z965⟩,⟨Z2130,Z6120,Z2130,Z2130⟩,⟨(R u126 Z3003 126),(R (R Z7563 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩,(R Z4006 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4020 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z972 18),(R Z5118 u102 102),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2136,(R (R Z6238 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7571,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z249,Z4326,Z249,Z249⟩,⟨(R u18 Z1308 18),Z5292,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2318 u47 47),(R (R (R Z6802 u24 24) u68 68) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3248 127),Z7758,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4610 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5445 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z7018,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩,⟨⟨(R u94 Z713 94),(R (R Z4840 u72 72) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1929,(R Z5672 u102 102),Z1929,Z1929⟩,⟨(R u63 Z2808 63),(R (R Z7407 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3729⟩⟩,⟨⟨⟨Z35,(R Z4136 u90 90),Z35,Z35⟩,⟨Z1064,Z5172,Z1064,Z1064⟩,⟨Z2152,(R (R Z6378 u24 24) u88 88),Z2152,Z2152⟩,⟨Z3087,Z7611,Z3087,Z3087⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4388 u90 90) u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1382,(R (R Z5331 u90 90) u102 102),Z1382,Z1382⟩,⟨(R u48 Z2359 48),Z6894,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3269 63),Z7817,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4724,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z7086 u24 24) u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3564⟩,⟨⟨(R u79 Z747 79),(R Z4883 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1946,Z5744,Z1946,Z1946⟩,⟨(R Z2880 u52 52),(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4191,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),Z5206,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2183 u108 108),Z6490,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3140 63),Z7648,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4452,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1412,Z5360,Z1412,Z1412⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6958 u24 24) u88 88),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3324⟩,⟨⟨(R u15 Z621 15),(R Z4781 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1763 u102 102),(R Z5536 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2705 49),Z7135,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3619⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5071,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2027,(R Z5814 u102 102),Z2027,Z2027⟩,⟨(R u49 Z2921 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩⟩,⟨⟨⟨Z194,Z4246,Z194,Z194⟩,⟨Z1273,Z5247,Z1273,Z1273⟩,⟨Z2235,(R Z6713 u68 68),Z2235,Z2235⟩,⟨(R u126 Z3214 126),Z7687,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4520 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),Z5395,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2534 113),Z6994,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3393⟩,⟨⟨Z680,(R Z4806 u72 72),Z680,Z680⟩,⟨Z1871,(R Z5572 u90 90),Z1871,Z1871⟩,⟨Z2769,(R (R Z7311 u24 24) u88 88),Z2769,Z2769⟩,Z3665⟩,⟨⟨Z934,(R Z5093 u102 102),Z934,Z934⟩,⟨Z2083,(R Z6006 u68 68),Z2083,Z2083⟩,⟨Z2980,(R (R Z7548 u24 24) u88 88),Z2980,Z2980⟩,(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5140,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2140,(R Z6332 u108 108),Z2140,Z2140⟩,⟨(R u127 Z3049 127),Z7588,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z262,Z4342,Z262,Z262⟩,⟨Z1355,Z5301,Z1355,Z1355⟩,⟨Z2330,(R Z6812 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3252 127),Z7764,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4638,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5452,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7026,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3491⟩,⟨⟨(R u94 Z717 94),(R Z4854 u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1933,(R Z5718 u102 102),Z1933,Z1933⟩,⟨(R u63 Z2826 63),Z7425,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1074,Z5178,Z1074,Z1074⟩,⟨Z2156,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2156,Z2156⟩,⟨(R Z3095 u52 52),Z7617,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4404 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,(R Z5335 u90 90),Z1392,Z1392⟩,⟨(R u126 Z2380 126),(R (R Z6932 u24 24) u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u63 Z3273 63),(R Z7833 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4754 u72 72) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5496,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3578⟩,⟨⟨(R u79 Z752 79),(R Z4901 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,(R Z5791 u102 102),Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7502 u24 24) u88 88),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4202,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R Z5222 u90 90),Z1171,Z1171⟩,⟨(R Z2188 u108 108),(R Z6552 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7660,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨(R u76 Z1428 76),Z5368,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2515 49),Z6965,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3328⟩,⟨⟨(R u79 Z645 79),(R Z4786 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u36 36),(R (R Z5551 u90 90) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),Z7150,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5076,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u48 Z2032 48),Z5826,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2946 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4262,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),Z5260,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2240 u108 108),(R (R (R Z6734 u24 24) u68 68) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3220 126),Z7741,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z455,Z4532,Z455,Z455⟩,⟨(R u94 Z1481 94),Z5406,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2538 113),Z6999,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3412⟩,⟨⟨(R Z694 u30 30),(R (R Z4815 u72 72) u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1911,(R Z5599 u102 102),Z1911,Z1911⟩,⟨(R Z2777 u62 62),(R (R Z7316 u24 24) u88 88),(R Z2777 u62 62),(R Z2777 u62 62)⟩,Z3680⟩,⟨⟨Z948,Z5099,Z948,Z948⟩,⟨Z2108,(R Z6024 u68 68),Z2108,Z2108⟩,⟨Z2989,(R (R Z7553 u24 24) u88 88),Z2989,Z2989⟩,(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4042 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u17 17),Z5145,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2144,(R (R Z6362 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7597,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z272,Z4350,Z272,Z272⟩,⟨Z1364,Z5314,Z1364,Z1364⟩,⟨Z2344,(R Z6842 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3256 127),Z7775,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z7032,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3505⟩,⟨⟨(R u15 Z732 15),(R (R Z4869 u72 72) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1937,(R Z5723 u102 102),Z1937,Z1937⟩,⟨(R u127 Z2841 127),Z7472,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4158,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1083 18),Z5196,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2169,(R (R Z6398 u24 24) u88 88),Z2169,Z2169⟩,⟨Z3101,(R Z7626 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),Z4428,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1396,(R Z5343 u102 102),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7842,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4766 u72 72),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1712,(R Z5518 u90 90),Z1712,Z1712⟩,⟨(R u116 (R u100 Z2689 100) 116),Z7095,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3593⟩,⟨⟨(R u79 Z757 79),Z5060,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2004,(R Z5797 u102 102),Z2004,Z2004⟩,⟨(R u116 Z2891 116),(R (R Z7506 u24 24) u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3831⟩⟩,⟨⟨⟨Z147,(R Z4218 u102 102),Z147,Z147⟩,⟨(R Z1179 u88 88),(R Z5229 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2198,(R Z6584 u108 108),Z2198,Z2198⟩,⟨(R u127 Z3164 127),Z7669,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4486,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1439 76),(R Z5383 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2526 113),Z6974,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3352⟩,⟨⟨(R u79 Z656 79),(R Z4791 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1799 100),(R (R Z5556 u90 90) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2733 113),Z7159,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩,⟨⟨(R u18 (R Z886 u17 17) 18),Z5081,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u48 Z2039 48),(R Z5956 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2955 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4278 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1290 18),Z5266,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u48 Z2254 48),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3224 126),Z7746,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z476,Z4544,Z476,Z476⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5422 u90 90) u102 102),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7008,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3451⟩,⟨⟨Z702,(R (R Z4820 u72 72) u90 90),Z702,Z702⟩,⟨(R Z1919 u102 102),Z5606,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2783,Z7330,Z2783,Z2783⟩,Z3688⟩,⟨⟨Z960,(R (R Z5106 u90 90) u102 102),Z960,Z960⟩,⟨Z2115,Z6076,Z2115,Z2115⟩,⟨Z2994,(R (R (R Z7559 u24 24) u88 88) u108 108),Z2994,Z2994⟩,(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4127,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,(R Z5159 u102 102),Z1053,Z1053⟩,⟨Z2148,(R (R Z6372 u24 24) u88 88),Z2148,Z2148⟩,⟨Z3068,Z7605,Z3068,Z3068⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4364,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1371,Z5322,Z1371,Z1371⟩,⟨(R u48 Z2349 48),(R (R Z6869 u68 68) u108 108),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3260 127),Z7806,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4682,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1631 u24 24),(R Z5476 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩,⟨⟨(R u79 Z743 79),(R (R Z4874 u72 72) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1941,Z5735,Z1941,Z1941⟩,⟨(R u127 Z2850 127),(R (R Z7492 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4172,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1111 94),Z5201,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2179,Z6416,Z2179,Z2179⟩,⟨(R u116 Z3112 116),Z7644,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z349 u72 72),Z4442,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1403,Z5350,Z1403,Z1403⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z6953 u24 24) u88 88),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3317⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4773 u72 72),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R Z1736 u36 36),(R Z5530 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7129,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3615⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5066,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2013,(R Z5804 u102 102),Z2013,Z2013⟩,⟨(R Z2909 u88 88),(R (R Z7511 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3848⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4230,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1236,(R Z5238 u102 102),Z1236,Z1236⟩,⟨(R Z2214 u47 47),Z6648,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u126 Z3209 126),Z7674,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,(R Z5388 u102 102),Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6980,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3375⟩,⟨⟨(R u79 Z660 79),(R Z4797 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5566 u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2744 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3649⟩,⟨⟨Z917,Z5086,Z917,Z917⟩,⟨Z2046,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2046,Z2046⟩,⟨Z2965,(R (R Z7544 u24 24) u88 88),Z2965,Z2965⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4292,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R Z5280 u102 102),Z1298,Z1298⟩,⟨Z2303,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2303,Z2303⟩,⟨(R u63 Z3237 63),Z7753,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4594 u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5434 u102 102),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7012,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3456⟩,⟨⟨Z708,(R Z4827 u72 72),Z708,Z708⟩,⟨Z1925,Z5650,Z1925,Z1925⟩,⟨(R u126 Z2794 126),(R (R Z7401 u24 24) u88 88),(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3706⟩,⟨⟨Z966,(R Z5110 u90 90),Z966,Z966⟩,⟨Z2131,Z6132,Z2131,Z2131⟩,⟨Z3005,(R (R Z7566 u24 24) u88 88),Z3005,Z3005⟩,(R Z4008 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28389 ok28389)
