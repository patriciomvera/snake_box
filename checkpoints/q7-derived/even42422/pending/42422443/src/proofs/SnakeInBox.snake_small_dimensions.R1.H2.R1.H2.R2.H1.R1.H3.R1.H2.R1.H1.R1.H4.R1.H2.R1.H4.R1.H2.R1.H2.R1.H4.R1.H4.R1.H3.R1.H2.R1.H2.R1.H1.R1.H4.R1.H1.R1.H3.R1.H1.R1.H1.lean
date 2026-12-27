import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178765) (lf 828743702276407316) (lf 90117)) (node (lf 6715398561535624495238) (lf 8855193839290336739344) (lf 107759119564868) (lf 6715398561535624495238)) (node (lf 5973352457) (lf 8265105228598277226574) (lf 5973352457) (lf 5973352457)) (node (lf 134155788124324) (lf 14966128728) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9887652997285959254020) (lf 3227973) (lf 828752498369429540) (lf 9887652997285959254020)) (node (lf 103915460059301) (lf 8264979100320919928860) (lf 1098999263142936668) (lf 103915460059301)) (node (lf 16174948497) (lf 12818677768) (lf 16174948497) (lf 16174948497)) (node (lf 7584194665) (lf 765703198936973320) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237139) (lf 3408241) (lf 990883184466690086) (lf 1237139)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 1099000915631702052) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 990902974870536200) (lf 16712130775) (lf 16712130775))) (node (node (lf 778263) (lf 11677319203) (lf 891813887195267128) (lf 778263)) (node (lf 68723570745373) (lf 16912449588) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 122608700686404) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245757) (lf 101162049536012) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335443) (lf 3359007) (lf 9002893894868871446548) (lf 1335443)) (node (lf 57727112224777) (lf 8264961079325340647440) (lf 936857581392625734) (lf 57727112224777)) (node (lf 14698504331) (lf 9150593983432754987092) (lf 14698504331) (lf 14698504331)) (node (lf 8121032805) (lf 134153237332072) (lf 8121032805) (lf 8121032805))) (node (node (lf 7600842263877932630150) (lf 3539279) (lf 9002893903664964468772) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 9150548916650155622428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211795902611) (lf 14966128652) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 93464394285064) (lf 16846332147) (lf 16846332147))) (node (node (lf 12349341844) (lf 3506553) (lf 936842188229836842) (lf 12349341844)) (node (lf 135802102669479) (lf 138550008840236) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 936842187357421610) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 7248478216) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8191210140627507527822) (lf 13087752250) (lf 1098979471933669432) (lf 8191210140627507527822)) (node (lf 1564855) (lf 138550679928886) (lf 1564855) (lf 1564855)) (node (lf 53332555800657) (lf 122608834904134) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007735) (lf 1098986069003108364) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 81370840498196) (lf 13221798021)) (node (lf 102816082665643) (lf 8265096187314162008080) (lf 111057923014730) (lf 102816082665643)) (node (lf 100949364644900102929432590) (lf 9298240000213807661152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 6979420168) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 3473755) (lf 90167201955876) (lf 3422724115)) (node (lf 63225878454323) (lf 8855211866882985787432) (lf 63225878454323) (lf 63225878454323)) (node (lf 51132995624981) (lf 945837291984273428) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867061) (lf 936849882931986440) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698373275) (lf 3539327) (lf 882803390479368242) (lf 14698373275)) (node (lf 16711622839) (lf 9298167914032467279916) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 105015306551346) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 1098959680723648524) (lf 8389615731) (lf 8389615731))) (node (node (lf 1368227) (lf 16644333688) (lf 8117504244514963456060) (lf 1368227)) (node (lf 1026937276495052932) (lf 117661569302606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942187) (lf 111057922941002) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 134148203937804) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740061023700435124228) (lf 3408183) (lf 6936741473815424745508) (lf 9740061023700435124228)) (node (lf 3020251149) (lf 8264898035527627112476) (lf 1098992666073202768) (lf 3020251149)) (node (lf 7583965263) (lf 108864469516296) (lf 7583965263) (lf 7583965263)) (node (lf 7449927727) (lf 81370839941128) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836931262867980292) (lf 3162467) (lf 846767996659007526) (lf 10182836931262867980292)) (node (lf 64325255864371) (lf 138549740404776) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206611) (lf 891817740586237988) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 1098981670956531720) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719730837) (lf 1008892084880695324) (lf 990889781536456754) (lf 121508719730837)) (node (lf 102816351084699) (lf 8265069182209072152622) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839366271999406669852) (lf 891820491177246788) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 846770192460890124) (lf 16846119099) (lf 16846119099))) (node (node (lf 1026913085091496068) (lf 1117012562409111587) (lf 891820484265033796) (lf 1026913085091496068)) (node (lf 5973270597) (lf 123159932829786) (lf 5973270597) (lf 5973270597)) (node (lf 8929278100447367282850) (lf 1099000918584492112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 747678907909849108) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 7453331363877431509012) (lf 155659)) (node (lf 8486322024707295297670) (lf 7895981161854204739600) (lf 990899677409542212) (lf 8486322024707295297670)) (node (lf 12101532535098593296392) (lf 9298140911126400680014) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7047274567) (lf 134153237332056) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301739535) (lf 3424585) (lf 7305757420083579682852) (lf 5301739535)) (node (lf 12617883818) (lf 119857237147676) (lf 12617883818) (lf 12617883818)) (node (lf 50033618231379) (lf 107764957872140) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541456) (lf 882796790993436680) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12282159251) (lf 3424627) (lf 828755796904312874) (lf 12282159251)) (node (lf 93091568025196665124454420) (lf 1008900880973856812) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 122606687289382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 114355115524104) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319055) (lf 1080959575597105187) (lf 7748569360841078079544) (lf 1319055)) (node (lf 103916399599773) (lf 1008923970718318644) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980353181) (lf 1098986074036666436) (lf 16980353181) (lf 16980353181)) (node (lf 141304224522429) (lf 891816085010481164) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 872488965) (lf 3195173) (lf 9002902902068126203924) (lf 872488965)) (node (lf 89464347826474012186542088) (lf 113259361976336) (lf 108858899628102) (lf 89464347826474012186542088)) (node (lf 14832771275) (lf 9150566962934502342742) (lf 14832771275) (lf 14832771275)) (node (lf 8121032745) (lf 134155384815724) (lf 8121032745) (lf 8121032745))) (node (node (lf 1140957193) (lf 3293523) (lf 891802893421166628) (lf 1140957193)) (node (lf 3154452497) (lf 9150566931048665137180) (lf 3154452497) (lf 3154452497)) (node (lf 8929206034056162730178) (lf 738671709124853780) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 882803388063301640) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959660571) (lf 3391869) (lf 990885383489945642) (lf 3959660571)) (node (lf 9076653869361651925158) (lf 8265096202707324796972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 990885382885965866) (lf 8120901717) (lf 8120901717)) (node (lf 113643491687329514818043960) (lf 1098999263142838280) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509830161) (lf 14228676692) (lf 8117450201319434911804) (lf 6509830161)) (node (lf 581699) (lf 117660227125306) (lf 581699) (lf 581699)) (node (lf 106390194929471084095471648) (lf 936859779543466058) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 111057654333452) (lf 974959) (lf 974959)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 9003001981259928535060) (lf 4764803079)) (node (lf 129205167038635) (lf 8855401004873196158992) (lf 8117513262709334491216) (lf 129205167038635)) (node (lf 114912858267791) (lf 14966128703) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792478765) (lf 747678904554258440) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10403094675) (lf 3244381) (lf 9003001990056021557284) (lf 10403094675)) (node (lf 92487031319406406267060242) (lf 11274715176) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133264076869) (lf 122605479329812) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329169461) (lf 101162049536008) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237020685) (lf 783705504496336912) (lf 891810589734125618) (lf 51129237020685)) (node (lf 33539064487979) (lf 11677368366) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 122607492726834) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 882795691481792524) (lf 8255332443) (lf 8255332443))) (node (node (lf 29140078370853) (lf 16912769148) (lf 945859282820808764) (lf 29140078370853)) (node (lf 5302181895) (lf 136353267253326) (lf 5302181895) (lf 5302181895)) (node (lf 1990885) (lf 945870277333106768) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 134148204068876) (lf 1958079) (lf 1958079)))) (node (node (node (lf 5033517067) (lf 3326265) (lf 765702102512386084) (lf 5033517067)) (node (lf 59927477723179) (lf 8043555121041219354652) (lf 990907373722501202) (lf 59927477723179)) (node (lf 62127843434513) (lf 122609103093768) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 765702099425329160) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312403) (lf 3342691) (lf 909818391173873702) (lf 10537312403)) (node (lf 29140480991253) (lf 8265096200508301541416) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319253) (lf 1004417077119418404) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980628) (lf 107758045659144) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 990895282853224602) (lf 11274838056) (lf 7231970454783723536440) (lf 990895282853224602)) (node (lf 9224227824150619963546) (lf 12214255668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 1004413780731969604) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084829) (lf 93465468026892) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 30239724199943) (lf 6715317483540607893520) (lf 9002902928456405270596) (lf 30239724199943)) (node (lf 7047094343) (lf 131956428636256) (lf 7047094343) (lf 7047094343)) (node (lf 7047258181) (lf 990907373118521426) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 765693307761541140) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 846758101054357524) (lf 1138821)) (node (lf 57727112241189) (lf 9297933711458680799248) (lf 1098986069003436100) (lf 57727112241189)) (node (lf 12175328519692063694914) (lf 9150666037728258162766) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911047) (lf 120953259155548) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3260747) (lf 8117414159328276348964) (lf 9731956871)) (node (lf 3154468903) (lf 138548935098396) (lf 3154468903) (lf 3154468903)) (node (lf 50033618214931) (lf 111057050353676) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541456) (lf 990883183660941320) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429905047) (lf 3309941) (lf 7305793452179133595690) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 102266124582956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 882810541734133802) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1098992666072973320) (lf 2039929) (lf 2039929))) (node (node (lf 1269903) (lf 548916) (lf 9002947957855609290808) (lf 1269903)) (node (lf 103916332482716) (lf 102266795671606) (lf 103916332482716) (lf 103916332482716)) (node (lf 778331) (lf 1004413780866187334) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 103361072824332) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 936830093333495828) (lf 1409392645)) (node (lf 101166412513444) (lf 123154966773776) (lf 1098987168515031110) (lf 101166412513444)) (node (lf 14765654218) (lf 9298167937122211463254) (lf 14765654218) (lf 14765654218)) (node (lf 8255283307) (lf 97859890413576) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907356971112272592904) (lf 3490133) (lf 936838888352776228) (lf 82209907356971112272592904)) (node (lf 7583670313) (lf 9298239962830412316700) (lf 7583670313) (lf 7583670313)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 97862440861704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537361555) (lf 3506557) (lf 7674674294856513683506) (lf 10537361555)) (node (lf 1515577) (lf 8265105209906579554348) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 105014769844266) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283577) (lf 738671705165299724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319057) (lf 14631329882) (lf 8117459208518689669180) (lf 1319057)) (node (lf 1630403) (lf 136351925076026) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 111063492919370) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105591) (lf 114356189265932) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 6936723459416915230756) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 8855446040869469945872) (lf 114356189331536) (lf 6862972516324592599178)) (node (lf 131405532684431) (lf 81370235961352) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144620) (lf 846758097832804360) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013756563) (lf 3318163) (lf 6936741474914936373286) (lf 12013756563)) (node (lf 133603213598867) (lf 8855274917277769089064) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972254741) (lf 81370840555540) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676543674628493180980) (lf 891816085010481160) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85837127663781805736280076) (lf 927831143100301328) (lf 7748569357542543196210) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 882808887433527356) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 90166933094412) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274414891845003001860) (lf 1080977171206242382) (lf 1098981670956761148) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 131955623329876) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 1004423677142073424) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 7305649324896429572116) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13624369291) (lf 3506491) (lf 7674647265562168016932) (lf 13624369291)) (node (lf 7315234853) (lf 8855220867485170778140) (lf 1098993765584830546) (lf 7315234853)) (node (lf 62128917192721) (lf 122609640030216) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 882795691481792520) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 3228009) (lf 8117504232420335550502) (lf 14295474325)) (node (lf 33538930286613) (lf 9150548923247225389096) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 122606553071652) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147495) (lf 1098986069003108360) (lf 8121147495) (lf 8121147495))) (node (node (lf 270359) (lf 11543085091) (lf 846777892263657528) (lf 270359)) (node (lf 33539064504349) (lf 1135009369000722484) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733455517) (lf 945863680263340100) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329235005) (lf 846774590507466764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88859811120685952352403462) (lf 8264843985735028801552) (lf 936856481612562500) (lf 88859811120685952352403462)) (node (lf 7047012361) (lf 138554572243056) (lf 7047012361) (lf 7047012361)) (node (lf 7315693605) (lf 115455969452114) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 801722103438393364) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 882786896731209748) (lf 1204359)) (node (lf 57727112241161) (lf 8855220860888101011472) (lf 9002920943954426413126) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 8265123246295321624660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 1099000919389798492) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3408207) (lf 7305793448880598712356) (lf 13892706443)) (node (lf 855780147877691534) (lf 8855364982673246896156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020455122562727954) (lf 14965997580) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 828755793682972680) (lf 7852679219) (lf 7852679219))) (node (node (lf 10738647188) (lf 3408249) (lf 891806191956049962) (lf 10738647188)) (node (lf 101717107957927) (lf 119858310889516) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1004411579963850794) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 115455969345544) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1564823) (lf 13087719478) (lf 1098979471933505592) (lf 1564823)) (node (lf 516155) (lf 119858981978166) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 122608834773062) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 945863679390810124) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 8117513229723985657876) (lf 4630683653)) (node (lf 32438747504683) (lf 8265069165716397735952) (lf 990902974870650954) (lf 32438747504683)) (node (lf 44535523139655) (lf 9298167939321234718810) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 108856348868616) (lf 7181262891) (lf 7181262891))) (node (node (lf 114359947894926) (lf 3490135) (lf 8117513238520078680100) (lf 114359947894926)) (node (lf 11216124825265393434640) (lf 7822194198753371848744) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327403610195) (lf 909808494965243924) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306159669) (lf 846777889042399240) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12550627475) (lf 3408255) (lf 846774592386596914) (lf 12550627475)) (node (lf 66524279119913) (lf 8855419034664868462636) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139091) (lf 882810542271004722) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905708437688) (lf 81369766199308) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 319523) (lf 15033983072) (lf 8117477222917199183932) (lf 319523)) (node (lf 6778691653) (lf 8265096210403906191418) (lf 6778691653) (lf 6778691653)) (node (lf 1153045214564843680) (lf 111063493050442) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056439) (lf 1098993765584617484) (lf 2056439) (lf 2056439)))) (node (node (node (lf 891803995751956615) (lf 3424565) (lf 8117315080136474017828) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 9298239956233342550032) (lf 990906274479308880) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 105014500835336) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 936830091722391560) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3473761) (lf 801732000116785190) (lf 1220629)) (node (lf 1089973376418857106) (lf 119858042454056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045589) (lf 1004396186398179364) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 103359999082504) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121508719730843) (lf 1080953530431176720) (lf 990889780731117618) (lf 121508719730843)) (node (lf 103916399648923) (lf 123156980039726) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 105015977639996) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315739) (lf 91265370996748) (lf 16846315739) (lf 16846315739))) (node (node (lf 125905424130181) (lf 1008923975214694486) (lf 1098981670956892220) (lf 125905424130181)) (node (lf 1035941177349128326) (lf 123159664394326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925315) (lf 114362027966544) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 8117306064141126238228) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 15944059559941) (lf 3350935) (lf 6936804524210208047140) (lf 15944059559941)) (node (lf 33538124849165) (lf 1008892084880834588) (lf 7248609368) (lf 33538124849165)) (node (lf 132506252353743) (lf 122610311200776) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 990882084149297160) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3260781) (lf 945847188192903206) (lf 1237015)) (node (lf 64325255864341) (lf 9298167911833444024360) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 90166933577764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 108858631045128) (lf 7986798647) (lf 7986798647))) (node (node (lf 221199) (lf 954857689941966892) (lf 882806689014251576) (lf 221199)) (node (lf 68723570860061) (lf 14630469684) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305045) (lf 990899676537126980) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672658288700) (lf 97863783038988) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100616656707719) (lf 6346436645261274316816) (lf 945863680867319876) (lf 100616656707719)) (node (lf 7047159877) (lf 8265096221399022469198) (lf 7047159877) (lf 7047159877)) (node (lf 107598678076773038304034852) (lf 120952655151192) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326211) (lf 7231952420594004721684) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 828743702544842772) (lf 286725)) (node (lf 8486322024707362447522) (lf 774698304234946576) (lf 107759388000324) (lf 8486322024707362447522)) (node (lf 7047094281) (lf 8855401038958056620110) (lf 7047094281) (lf 7047094281)) (node (lf 1892455) (lf 12818677848) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605188) (lf 3260741) (lf 828752498637864996) (lf 9887652997286160605188)) (node (lf 103365704237220) (lf 113260167282716) (lf 134148204101736) (lf 103365704237220)) (node (lf 132506252353681) (lf 14966161416) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194641) (lf 801731996492808200) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237127) (lf 3441009) (lf 91266713714726) (lf 1237127)) (node (lf 93091568025198314593337380) (lf 8264925065921484406828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 1004410480183771174) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 111057654333448) (lf 16712130743) (lf 16712130743))) (node (node (lf 86441664369572614215221262) (lf 11678277678) (lf 891813888269008952) (lf 86441664369572614215221262)) (node (lf 11658617006051033448476) (lf 981897974504865844) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16980353237) (lf 107764958199876) (lf 16980353237) (lf 16980353237)) (node (lf 139105067049149) (lf 101162317971468) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597587) (lf 3490079) (lf 7453376399873705295892) (lf 1597587)) (node (lf 3825541129) (lf 9297978747454954586128) (lf 9002947965552190685254) (lf 3825541129)) (node (lf 15772246155) (lf 9298167936022699835476) (lf 15772246155) (lf 15772246155)) (node (lf 8121098345) (lf 134148204068959) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187857) (lf 3162451) (lf 7674737337554715590692) (lf 1187857)) (node (lf 3154485289) (lf 9298122869240100470812) (lf 3154485289) (lf 3154485289)) (node (lf 133604958691475) (lf 12818677772) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 93465468026888) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 3187075) (lf 990885382684606506) (lf 1269787)) (node (lf 135801968418983) (lf 8265069181109560524844) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 1004417077522071594) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 134148203937800) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1318945) (lf 13826023502) (lf 7305793462074738245692) (lf 1318945)) (node (lf 1564847) (lf 8265069186607118663734) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095537232) (lf 108864469827654) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007727) (lf 108857557303308) (lf 1007727) (lf 1007727)))) (node (node (node (lf 107763146588293) (lf 3326251) (lf 81371108933652) (lf 107763146588293)) (node (lf 96218878664843) (lf 8855391997673941401616) (lf 1098989367538286666) (lf 96218878664843)) (node (lf 114912858300615) (lf 9298276029010826690656) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 7247855624) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570207763) (lf 3490139) (lf 1098968476817227812) (lf 5570207763)) (node (lf 32439284424723) (lf 9297933724652820332584) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 1004418175557320724) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306045013) (lf 945857082320945160) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8043618171440365453450) (lf 1597475) (lf 882803390747803698) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 9150666019036560490540) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 97862910935090) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 765702099425329164) (lf 8389615723) (lf 8389615723))) (node (node (lf 1400995) (lf 16643981379) (lf 936852083566051388) (lf 1400995)) (node (lf 1630279) (lf 119860592590926) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 122609103372362) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 120953259130892) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1138699) (lf 3424567) (lf 7231889378995314442276) (lf 1138699)) (node (lf 7315234859) (lf 9297915703657241051164) (lf 990907372917162066) (lf 7315234859)) (node (lf 5436465169) (lf 122608834625544) (lf 5436465169) (lf 5436465169)) (node (lf 7449731119) (lf 81371108376584) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981046450943836164) (lf 3228003) (lf 9002857875967457067046) (lf 10182981046450943836164)) (node (lf 33538661834789) (lf 8265069178910537269288) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785941) (lf 909817291058266148) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863588) (lf 891820483057057800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 846764701413228692) (lf 92369915904040) (lf 97863783481394) (lf 846764701413228692)) (node (lf 7010609527555859234970) (lf 9150512897748741242926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441811996) (lf 1004411581708681284) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9298289549712696230074) (lf 882798990016725004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1026915284114751620) (lf 1080987066810892384) (lf 8117459212916736180292) (lf 1026915284114751620)) (node (lf 7047012421) (lf 131956025983066) (lf 7047012421) (lf 7047012421)) (node (lf 1876069) (lf 115461539430482) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 747678908983590932) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 7674692292762348781588) (lf 286739)) (node (lf 1384489) (lf 8264916043329066860560) (lf 9003002007648207601732) (lf 1384489)) (node (lf 1663051) (lf 8855446074954330406990) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 134148203995224) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239499) (lf 3457353) (lf 7453331372673524531236) (lf 3154239499)) (node (lf 103365704237220) (lf 123155772080156) (lf 103365704237220) (lf 103365704237220)) (node (lf 63228026200147) (lf 107758515421196) (lf 63228026200147) (lf 63228026200147)) (node (lf 17181843694) (lf 909818389160312840) (lf 17181843694) (lf 17181843694))) (node (node (lf 14429642899) (lf 3195253) (lf 828755797172748330) (lf 14429642899)) (node (lf 93091568025198314593222676) (lf 1080958476085526572) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215052822) (lf 1004423674323501094) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 990906273405468680) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564833) (lf 1080959575597277230) (lf 936849883469054008) (lf 1564833)) (node (lf 139100906021037) (lf 1008926169741606964) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344028) (lf 1098986069003329604) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664395965) (lf 909830483788398604) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 909808495569223700) (lf 1409359877)) (node (lf 101716168335525) (lf 116557896908816) (lf 1098987168514900038) (lf 101716168335525)) (node (lf 14832722117) (lf 9298140915524447191126) (lf 14832722117) (lf 14832722117)) (node (lf 108807751488355205487820840) (lf 81365202731016) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44531361882121) (lf 3342675) (lf 9002902910864219226148) (lf 44531361882121)) (node (lf 7583686697) (lf 8855446047466539712540) (lf 7583686697) (lf 7583686697)) (node (lf 8043744303020015894674) (lf 1004392886789505044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 891810587452260360) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107144219) (lf 3416479) (lf 93465736970282) (lf 6107144219)) (node (lf 9076653869361651925142) (lf 8855392013067104190508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 1004423674591936554) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445145505848) (lf 7248609288) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319069) (lf 14362001443) (lf 882808888037507132) (lf 1319069)) (node (lf 614467) (lf 119859250413626) (lf 614467) (lf 614467)) (node (lf 106390194929471083827036192) (lf 1004417079669555274) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 909407) (lf 111057922768908) (lf 909407) (lf 909407)))) (node (node (node (lf 4764917767) (lf 3522863) (lf 81371109064724) (lf 4764917767)) (node (lf 102816082649227) (lf 8265123208911926280208) (lf 945870277937086544) (lf 102816082649227)) (node (lf 131405666967695) (lf 12817891336) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930661) (lf 765693303332175880) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013707411) (lf 3277149) (lf 90167202086948) (lf 12013707411)) (node (lf 102816619585683) (lf 1008898681950601256) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 990873288258060308) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187077582389332) (lf 101162317971464) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51131384569877) (lf 107212047810576) (lf 9002902918560800620594) (lf 51131384569877)) (node (lf 67623924949019) (lf 1135002771930906670) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555817045) (lf 122607895248952) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255332411) (lf 891802890870751244) (lf 8255332411) (lf 8255332411))) (node (node (lf 88253503491431971867082756) (lf 16912449603) (lf 990895278289256508) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 138552290541646) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876163) (lf 1004418179583852624) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 134148204101644) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11476787339) (lf 3359035) (lf 765702103586127908) (lf 11476787339)) (node (lf 59926403964941) (lf 8264916049926136627228) (lf 9003002015344788996178) (lf 59926403964941)) (node (lf 7584096337) (lf 114362027737096) (lf 7584096337) (lf 7584096337)) (node (lf 16175194287) (lf 801730896981164040) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 3424613) (lf 909818391442309158) (lf 14295408787)) (node (lf 64324987412517) (lf 9150539916047970631720) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 1004418176631062564) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982748884) (lf 990899676335603720) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 990895282651873428) (lf 1080956277062172707) (lf 7674692312553558081592) (lf 990895282651873428)) (node (lf 9224227823600260169882) (lf 1135007169977434164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 936856481008582724) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558109) (lf 93465736462348) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 56628540203047) (lf 85771570872336) (lf 909834883848290372) (lf 56628540203047)) (node (lf 5436399625) (lf 136354475212896) (lf 5436399625) (lf 5436399625)) (node (lf 7047258149) (lf 1004423677276291154) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 7231925398996240449556) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 9002857866071852417044) (lf 1204357)) (node (lf 3825541159) (lf 783705503489703952) (lf 909835982286176326) (lf 3825541159)) (node (lf 12175256455500754599946) (lf 8043744303011894837332) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911015) (lf 122610311299164) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 3293515) (lf 846766896878944292) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 7896134290838605381660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222141603906) (lf 114355585286156) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17181843664) (lf 91266444738568) (lf 17181843664) (lf 17181843664))) (node (node (lf 12416376981) (lf 3342709) (lf 882798992432857130) (lf 12416376981)) (node (lf 93696104730989123407855638) (lf 113261241024556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 882798991828877354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295513) (lf 115454627168264) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1564827) (lf 1597492) (lf 990893079266000952) (lf 1564827)) (node (lf 138551150198956) (lf 113261912113206) (lf 138551150198956) (lf 138551150198956)) (node (lf 778327) (lf 1004417079401119814) (lf 778327) (lf 778327)) (node (lf 1153060609606779068) (lf 103361341259788) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 936830093601931284) (lf 2483134469)) (node (lf 12349415590) (lf 131951059927056) (lf 936859779073704010) (lf 12349415590)) (node (lf 14765605060) (lf 9298276023513268551766) (lf 14765605060) (lf 14765605060)) (node (lf 7315742795) (lf 101158827950088) (lf 7315742795) (lf 7315742795))) (node (node (lf 10738606222) (lf 3359063) (lf 936838889426518052) (lf 10738606222)) (node (lf 7583670289) (lf 9298275991627431346204) (lf 7583670289) (lf 7583670289)) (node (lf 1744981) (lf 882786897200971796) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 97863514603528) (lf 2007157) (lf 2007157))) (node (node (lf 10537361547) (lf 3539325) (lf 828760195219259442) (lf 10537361547)) (node (lf 31339772813353) (lf 8855401020266358947884) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 122606955888682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754200477940) (lf 828743699054886924) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1843361) (lf 15033172003) (lf 891816087292264508) (lf 1843361)) (node (lf 1663171) (lf 138550948364346) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 111057050468426) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105583) (lf 114356457701388) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 7231871364596804927524) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 9150593946049359642640) (lf 114356457766992) (lf 8633913991695816810658)) (node (lf 8781650092566125297862) (lf 122605478772744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314407980) (lf 882786895388639240) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161240211) (lf 3375457) (lf 7674611237864660615206) (lf 14161240211)) (node (lf 837769598262853778) (lf 113260972589096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610133) (lf 122605479460884) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187076642734132) (lf 909830483788398600) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85837127663781805736230924) (lf 981891930814890000) (lf 936846584934170674) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 116559910174766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 909830485197799484) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 90167201529868) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 990895279094595644) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 136353669906516) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 114362027933776) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 7674584206371291693076) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13624500363) (lf 3522875) (lf 801730899531415588) (lf 13624500363)) (node (lf 4094009357) (lf 10469408796) (lf 120953259130968) (lf 4094009357)) (node (lf 15101206735) (lf 12818513928) (lf 15101206735) (lf 15101206735)) (node (lf 16040911023) (lf 891802890870751240) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 3178861) (lf 936839988938145830) (lf 14295408773)) (node (lf 64325524332597) (lf 8855419032465845207080) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653364932) (lf 990882084351082532) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 936857579513495560) (lf 8121147479) (lf 8121147479))) (node (node (lf 270351) (lf 11544059948) (lf 9002857885863061717048) (lf 270351)) (node (lf 68723570860085) (lf 13825065012) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 1004418178778546244) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 882803388063301644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 100617059377319) (lf 8855139796094808195088) (lf 936856481880997956) (lf 100617059377319)) (node (lf 5973352517) (lf 138555109113976) (lf 5973352517) (lf 5973352517)) (node (lf 7852564549) (lf 122609640243282) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 801722104512135188) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 8117450179329202356244) (lf 1335431)) (node (lf 3825541157) (lf 9297942718657935556624) (lf 936857580050448454) (lf 3825541157)) (node (lf 14698537163) (lf 8855419056655101018196) (lf 14698537163) (lf 14698537163)) (node (lf 1108016365720617126) (lf 12818677864) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11745222791) (lf 3440975) (lf 882795692824231972) (lf 11745222791)) (node (lf 1071961176664260774) (lf 8265096193911231774748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 120952655151116) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 882798990016725000) (lf 7718199347) (lf 7718199347))) (node (node (lf 101165808402580) (lf 3424633) (lf 909820590197129258) (lf 101165808402580)) (node (lf 101717107957911) (lf 123156845821996) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 909820589593149482) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077753) (lf 1098993765584617480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826967) (lf 12482723875) (lf 990893080339775544) (lf 1826967)) (node (lf 516151) (lf 123157516910646) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 990900776048754758) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 107758045659148) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 945837292856688660) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 8855364976076177129488) (lf 111057654448202) (lf 90067113590792198824411146)) (node (lf 61028197556295) (lf 9298239996915272777818) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 114354578096136) (lf 16040943819) (lf 16040943819))) (node (node (lf 114359947894926) (lf 3539287) (lf 9002956954059747770404) (lf 114359947894926)) (node (lf 1369155862324903952) (lf 7895981175048344272936) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 48933972369429) (lf 1004413777510744084) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329415221) (lf 882806686598234120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14698111123) (lf 3441023) (lf 8117414167024857743410) (lf 14698111123)) (node (lf 1405189058262892584) (lf 9298140892434703007788) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 121510733439131) (lf 1004410480989077554) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754200477880) (lf 990873288056143884) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 352291) (lf 16107462768) (lf 909830485801779260) (lf 352291)) (node (lf 11953940565910645915652) (lf 8855419042361449857082) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876645) (lf 111057654505546) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 120952453791756) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1140924423) (lf 3506485) (lf 747687705076613156) (lf 1140924423)) (node (lf 1417261) (lf 6346436651858344083484) (lf 9003002014245277368400) (lf 1417261)) (node (lf 8781650092016033906830) (lf 105015708942344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 945837291111350280) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004465171) (lf 3490145) (lf 7231970444888118886438) (lf 29139004465171)) (node (lf 8929061901273685835922) (lf 123156577386536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 882810541331480612) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 990895278289027080) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 103914654638229) (lf 1135014318145765392) (lf 97863514914866) (lf 103914654638229)) (node (lf 138001394393267) (lf 131953073193006) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 103360469073980) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 91266444738572) (lf 16846315707) (lf 16846315707))) (node (node (lf 774711505958748292) (lf 1008923977362178134) (lf 1098981670956924988) (lf 774711505958748292)) (node (lf 1035945575395639430) (lf 131955757547606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 114356457824336) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 738671709728833556) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 7231952429390097743908) (lf 24740957921293)) (node (lf 59927477723173) (lf 1134992876326256668) (lf 134148204068952) (lf 59927477723173)) (node (lf 123709085573265) (lf 12818645000) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 90166933094408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 3309933) (lf 990883183661350950) (lf 3691175955)) (node (lf 33538661720085) (lf 9150666016837537234984) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653250196) (lf 122606553202724) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 108858899480584) (lf 7986667575) (lf 7986667575))) (node (node (lf 516123) (lf 963864889196724268) (lf 882806689282687032) (lf 516123)) (node (lf 33538661785629) (lf 15033172020) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218709) (lf 1004423676336767044) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672121417788) (lf 882806686598234124) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 127005875314855) (lf 92368640737296) (lf 945863681135755332) (lf 127005875314855)) (node (lf 5973254153) (lf 8855392031758801862734) (lf 5973254153) (lf 5973254153)) (node (lf 16443547845) (lf 122610311200856) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 7453313349478921994260) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 9002839851673342902292) (lf 548869)) (node (lf 8486285992611741450374) (lf 94567664025616) (lf 1098986069003272260) (lf 8486285992611741450374)) (node (lf 7047159817) (lf 9298122896727891165262) (lf 7047159817) (lf 7047159817)) (node (lf 7449944167) (lf 7248535640) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3293509) (lf 9002839860469435924516) (lf 1171471)) (node (lf 103365704237220) (lf 116558702215196) (lf 103365704237220) (lf 103365704237220)) (node (lf 1080987069898670224) (lf 134155384815624) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584161873) (lf 828753594659684360) (lf 7584161873) (lf 7584161873))) (node (node (lf 1499287) (lf 3457393) (lf 1098969576328986662) (lf 1499287)) (node (lf 93091568025198314593337364) (lf 11543150636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 1004413778718703654) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 111057922768904) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319067) (lf 11677491246) (lf 9002902921859335503928) (lf 1319067)) (node (lf 11658900734477227884572) (lf 1008919572671742004) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 14832803997) (lf 107759388057668) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719069) (lf 1098979471933243404) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 891794095985967124) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 102264245534736) (lf 990900775847395398) (lf 7046897705)) (node (lf 8634058124478159274122) (lf 9150666041026793046100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642281) (lf 134155384815720) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973577) (lf 3227987) (lf 891802892078989348) (lf 1140973577)) (node (lf 3154485265) (lf 8265123215508996046876) (lf 3154485265) (lf 3154485265)) (node (lf 133605361377491) (lf 7248535564) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 93465736462344) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946378259) (lf 3219847) (lf 93465468403754) (lf 1946378259)) (node (lf 135801968418967) (lf 7896161321232462676012) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 105014769680426) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955258445950943288) (lf 120953259130888) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214830097) (lf 14227767331) (lf 7674728343549600366652) (lf 2214830097)) (node (lf 1597507) (lf 113262180548666) (lf 1597507) (lf 1597507)) (node (lf 106389051217826615441096736) (lf 122608834936902) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007711) (lf 108858631045132) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1098959680724205588) (lf 1105927)) (node (lf 129204361732267) (lf 9298113855443775946768) (lf 1098989367538319434) (lf 129204361732267)) (node (lf 131405666967755) (lf 9298276037806919712880) (lf 131405666967755) (lf 131405666967755)) (node (lf 1126030764498567338) (lf 134148203315208) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5570453523) (lf 3539291) (lf 990882084955062308) (lf 5570453523)) (node (lf 92487031301390908245950482) (lf 95668786282536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 105013293285396) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306044981) (lf 101160975794184) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1286173) (lf 878287698908119056) (lf 7674737345251296985138) (lf 1286173)) (node (lf 136351858475176) (lf 9298239971626505338924) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029609626) (lf 122607492595762) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 828752495148040204) (lf 8389615707) (lf 8389615707))) (node (node (lf 1466531) (lf 16644595832) (lf 936852083834486844) (lf 1466531)) (node (lf 5839118407) (lf 123159127523406) (lf 5839118407) (lf 5839118407)) (node (lf 1892581) (lf 1098989367538212938) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 120953527566348) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2885787659) (lf 3506487) (lf 7305676355290286866468) (lf 2885787659)) (node (lf 24741897609229) (lf 774704901304713244) (lf 115455969394770) (lf 24741897609229)) (node (lf 62128917192783) (lf 111063492804616) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 1098959680723648520) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981059645083369476) (lf 3260771) (lf 882796793409601574) (lf 10182981059645083369476)) (node (lf 33538661834773) (lf 8855364989270316662824) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470319301) (lf 1004413778584485924) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 936856480001851400) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 990879889489084564) (lf 11274616867) (lf 1098976173398753330) (lf 990879889489084564)) (node (lf 9224227824150620029098) (lf 8265096203806836424750) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890978005) (lf 909834889686761540) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 891806189405683724) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 1117024657037197347) (lf 891820485338775620) (lf 1368103)) (node (lf 4765294601) (lf 136354072559706) (lf 4765294601) (lf 4765294601)) (node (lf 7315726437) (lf 115455096979538) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 747678909252026388) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 846758099712180244) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 8855211853688846254096) (lf 107759388131396) (lf 2751782949)) (node (lf 58829979639883) (lf 9150593980134220103758) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 134155384815704) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 3162443) (lf 7674692301558441803812) (lf 5301985295)) (node (lf 12617883812) (lf 131951865233436) (lf 12617883812) (lf 12617883812)) (node (lf 50033483997203) (lf 108864469516300) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175186128) (lf 936839987327189000) (lf 16175186128) (lf 16175186128))) (node (node (lf 12282159239) (lf 3228021) (lf 846770195682263082) (lf 12282159239)) (node (lf 1499191) (lf 1135001672419278892) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 105014501376038) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 114356189265928) (lf 16577650871) (lf 16577650871))) (node (node (lf 1826977) (lf 426019) (lf 936849884542795832) (lf 1826977)) (node (lf 139100906021021) (lf 1135026961187029044) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 1099000917779185732) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 936852081955274764) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 9002920916466635718676) (lf 2483101701)) (node (lf 101166412513444) (lf 117657408552976) (lf 990900776652734534) (lf 101166412513444)) (node (lf 14832771269) (lf 8855446079352376918102) (lf 14832771269) (lf 14832771269)) (node (lf 1925227) (lf 90162369495048) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 3391829) (lf 909817291662245924) (lf 5435957261)) (node (lf 7583686673) (lf 9150593952646429409308) (lf 7583686673) (lf 7583686673)) (node (lf 8929188018558074372242) (lf 1004396185324437524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 936846584397053960) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959644179) (lf 3441021) (lf 1098971775352274986) (lf 3959644179)) (node (lf 9076653869361651826838) (lf 9150539918246993887276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 105014769811498) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 134148204068872) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805813393) (lf 14362001475) (lf 882808888305942588) (lf 10805813393)) (node (lf 680003) (lf 123157785346106) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 945866978798223434) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138689183988937637950) (lf 114355115524108) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 1098959680724336660) (lf 4765048839)) (node (lf 129205167055019) (lf 8855419019271705673744) (lf 9002956978249003581520) (lf 129205167055019)) (node (lf 131405532717255) (lf 6375440392) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930605) (lf 801722100888010760) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3293533) (lf 1098968476817358884) (lf 14161191059)) (node (lf 133603213631667) (lf 100066832859176) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 1004423673115541524) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187077582258228) (lf 1098979471933243400) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 51131384569869) (lf 10939924496) (lf 909824988243640370) (lf 51131384569869)) (node (lf 94902964506261946789871642) (lf 100067235512366) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057755) (lf 1099000916973879352) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255266875) (lf 936838887815544844) (lf 8255266875) (lf 8255266875))) (node (node (lf 88255274414894044227608610) (lf 16913031292) (lf 103361073053756) (lf 88255274414894044227608610)) (node (lf 47834057990151) (lf 117661971955796) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 114355585351760) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 6789140490831622602772) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13624270987) (lf 3391803) (lf 765702103854563364) (lf 13624270987)) (node (lf 4094009381) (lf 9297933718055750565916) (lf 115455969525842) (lf 4094009381)) (node (lf 6510223377) (lf 114355585286152) (lf 6510223377) (lf 6510223377)) (node (lf 16040943823) (lf 828752495148040200) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670547) (lf 3457383) (lf 7748569350945473429542) (lf 117108525670547)) (node (lf 64324987412501) (lf 9298113868637915480104) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 105014367027236) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 107759119400968) (lf 2023543) (lf 2023543))) (node (node (lf 990895282853224596) (lf 1080956277062393896) (lf 846777890921480248) (lf 990895282853224596)) (node (lf 1548349) (lf 12482723892) (lf 1548349) (lf 1548349)) (node (lf 14832853205) (lf 1004417079266902084) (lf 14832853205) (lf 14832853205)) (node (lf 68727329366109) (lf 1098971775351734284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88859811120685952419553314) (lf 7600761199080276983824) (lf 909834884116725828) (lf 88859811120685952419553314)) (node (lf 7047159879) (lf 138553498501216) (lf 7047159879) (lf 7047159879)) (node (lf 7852630117) (lf 115461539561554) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 7305712375291212873748) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 7305793440084505690132) (lf 1335429)) (node (lf 2751782921) (lf 95667175669776) (lf 8117477228414757322822) (lf 2751782921)) (node (lf 12175328513094792527882) (lf 8265105231896812109908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781959) (lf 120953527591004) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892722831) (lf 3342667) (lf 846766897147379748) (lf 13892722831)) (node (lf 96218744414351) (lf 8043708243428550230044) (lf 96218744414351) (lf 96218744414351)) (node (lf 102157552558725185994768402) (lf 12818513932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 91266713174024) (lf 1990771) (lf 1990771))) (node (node (lf 12416458901) (lf 3252619) (lf 882798992701292586) (lf 12416458901)) (node (lf 93696104730989123407757334) (lf 116559775957036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 1004410480452206634) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440295481) (lf 990907372917112840) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1826971) (lf 138546787147828) (lf 101162049798200) (lf 1826971)) (node (lf 138551150198940) (lf 116560447045686) (lf 138551150198940) (lf 138551150198940)) (node (lf 778319) (lf 108857557303359) (lf 778319) (lf 778319)) (node (lf 1139548161054572732) (lf 1098981670956531724) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 9002947938064399990804) (lf 4630618117)) (node (lf 12349415588) (lf 136349106503696) (lf 936859780147445834) (lf 12349415588)) (node (lf 14765654212) (lf 8855446081551400173658) (lf 14765654212) (lf 14765654212)) (node (lf 7315742763) (lf 103358119641096) (lf 7315742763) (lf 7315742763))) (node (node (lf 114359947894926) (lf 3424599) (lf 936838889694953508) (lf 114359947894926)) (node (lf 7583637521) (lf 94569274638376) (lf 7583637521) (lf 7583637521)) (node (lf 51133264076883) (lf 1004410478975811604) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867123) (lf 97863783038984) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12550643867) (lf 3359103) (lf 7231970451485188653106) (lf 12550643867)) (node (lf 66524279136309) (lf 9150548925446248644652) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 1099000916034355242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284664) (lf 846758097832804364) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15100813457) (lf 15033720928) (lf 891816087560699964) (lf 15100813457)) (node (lf 1728707) (lf 7896134307331279798330) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 122609103208522) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 1098992666072973324) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 7674593222366639472676) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 9298167898639304491024) (lf 1098992666073038928) (lf 8633859947400709554314)) (node (lf 8191291231262545068174) (lf 105014366601224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590572) (lf 891794094777597960) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161436819) (lf 3408225) (lf 765703203097755686) (lf 14161436819)) (node (lf 1089973376620322978) (lf 116559507521576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045637) (lf 81371108990996) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 936852081955274760) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914386186389) (lf 1008895936393117712) (lf 936846586007912498) (lf 103914386186389)) (node (lf 94905178124557991190806554) (lf 117659421818926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605853) (lf 1004413780195098684) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 846767993437601804) (lf 16980599003) (lf 16980599003))) (node (node (lf 95119098552453) (lf 1080980466318344227) (lf 990895279363031100) (lf 95119098552453)) (node (lf 1035945575865442498) (lf 138552693194836) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892515) (lf 114356189388880) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 7748371182666264117268) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 909820593553129611) (lf 3178813) (lf 801730900605157412) (lf 909820593553129611)) (node (lf 7315365933) (lf 954848888547082268) (lf 120953527566424) (lf 7315365933)) (node (lf 16174948559) (lf 6376062984) (lf 16174948559) (lf 16174948559)) (node (lf 16040714415) (lf 936838887815544840) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108525670533) (lf 3195245) (lf 936839989206581286) (lf 117108525670533)) (node (lf 31339638464533) (lf 8855446054063609479208) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 1004423674189283364) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147447) (lf 108857557303304) (lf 8121147447) (lf 8121147447))) (node (node (lf 778273) (lf 13087637548) (lf 7305793459875714990136) (lf 778273)) (node (lf 33539064438813) (lf 14227767348) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853149) (lf 107758515585092) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 97862440861708) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 96218610196615) (lf 9150287701274697891856) (lf 945863679793578052) (lf 96218610196615)) (node (lf 7047094341) (lf 7896161339924160348238) (lf 7047094341) (lf 7047094341)) (node (lf 7852564517) (lf 1099000918718709842) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 801722104780570644) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 882786897804951572) (lf 1597575)) (node (lf 2751766537) (lf 9664102416) (lf 8117504250012521594950) (lf 2751766537)) (node (lf 15772278987) (lf 9298140914424935563348) (lf 15772278987) (lf 15772278987)) (node (lf 7584161895) (lf 7248609375) (lf 7584161895) (lf 7584161895))) (node (node (lf 13892706439) (lf 3457359) (lf 882795693897973796) (lf 13892706439)) (node (lf 1071961176664260750) (lf 8043744272225569259548) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 12818645004) (lf 120410953392339) (lf 120410953392339)) (node (lf 111830139851395719213236274) (lf 891806189405683720) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12349259924) (lf 3449251) (lf 936842186887659562) (lf 12349259924)) (node (lf 135802102669491) (lf 131952938975276) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882133) (lf 1004413778987139114) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 120952453791752) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1564815) (lf 12483584058) (lf 101162318364728) (lf 1564815)) (node (lf 516143) (lf 131953610063926) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 1004423676470984774) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 107759119400972) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 9002956945263654748180) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 9150512881256066826256) (lf 1098989367538155594) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 5905678344) (lf 16040943787) (lf 16040943787))) (node (node (lf 13959954577) (lf 3359067) (lf 990882084149723172) (lf 13959954577)) (node (lf 1466419) (lf 8043555127638289121320) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 936830092729516052) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867109) (lf 891813885987192840) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550627467) (lf 3473791) (lf 846774593728774194) (lf 12550627467)) (node (lf 12416639145) (lf 8855446056262632734764) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 909824987639660594) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754200461496) (lf 81370839941132) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 417827) (lf 16107724912) (lf 7748569363040101335100) (lf 417827)) (node (lf 15369674949) (lf 9298167921729048674362) (lf 15369674949) (lf 15369674949)) (node (lf 942181) (lf 122609103339594) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 6980042764) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1140924421) (lf 3522869) (lf 747687705345048612) (lf 1140924421)) (node (lf 3020251173) (lf 92369446043676) (lf 114356457898064) (lf 3020251173)) (node (lf 1712209) (lf 107764957872136) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 81369766199304) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004465157) (lf 3514795) (lf 8117414160427787976742) (lf 29139004465157)) (node (lf 31339638579237) (lf 131952670539816) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 882795693293994020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028053) (lf 103361072824328) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506840682645) (lf 10940022812) (lf 97863783350322) (lf 121506840682645)) (node (lf 103916399583387) (lf 136351119769646) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 990895278490615868) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 91266713174028) (lf 16846250203) (lf 16846250203))) (node (node (lf 1026915284316102818) (lf 1080981565829988387) (lf 7674737355146901635140) (lf 1026915284316102818)) (node (lf 8486466157489704943750) (lf 136353804124246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 122609506025552) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 738671709997269012) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9887652990688889487364) (lf 3178821) (lf 7674674287159932289060) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 100066027552796) (lf 134148204101720) (lf 59926403915789)) (node (lf 16175079633) (lf 6980100104) (lf 16175079633) (lf 16175079633)) (node (lf 7584211053) (lf 90167201529864) (lf 7584211053) (lf 7584211053))) (node (node (lf 5838659603) (lf 3342701) (lf 91266445148198) (lf 5838659603)) (node (lf 64325524299813) (lf 9298239969427482083368) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 90167202013220) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 1098987168514752520) (lf 16712130803) (lf 16712130803))) (node (node (lf 778267) (lf 1008900885470511148) (lf 9002893914660080746552) (lf 778267)) (node (lf 68723570810925) (lf 16107044916) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980386013) (lf 107764958167108) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792886373586534460) (lf 936849882931986444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100617059360903) (lf 7600815242275805528080) (lf 9002956971651933814852) (lf 100617059360903)) (node (lf 7046995977) (lf 9298113889528636407886) (lf 7046995977) (lf 7046995977)) (node (lf 16443547813) (lf 12818645080) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 7674674278363839266836) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3260685) (lf 7231970434992514236436) (lf 90119)) (node (lf 8486322021408760414342) (lf 7600833256674315042832) (lf 990899677141106756) (lf 8486322021408760414342)) (node (lf 12101532535098593296452) (lf 8265123242996786741326) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7986815079) (lf 14966161496) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154255887) (lf 3342661) (lf 7231970443788607258660) (lf 3154255887)) (node (lf 11611226276) (lf 117658213859356) (lf 11611226276) (lf 11611226276)) (node (lf 1728595) (lf 105014769303564) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 846767993437601800) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1761431) (lf 3482023) (lf 828755795830571050) (lf 1761431)) (node (lf 93091568007182266614972436) (lf 954857684640104492) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65426781003799) (lf 105014501244966) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880247) (lf 1098989367538040840) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319063) (lf 13087653934) (lf 909828285704781880) (lf 1319063)) (node (lf 11658900734476825231388) (lf 1135023662652096564) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 139103053717661) (lf 122608700719172) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 882808885621522444) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3178789) (lf 891794097059708948) (lf 1089541)) (node (lf 7046766601) (lf 9150422809263519252496) (lf 108858631192646) (lf 7046766601)) (node (lf 14027415749) (lf 8265123247394833252438) (lf 14027415749) (lf 14027415749)) (node (lf 7584161833) (lf 134148204101727) (lf 7584161833) (lf 7584161833))) (node (node (lf 5435957263) (lf 3277139) (lf 891802893152731172) (lf 5435957263)) (node (lf 7583686701) (lf 8855419025868775440412) (lf 7583686701) (lf 7583686701)) (node (lf 133605361344659) (lf 134148203995148) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 828760191729549320) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946378251) (lf 3375485) (lf 93465736839210) (lf 1946378251)) (node (lf 7010591510958326464662) (lf 8043735273822407524396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 122606955724842) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950812216) (lf 120953527566344) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6509830173) (lf 14227767363) (lf 882808886963765308) (lf 6509830173)) (node (lf 565315) (lf 116560715481146) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537184) (lf 936859785985917002) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007679) (lf 108858899480588) (lf 1007679) (lf 1007679)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 990873289130475540) (lf 2617319431)) (node (lf 102815948431499) (lf 8265105194513416765456) (lf 945870276863344720) (lf 102815948431499)) (node (lf 131405666967751) (lf 14965997631) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930667) (lf 738671705165299720) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 3178845) (lf 990882085223497764) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 8855220874082240544808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 81370236518420) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 990893079265738760) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537050976269) (lf 774708755769425936) (lf 891810588660383794) (lf 33537050976269)) (node (lf 1531963) (lf 9298276000423524368428) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 105015306682418) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 846766893925957644) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 16912449571) (lf 9002947960054632546364) (lf 1351717)) (node (lf 6912860231) (lf 131955220676686) (lf 6912860231) (lf 6912860231)) (node (lf 1925349) (lf 1099000918181838922) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 7248609292) (lf 1958111) (lf 1958111)))) (node (node (node (lf 5033271307) (lf 3522871) (lf 7674611236765148987428) (lf 5033271307)) (node (lf 59926403964965) (lf 94568469331996) (lf 1098993765584666706) (lf 59926403964965)) (node (lf 53331750412305) (lf 111057050353672) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194343) (lf 747687700647411720) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840616371454885892) (lf 3309923) (lf 882796793678037030) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 7896161319033439420456) (lf 64325524299827) (lf 64325524299827)) (node (lf 117112149942421) (lf 936838888822538276) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117027414004498644) (lf 945863679390810120) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8117414157133615939732) (lf 11275624488) (lf 1098976173398786098) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 8265123225404600696878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 909834883244310596) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 93464394285068) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239724216359) (lf 6420169578360718196752) (lf 891820485607211076) (lf 30239724216359)) (node (lf 5973352519) (lf 138553095848026) (lf 5973352519) (lf 5973352519)) (node (lf 7852597349) (lf 122609640079442) (lf 7852597349) (lf 7852597349)) (node (lf 1157563659344281824) (lf 765693306419363860) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 846758100785922068) (lf 1106053)) (node (lf 22542605918217) (lf 9150359758868735950864) (lf 1098986069003403332) (lf 22542605918217)) (node (lf 50033081278475) (lf 9298167932724164952142) (lf 50033081278475) (lf 50033081278475)) (node (lf 108203214782563847118569510) (lf 120959097700444) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9731956875) (lf 3244363) (lf 846766895805202468) (lf 9731956875)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 111063492804620) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541456) (lf 91265370996744) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429642887) (lf 3277173) (lf 9002857878166480322602) (lf 14429642887)) (node (lf 31339772796951) (lf 100067101294636) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 1099000915765919782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 114356457701384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269911) (lf 1335348) (lf 936849884811231288) (lf 1269911)) (node (lf 139100905906333) (lf 1135030259721961524) (lf 139100905906333) (lf 139100905906333)) (node (lf 794719) (lf 909835989198389318) (lf 794719) (lf 794719)) (node (lf 1153060609606975676) (lf 103359999082508) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 8117504222524730900500) (lf 4630585349)) (node (lf 11342758052) (lf 119856431841296) (lf 108858899759174) (lf 11342758052)) (node (lf 13960298692) (lf 9150593984532266614870) (lf 13960298692) (lf 13960298692)) (node (lf 7449976939) (lf 91262015340552) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957257) (lf 3424597) (lf 909817291930681380) (lf 5435957257)) (node (lf 3020234769) (lf 9298167905236374257692) (lf 3020234769) (lf 3020234769)) (node (lf 8929206032956583854226) (lf 801722103908155412) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 945853783786012680) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107389979) (lf 3473789) (lf 7231952437086679138354) (lf 6107389979)) (node (lf 9076653868811560468630) (lf 9298113870836938735660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 122606955855914) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 134148204101640) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15100813469) (lf 14362894422) (lf 9002893916859104002108) (lf 15100813469)) (node (lf 1614019) (lf 131953878499386) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 1004418179181199434) (lf 141302345375905) (lf 141302345375905)) (node (lf 2105595) (lf 990906273405468684) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 1098959680724369428) (lf 11208351879)) (node (lf 129205167022219) (lf 9298140877041540218896) (lf 990906273405534288) (lf 129205167022219)) (node (lf 113813078204559) (lf 14965374984) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630630956) (lf 828743699054886920) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013723795) (lf 3342685) (lf 1098968476817391652) (lf 12013723795)) (node (lf 133602945163411) (lf 102265856147496) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610181) (lf 105013293416468) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434528969722038816768052) (lf 882808885621522440) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127663781805736280084) (lf 13087408144) (lf 909824988512075826) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 102266258800686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 882810542942093372) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 90165859352588) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274378863047984037892) (lf 1008919577168183374) (lf 103361341489212) (lf 88255274378863047984037892)) (node (lf 56630687883271) (lf 123159530176596) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925351) (lf 990906273606893648) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 6936714443421567451156) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11476885643) (lf 3440955) (lf 7305712384087305895972) (lf 11476885643)) (node (lf 3020201997) (lf 95667980976156) (lf 1098993765584797778) (lf 3020201997)) (node (lf 7583965201) (lf 122609505796104) (lf 7583965201) (lf 7583965201)) (node (lf 16040943791) (lf 846766893925957640) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312389) (lf 3211625) (lf 936839987864404006) (lf 10537312389)) (node (lf 33538930286629) (lf 8265105207707556298792) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206549) (lf 90166329540644) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147507) (lf 107759387836424) (lf 8121147507) (lf 8121147507))) (node (node (lf 270363) (lf 819749701120606252) (lf 846777891995222072) (lf 270363)) (node (lf 33539064504365) (lf 1008908577555300404) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766869) (lf 945863686705791044) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366077) (lf 828760191729549324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811084653856798556166) (lf 8043483056850111528976) (lf 936856480538820676) (lf 88859811084653856798556166)) (node (lf 5973270537) (lf 136355548954736) (lf 5973270537) (lf 5973270537)) (node (lf 7315693637) (lf 122609640210514) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 7674647256766074994708) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 7748515297854340235284) (lf 1138823)) (node (lf 7046766631) (lf 7895990169053459496976) (lf 909835983359918150) (lf 7046766631)) (node (lf 12175328519691862294538) (lf 8855401042256591503444) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781927) (lf 122610311331932) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3359055) (lf 9002857874867945439268) (lf 11745222795)) (node (lf 131403384971431) (lf 8265069172313467502620) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 6376062988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 1098969576328445960) (lf 7852679251) (lf 7852679251))) (node (node (lf 101165808402580) (lf 3375481) (lf 891806191687614506) (lf 101165808402580)) (node (lf 93696104730988573316399126) (lf 117659287601196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 891817740988891178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440164409) (lf 115455700910088) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1237135) (lf 12215148598) (lf 101162318233656) (lf 1237135)) (node (lf 138551150084252) (lf 117659958689846) (lf 138551150084252) (lf 138551150084252)) (node (lf 1843423) (lf 108858027212870) (lf 1843423) (lf 1843423)) (node (lf 1153060609204125884) (lf 891820483057057804) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 945837291514511380) (lf 2483200005)) (node (lf 1400875) (lf 138548129792016) (lf 9002947967751213940810) (lf 1400875)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 8255266891) (lf 107756703023112) (lf 8255266891) (lf 8255266891))) (node (node (lf 13959831694) (lf 3473751) (lf 9002947946860493013028) (lf 13959831694)) (node (lf 1369119578441187344) (lf 7600833269868454576168) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 48933972369477) (lf 891794096455729172) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 1098976173398310920) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14698127515) (lf 3383707) (lf 7674692309255023198258) (lf 14698127515)) (node (lf 66524279136297) (lf 8265123224305089069100) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825607806998102042) (lf 846774592856358962) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315284664) (lf 936830091722391564) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 303139) (lf 15033172035) (lf 909830484728037436) (lf 303139)) (node (lf 1613893) (lf 8265069188806141919290) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 990902975072010314) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105535) (lf 115455700910092) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 747687704002871332) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 9150666003643397701648) (lf 990906274210873424) (lf 8633913990596238000266)) (node (lf 8781650092566125297806) (lf 122606552645640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314358828) (lf 909808493555515400) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 765703203366191142) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 117659019165736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995510293) (lf 122605479493652) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 945859281344233480) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506572230805) (lf 1008913528579162128) (lf 9002947954557074407474) (lf 121506572230805)) (node (lf 103916399648939) (lf 119858445107246) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 936852082962071612) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 936839987327189004) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905692598437) (lf 1117009268907638868) (lf 103361341620284) (lf 125905692598437)) (node (lf 963883583311200390) (lf 119861129461846) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990891) (lf 122609505992784) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 738671708655091732) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 15944059559947) (lf 3326269) (lf 801730900873592868) (lf 15944059559947)) (node (lf 7315234829) (lf 981870486713958428) (lf 1098999263142838360) (lf 7315234829)) (node (lf 14027448465) (lf 120952655151112) (lf 14027448465) (lf 14027448465)) (node (lf 8855513644349823500462) (lf 90165859352584) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848892909928580) (lf 3244397) (lf 9002947947960004640806) (lf 954848892909928580)) (node (lf 64325255864357) (lf 9150593959243499175976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 105014367158308) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798679) (lf 990900775847247880) (lf 7986798679) (lf 7986798679))) (node (node (lf 221207) (lf 927836092177694764) (lf 882806687940509752) (lf 221207)) (node (lf 68723570860077) (lf 14362001460) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766813) (lf 122608700555332) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 97863514603532) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 127005338443943) (lf 9297861653864642740240) (lf 8117513256112264724548) (lf 127005338443943)) (node (lf 5436383241) (lf 8043735292514105196622) (lf 5436383241) (lf 5436383241)) (node (lf 6778560549) (lf 120959097602136) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 6936804515414115024916) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 882786898073387028) (lf 1204363)) (node (lf 7046766629) (lf 100065222246416) (lf 936857581124190278) (lf 7046766629)) (node (lf 15772377291) (lf 8855446078252865290324) (lf 15772377291) (lf 15772377291)) (node (lf 8121032807) (lf 14966161512) (lf 8121032807) (lf 8121032807))) (node (node (lf 13892968591) (lf 3490127) (lf 882795694166409252) (lf 13892968591)) (node (lf 1071961176664227982) (lf 8265105201110486532124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092925651) (lf 6980100108) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 936842186350477320) (lf 16577896691) (lf 16577896691))) (node (node (lf 12349341846) (lf 3473785) (lf 936842187961401386) (lf 12349341846)) (node (lf 101717107859607) (lf 136350985551916) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 936853737262678058) (lf 6510288983) (lf 6510288983)) (node (lf 70926621024345) (lf 6980042760) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1826959) (lf 12482797626) (lf 1098979471933636664) (lf 1826959)) (node (lf 1564859) (lf 136351656640566) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 108864469794886) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 107759387836428) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 990873288056700948) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 9298086833846011674640) (lf 990902975675990090) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 9150666047623862812768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 120952453169160) (lf 16846250187) (lf 16846250187))) (node (node (lf 1204243) (lf 3391835) (lf 90166933520420) (lf 1204243)) (node (lf 32439284441139) (lf 8264916056523206393896) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 1004417076045676564) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 909828284765110280) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111115) (lf 3506559) (lf 882803389405626418) (lf 14698111115)) (node (lf 136901614297257) (lf 9150593961442522431532) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 936846585403932722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 81371108376588) (lf 2056315) (lf 2056315))) (node (node (lf 1351843) (lf 16643981347) (lf 936852082492309564) (lf 1351843)) (node (lf 14295801989) (lf 116562057658446) (lf 14295801989) (lf 14295801989)) (node (lf 876647) (lf 111063493083210) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 7248478220) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2751602697) (lf 3359031) (lf 9002758795676143108132) (lf 2751602697)) (node (lf 4094009387) (lf 7822176177757792567324) (lf 1098992666073170000) (lf 4094009387)) (node (lf 6510223439) (lf 107758515421192) (lf 6510223439) (lf 6510223439)) (node (lf 7584210991) (lf 990873288056143880) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 3539297) (lf 846767996390572070) (lf 46732801187861)) (node (lf 31339638579221) (lf 136350717116456) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330785989) (lf 1004410480049553444) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205973) (lf 103361341259784) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121508719763613) (lf 13087506460) (lf 1098976173398622258) (lf 121508719763613)) (node (lf 138001394393259) (lf 138550143057966) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861204) (lf 103361341546556) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 828755793682972684) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412490009117514285188) (lf 1117010368419266646) (lf 7748524331441874059332) (lf 8412490009117514285188)) (node (lf 5436399685) (lf 138552827412566) (lf 5436399685) (lf 5436399685)) (node (lf 1990819) (lf 1098992666073096272) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 9002749779680795328532) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9887652997286160605194) (lf 3195205) (lf 828752497295687716) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 102265050841116) (lf 120953527664732) (lf 59927477723149)) (node (lf 15101206673) (lf 14966128648) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695761) (lf 1098968476816801800) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838921751) (lf 3285391) (lf 91266713583654) (lf 5838921751)) (node (lf 64325524299797) (lf 9298275998224501112872) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 122606553235492) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 111056580591624) (lf 16712130791) (lf 16712130791))) (node (node (lf 188431) (lf 1008913530458210348) (lf 7674737348549831868472) (lf 188431)) (node (lf 68723570810909) (lf 16643981364) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101304989) (lf 107759119622212) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245789) (lf 101160975794188) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 127005875364007) (lf 8264898028930557345808) (lf 990899676335767620) (lf 127005875364007)) (node (lf 7047159889) (lf 8043744299713359953998) (lf 7047159889) (lf 7047159889)) (node (lf 15369543845) (lf 6980100184) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 828743701202665492) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p35717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7410253b987421c0c082832aa52f04f494b53b7855e0ac451944ad876a12b29dac4c723ed4ece3eb85270ab24e8c9d8c1a711be053c40fc87b103d4ebe097874f091214ca9d6c75706c916ae2c785aa8a3b149c28e8aeea757199c33285e0a7530e840828326a74f1c8c9d2c8d71237247448d53a38b1e069c2ac85a6a7433b7472081471cc138ae9d093a30296053471553a39cbe051c71f53a19ca238d40a48eda83bf17fc0ef539fa092482c262926aa73b1ec43dc878c895b1abc256539b8fba1e3a256c0d509594b9e3ee92e7270e17829ccc3b30c8617821b3c39f06cd4e5e0c29395831e045a9c9c63500ca170c11e88e9108721e44215391831a066c08b538f819a12ba9c6ccf519d612d4678538b8f661e4a9c4c5990b3612a29c3c6170c261f2a9c2c24106c90b160de82c4a7070ab45ae5381876a0334256537f8eae0d9a973c7dd25cd4df61da84ac8fff23443ff537b8362047a9bcc10506590da61cf8368a6ef0e7c3ab8368a6eb04d40b453738c8601cc12b53718f9e1b043bc429f87460a7a0f1c1bf0bfa078a9b7d36326cd3d869b68f6104c63e4a9b6c27504be3daa954c273255108ee0dd806504754dae14d93698ce619bc2f053678376019411f51e1a6ce48041f891e0a69309ac9a4536787fa0f949135365884a111421a5363a59e20029b0c0ad015e38ca9afc7b90f5e1cea9aec227042a3d6a9adce95042e3caa9acc7d10ef14d5e0838512a6ab0e7c35086a506d54d4e01a934aa6a306140c78118a69f06ec034823ea69b1b9435184f4a69717bc1dd53498bde18d41d381bb00ca00d411f883b077522164688884a68f06140c7811ea68b17fc02081e0a68717f4371481591a2205240bc879102d077e02081de9e2b06bc3de87af08e615fc2db4eeb9e2a3ca42618eea8ec7173c2e88762a56b186495a534181be053a99fc5270b4d4cf62c787d908e216a2453c5ed114d4cee99187db0f954ce61d8859d0b360f7298cc1b52631214e034823c817b248c42940b7817a062405b5337837e00f40f0533585562852999c1b1012a02d2850c5f50be24842090d09f0bda428208ec11d030e0482998c0d509610c4e1cd8312a65f0ec4028809f07b90b3e0128109059e0caa422c93710894cb646a932b9256206a992c107023d4c8e3a987510bc14c6604980baa60718ec33b41df837e077a102c1c104094ad60e092b4a6031d542bb879288af167404f845691b7237446d52fb8e9e04bc1a8475f873e1d7c973c6650f95464e35780d505ad05b634f85e10dfe1b9a0b5c16b030a05b283fc5c32632195247bc5eb03a11ff641487f1924a1ff239ec66b0d1d02ae8ca8ec50e7a41fc110930325f6461c2f191970c6609c40e7882b0fe223dc05586810c9d02ae762873d20fe088498185e32646465c13881cf10561fc440292fb230e4c048cc8f7f0eda464c033807d01564b9a991d3250e7b3b142ff93228e731cf43d88738a60700bc016930322ed4ca63ee878ca5f73b1498091990bc64bec8bb85ff20fe465c110842b084e464c7bf918b0eda09f433f81cf0ca64c9e982882aa64b4c04300532387fa45da990c76d0ca94c7e01480ab00f94c763f888f70ca14c6e2e1931991e6248c47053178eda13643685315836e00cc13e81d2a62719fc988c6330ca14c3e31a826b0ca14c363b78652a61706ac08d530987c645da983c881260b245447b53038bfe41fa97bc76f0da120ee97b883aa60317ec97d9176a5ff087c0e752fda2ee465497dc3fd1d894be638681110655223644692f7924621f297ac6810ca14bce4468923104d4bc62f9803909b60eea977c4c70186039a976c5f50602074a975c70d0222144a974c1a70306169c410893711a5204e47f8812a5cf10b48c552e5911a248c40052e38292020a970c189030e0a7c3e0832ca5bf19ac14f52dd8eaa150a32bc65704e209bc72146579c5a09dc73e45b98b2e16e2329c6570b76194a96dc1150d27044c0d0468d8d1a1ecc34952d98c661952063c0c9018e068296bc1bf0456076a22bc67508ad0a761d1829c8f2f167433a845a8f2b1e543d78796a54b071495252d58b3a115a969c5fd241d224e449883aa5a3248c44652cf924620ea477c003000218d411e48a78ede1952434c10703411fee3fd88688fe71fcc45347ed8fda23ba966c5ff25814b2e447891511494b263fb8840a58f1954962c88d1127248c4794835924a20d214cc3a305311fde3fb8892a58720d4492883c9067248c41943c1875e0f0241fc915107d4b060df81e2a57f2364406c90710194af60d68164a577042c0878024821304340848024a573040c0808024a56f1d5409b8542a56b015c10352b390d624dc49352b181960b5a375c7b70f66090c14e46e58dd6172437252afa55e2e7c1998adea55f0cd419c8acca55b09c4137825d1ed54aae86082771e9d4aa613b826122194a9e342868323394a9606586a505ad4a8e0c3818f02d14a860d5929f820a047a94ec189032205a294dc3e307fa0fe477a41cf836e073a94cc1c10ba20b3410452978f6e1ebc1238368a52b26f44a79293855a261a948c0cb004a177416c528f8d061a148eb528d8f6e1ed4945c04f00a60682944c22b05194a1e19e810502394a1625b84c920713cc69429287005200b47985287a50a391c0198e2aa50b00ac01880371c59) (ReplayFast.packedGroup 6 0x50de07a8164a86b1f7c2be93eca8670a6414f866f04ad50c60d89421285f065c08b473d88fa1cf2a07c7dd281d50b6084832ca857023422054298ec2151aa13c125029d509624080b6a5c3147c37cc3c50cc31bec07f850a858b1d1c09483990ab61f4c0d3858f11a62354435932b12120d4c1a8814f02a21dec3bc92e100ca18d434c80c10ca223cc96780bd11c208f416286f90cc22392a11c093284306c4059541f820a0caaa0ec47d0d19506e3ad813905a20daa499c2410539207e40f8932a83304bc3a78352a82f3d9c13e91268a6b04bc29a541584b20a1aa09c1892823065c08c5385a70a16a2a07c47d0afa16c2a06c1af0b0216daa05c57d0b6d4db60d7936ca81304dc2a2540782561554a02c7450a69500e20d8544a80309f498a93ffa64e19529fec1ab01e205929fad3f5087d4fee20d93f982821d842a253f781260a729fac40b08654fce370878ca7e304740828344a7df19741e28440a7db06d423f85b6a7d706ac23f936ca7d304ac3a284890a654f9e335829ca7cb19d414e53e3836616d29f0c89708814f7e10b8e7aa7bb11fc2dc53c98fe6220a9dfc7450a654ebe48488eaa727065c08f53858ef64de648488d4a6db15fc2db536b910a208a9b2c84310494d2e47288d2a67f1fe446953358fea208a990c18311d14c5e335829aa5db21cc46f52e990d60d42973c0d50d5e0b62971c00f003203da970c7790bda1dea948c1c125cd25060dd9392927f0ecc9b242cf87420b3a49ec58f25d124ee1d0937892730e8c9b5493783824efa49ac27326d924ae3eb933e925300c497149258bda4c5a491c5ed264124760e29290922b0e7c9e4490f8b224eba483c3a3270923de15a933491bb0e9c9a548538c72214a468c18b25c1230e01b92ec90f706dc47b41cb836e072a11fc1bb047d08f60dd823c88330eac20c45a98b1e16a218ac39b062907b60dc81ec83df06e40f741f1837207c220ac3ab08290c5e1cd831686230e6c188434f87320d3a149c39d052507460db81d0839b06dc0e641d3836e074a164c1bd05910b1e0de82c687770e9c1dd4497875a125a249c3ad0925126e1d6849a892b0eb424a45358b2214d221fc595087d208643d882090e721ec439486790f6219a42ec87b10b9212e43d884a830723740c148b191ba22c240ec8dd1039227e46e889e90f32374461400d90f2003243bc87910ed214643c8850906321e4418480b90f2202a3fac8d10fe9233646888cc9013234440448a991a222a2307c9070c1d24164838904913b241c44e488b920e222a34ec91d0d3917e648e85f8915f24744574859923a216245ac91d1169222648e8888921324ac49448bf925622fa456c92b115921b6495886c90af24ac42b48e5926e23923fcc9370ff122f649b88bc916724dc4594897926e225a435c93710d5217e49b885e91ff23fc48748cb91fe232a464c9151191223e48a888e909f24544274805922a2012426c9251099238649188e08fd3248c3f448a39246228a3d6c93d0f5923b64a087ac91d724e43d648e9927e1eb2473c93b0f59239649a87ac8d3b242434e460f91da183a2fcc8eb0bf1170e47285c291c7238c2e148e191c2170a412c8e90b85208e47385c28307208c0c14821904a060a3fcc821030500363fc800c8feb1fd400647ef8fde00323f5c7eb00191fa63f4800c9037069c2c785a911aa24ac40d8129029e24a43a3877911a624dc43582ed06a14f6e21293d9888610d21aac39906a90d361cc834c86a30e641a8435387320d4a29bc5910a6d14ce2c885328a13164c284450b8b26142a220c5950881104e1d58412882f0eac20b44118756104224cc3ad0931169e2c785a68b47163c2d145a58b1e1692942c4d125094eb61cf93aca5bb166496e538b8f764e2a9abc59b26ad4e660e19398a6ff0e7c9bf538f876a4e3a99ec1a926794d3e31c934ea6631abc99852f1874e4bc298ac5f126294bee1cc92faa5bf0e8c96f52b78aee4ada969c5ff25a54b5e01e92d685370e8c14d42a187460a820f0c1bf03c1076e0df81da83bb06fc0ee445b8b3a116a128c1c304a109560e1825484a7070c129453f8b3214fa212c3b308494ac60e292b088ab167422a44538b3a114a22cc59d08b10ca61d08328865b0e84196432f87420cba254c3b509510dae1cf836a86cb0e7c1b24363873e0d8a103c1c1040d080e0e082028413070410442578386095a169c1c505a50b5e0e282d689630ed425844ab876a12aa100c1c104010f6e1d883da8a2f166c28b45158b361452289c59b0a250c9e1d0832686570e8419546eb812e1baa16dc1c505b50b560e282d485b3071416c4259838609621eec3b107b90f661d883d887ab0ec41ea43d787620f5a257c3b5095d143e2cd850e8a23166c28845b58b2e16d22a3c5990a8d150e2cc85428a8316642a045458b3215122d9c5970b6516c62cb85b08b6f165c2db53bd87624ef29dcc34127714e261da9388a6e7070c9b953d78bfa4cda9a2c1bf26894bae2cd92eaa32707148c952f987424be29eac92b12521de29e9c0cd01ed4f462e886e29073247441c53cf820e04629e6c8651173237445c4863923a218a9e5c66b0d154f261208362a78f04d40b153c58402080c00785c503c14f0e4428910a783205448853bf809e4eec10253bd80ae18641ee53bb8136025c012401d8ba6)) (q (ReplayFast.packedGroup 6 0x96c13182772b36321a47acc592afe23ec4048c8d11ea09dc62d8c592afe318468b80a92b1601f40338d8e98b70fc41f68c7291eb23d43f688fb10123164032826b00fa1794115820b07421a040548b9d2b1a316c315833516f95696ad288fa99ef51ac96c4c5599ee315462c4c8d98960fc464655a59012563a670cc592b4a33dc62ad57f19c20fc462a53c583824f126b0cc5d07e23582ad2cc5903820e8c1d093c4ab473164abf95a12b3a31eaad0cc592afe0ff41f28d9e9a63316412d959b04ba34c2acfc06500ce3444ac58d64a6cb18e49b2934eab3b0f8c1fe8c60ab370e7c1d083a32af7094cabd8250ab330ab45a955978bae1b8aacac0cd09d24df2ac0c39f07420e8c100820300325602ac9c2d505a61744ac8c0190411563e032807cab1b55fc3048c60ab170e7c1d195898c8601cc12c487b805a0bac43d55878c721052ac2c22b266d560e26f85b4ab03174416d556d8bce0bb434c956caaff0e841d1957d8c32015c104557b8b9e005c1045579904e20bc41592d110124c1420a807d08d21942abbc0672ad555d633f8650aae701a431c8416aae3019c040556f910a0eeaab6c71909a61b3aab5c82f10120202ab4c0d50d5e0b6aab3c0412acb17fc1e0556380820f02ab0c5e525e9557e35282d4aabb51ac040555b80ca0202aacc0a900f94d9e1a4863526cd555e402882aaa9700fcaa5555582c6051c5395553838e08baaa8c62316fd20a641487ed10564c142f582710d021944aa7c5bf0c55553629184978d36031424b554b8bf6521aaa4c1d30d9e551e47f882caa8b13c4aa1c03f0781550634c86ce9a1b1a8c9c74d078332062c08c4c599a0e31642028d0caa7f17f40f0552d88f254b2a9ec3990e8e2392a9dc1c303820a6aa9cc7e10d15518e3569462aa6f1bd415f833506211dee3a3877aa94300949dd94a0aa6b1b643709368aa670a7414f824503ee1782a98c1b3020e16d43d88514aa5f1bcc2918722890706d4241952d8fca16e2a32c08d28c954ae3d887c10d1554a62a687450fa6069ca29837f2985549e0d4808929ae16aa45bc1ad02d11e7604488b71166227446984410f3a5442a92c1410ec2150aa62c7d32989548e3f18736aa43023c0488024aa3f1f8ca8a540b83661f7ca05551d82521d1c1a8551b87164ddaa8cc70b065d545e3e9854d0b5154560d785b4aa271f8ca51528d8f664a3414f5511835211b42d5550f90c621baa86c86d11d52bb62ad8aecaa174de43be5509aa12089c10e9080aa133b2410f8e6caa0f235c46c891b120a1cac3d48686aa0b09dc1388f509e8b09dc1388f44aa07432c1378fc6aa0354048ce871d2505540638c8721234153fe13a826d21953ce60a5814d1e7153f637994f91242236c45c85ab02e21422534ca691676153c5364a698a9a156c5344aff8c462bfa619c52b0a3e30a42a68c32a5574aac138826f1f7d53ee0888516a70b1d149c254f98de61c9aa7bc13102c553d60b493750266095a5ddc7470e8a2eeaa79c39f026a0682608c13506d1295e078811894a71614a1b94d1004928f651e8c3f14ae119c6084a3d947a11c42348c0c947b294c2328a3ca9e319d404f8458a96703fca59546f871a51ba29ac74f0a6953be236845f147953b62c48792a9d704d49bf54e98d4a1b9aa73c581035e4dd2a72c12b0aa64d020c1c0ff0df6060c4328312a9c7026c0fe829ea9c303ac0798024a9bf127428954d9a9b204ec16954b78cea52daa6ec299032e0cbaa6cd19329b20b52a6dc74517c953663568542a9af10fca6ac89d11b1534e1c49374a9a304c40768164a99f0afc97d54cd90ba237aa60c0ff2981532e06582d2a993044428a54c7820e1452a62c5a729874de43bc54c18b260e6437d82bf062652fe43388ec96c702240438b62a70b1f4c9c254bda6f216a2a5dd3bb053d52e61da83b30a8152de04f829ea96b16140c793fca9671bec18954b1884204fc2a254af823e047407992b8a953106ca5454ad8d92037c824543fa87e226aa55c0ff0df64c82a54c7af0f6615140c892d4a7f715b49fd54a7903a21c2a52c5670b69528e2bc85b49037156c40d54a184860a72a4fc39910d61fe41a880f9057a0caaa4dc1f305360a643e0949aa8b3110421f860928b2105aa4ec4290a8d526e0cb832ca933127497554978c32015c1ed549584824f9604f93e4a927202c44354918fea2102a13c0db284d523e20b888f0fdd523622e868ca9174de42d3450190f204ac3a281830a0214caa44c1050235521e27883c0a90b04dc2b58168a907171c2eb86e6a90317f40ee547f83b60774008947d8b8e0952a3ac24728e951ee45f88d4a66b031499a540d8fbe5032a3cc7bb126551de46985aaa8eb0b2c012544b8252512aa39c13102660092a25c379289551c645f8898a8df04d49bb546d8f621ee43c9546b901623f2a34c7dd0d15519e38287caa8cb198c21f54638d521f2aa30c1ab26e9517e01e81e2a8bb00f4960545ba7b610caa2cc7f71045515e24e85430f72144aa2ac241126606449bb42c586f20b12a29c55b28a31f4c2d4544f84821ebc3d98369032224caa26c7bb06d1512e3a38352a89317ec1e048698b3621a29b6c7e526d9511e44588d8a88b03bc0748024a887227c474544191ce50fe45a850aa80704dca01543d81e24d449fe543b826e4ff2a1cc49d26ad) (q (ReplayFast.packedGroup 6 0x1ed42cb87c30b3238043998d2d09da384c3c6852f0eda30f42908c389a5b066c0c6811899a718cc29784109943066c0c6843d0231320600985c90781306e2fd819b031a551408c481388ca306a255c5d105ad10f627395b6879f010496040e5a72234bc21e8def01ca334cadb84e70966138c2748d811c2638942f98ca1006a0eec44093051c3e0b061358c8081cb387c6508031272234bc032859b0b320ecc21e8def26623524060826b0c6a03946c0842b1c26052404088071016204c47e80e3124612ccadc8e2481cb3284018859b0b320ecc21e8def26623524060859d074e0394212801f096212ac35184b31c4a4d4c1768d2d110d03962f783a7272234bc31a8ca1006201942cd8599076610f46f793311a9203040dd8a9d0b9e175c9c484b1096600649a99349267221f44438da10fd2205c1e780e505822382adec36b072954361a1873aa7830a24a2f53918b321674990c0730c861092646c78b0b15140e35282d8887b2a746468e0088771414281843d08764c8263fc3fb18fd323627f8da11893166c2cc859d07aa0f5c2e78017084930ae1ab8390980700ec6464aa381ca2a869e086d0953b2a84adf8d8119422a742598e1f2b9a10a46de95c5074e4d4c443880b006a2a8a599c2772b5d2a8e2cb859d2b7a30aa550ca9d16664e44709859b0b3203c4a868aa31806389436e8e011542153c2958c28954314ac5504c038f7a1ed4359878c954757242cd859915452a7659987c70f6a165c2cd85992b9631247098a9d184e4e44adb8def0a5e12f46de8d81084e300a54ec59b1c26152c2cc8559153a06340ca81652b6e03bc6f784bd097e3604a248e24989356fc6c095cb1892334cadb8def096e3802ae6c7c70f6a300aadfc7c70f6a10b4601cdd70d12300cadf55cb8b362f32615c27726692a8e615854f154557262cd85990a9a156c54e4b33ab8a2ccaae3c4810d2157163e387b50d15312626d84c51c4a56e46f74b338b362ccc6248bdaa97f0e3c3c94c498b363124a5f95c5033e06340598a2cab8b0ad456b54bfaa1a1f643e3819f0b3616342cc859d06860cf4a1095c5055a2d545e08bd717ba2ddc5cb829f1266197437a81e5297e2ea2ae2c59b145952fea9b874f297d54362cb859b17b133ee3a7950d299d2cce2cd8cfb1666328413b8e1e99f7571415882a70f8e067c2cd8ad716aa0a7c1158e1f04e233eaae2c59b2b82067ca108a08ab8705c42d555c185662c5aadfc5970b36167460084611859300e235859b0b3a117c60155bd81461212addc0cd096156de2cd85992b6d56e63519388ab6f033425555b5876a4cc2ad9c7d30ef956c63ef85812a2956be3198d618bde35829b6c47d26d956b60e081bf045924ae2c785570d7e24acad5d3a50e4d56a63f0873aab4f0cf419655a386324a6416b55a1868e095a461c27d118556764368350ab2b565417582ed1c8d565672683011cd556362e08498aaf3019c3199578ab170d5c18c82d2ab031f84399957f8f821a22abad31b2ae955be17e827903a5553e1ab8256a9f71d5429f54e7871e0a32327d54f0c9d4cd6033807c882b019c319841499c30bfc67081471222205497752f787e248a241ac319040d1fae41a87eaa5b30c6416b52c78e1a53ea710c0670c664b1c20a4e1b871a539a707c033005a38da6f6c247027a0d8a6e9c0c505c60b1c6e981d29bb307bc15c884f106d374e05e88269b7f344414888f48c5b031434d849883d323d40dc839f074607ac0f488250fd218b403182589b7318d432a4da791fe23e243ac2c7017a21d2696c81701c9327669688fb0ca9312e6448c4b07fa32726d1c83303dd367e31a86509b1f083447a4d618776351e98386509a63130c1dd4d2d910a4bc2646cc8d039d347e1cf83a12abd345e00f82d299c3131c34b92f6999f0e7c1d094ca991f13141dd4c8daade20ba643c27d039d320631a892298b7019c297841698b34c9c32848f5990e320447a8c5b0bd63164abf8c8f199e073c646882b260a563431a86331a2e562c6c74ccf98b6087c47a4c8d98b6323c6438c8111ea17ac0e7882b260a0fa4ac686350c660fb46468d1f2b16369a646cc8d084e36c2651c0810aaa4b62647cca318b255fc6d18c87191a320447a8c5b0bd61f240ce87b703161a2c10f81cf105e20241f48dd9084e10b422d8dbf00ce01f405185b50909323662d8c592afe3234ad08d60991b316c62c957f2b3a3172643c8f504e234c2640c8f5005a00cc6254c5b9c36327447a8c7b005a17c413e8c5b190236e40338c87104e20bc41592d110124c1420b8081263e19542aa8dd31c1e10b4ad08d7c990f316c47a827d0be23164abf8d9f009200b41d481b703320e843e283a3039e4c5410582032b0217443018d4705d60ba47108ccf0a2a56546f6869b2669320647a8c9d04fa17c463d802d2b1634b46308c6b843a073a630c065105e2024aac4c5b8c6a18cc696958b1b7123d647a8c5b193a00a463d4c5b91ea3164abf8c5b0052323262dcc592afe316c6304c6598ca00bc0148c8898cb317401a8c4a98ab0a945ad48f599c2568c62c957f18aa23d46cf8c7b07de37f247ac7c90f6e1a2c0ce818b0166320447a86350c6631ac3408c6498d7321cac58c8e98cb28cc05480ad18ba31ac2138c6499033164abf8da307e2320247ac8f52b1b179462c86810ca2) (ReplayFast.packedGroup 6 0x153c6204005816a009c415930504de17ac0019391000a32b40058cd6800b4e440e382870f8e1ed434580b5004e20ac982882f110a202413780330bd600142448e171a66563c0568ddd084e03f470384c9077512262cb85990d024bd43298b3d167218d42a68d2a81fb361c68a800b8c6a4bd2002c7c70f6a1a2c05a8027105e221410f80330bd61dac00284b309da13bc1dd8d8d1b0e35dc38c8828800b10ac21489e1000a35ca001c0b5001603f4001803304de009c41788090916370c033807d015a1222245c0b5036e17ac019826f004e293431980670ed631bc25984ed09de311a022c831004f00cc2f5826f25fd000e00580fd00060112002c19f031a35b405c86850b19000e05a87c70f6a1a2c0148035004e1dac2488c710c0e179401a80050002000c2cd8d690c0a18cc340827725ea23cc96888e1082e1a5c247848b1b1a13bc60b4607805213b462b80272ac91636056859b0b32290a248ccff1b0e028e2769564808b002c07e876b016a1f1c3da87c3008a028c359868b1be6381c399871909720fe46c384ed085a30943428ddc891b2ebc1568b4e81471f1c3da868b001603f4022876b016a37cc71484ef01461a14244cddd085a361c1fe8c828147067c2cd818d0b32320c0598768808b03f400580b50f8e1ed4345858d008a12cc27684ef1b8e36343408b32808b1dac4f280a30d020112051c6330bca165c2ce827725ea23ec4049335014602b42428dca808b18cc03383ab0bca165c2cd859904ee4bd462988f311f64c149688809082a105c99a8081015a02a40a2858b0eca12241dd89d5182e123c248860720fe1fbc3018605008a4ce42168d92891317942cd8489091a122c4ee87ef20fe011430186092672318a4f2c76b033e166c0c685991b5e1a040598c690ed302a4521458d8f8e1ed434580b50bca002c07e876b13ca09dc2c68daf0ed233941d686970d0230b42168d6909862cac1dd89d510fa220447093050c6a194c68e876f05023552616c19f0b3606342cc8dab017202b4521458d816a17943b58c530b1a00fc3b5842d2aca30b22c6c63300ce0eac35987c70f6a1a2c05a85e50b3616346b986050d2e1a0497a88f325a2238420b89d509122772629c63300ce165c2cc88871102202c62949e5816a002c07e84ed18f209dc4f24c798c6635a41fc8db493cb002c07e84ed096602d42f2876b13ca36bc6b483ad0d02351c9a949e58f861acc3da800b01fa1ccc27684b30f8e1a2c05a876b075631e42f28d730c0a35dc34b871925ea1a0447989e511c131e634095ae988f0eac413882f110a0eec6b98d8d0c0a1a5c4704c2d816a1f1c3da8ce90d12311c6164c6f8b2e1664417882b1012314e98280810caa05143b2858a949b02d463484031b5610b41fe8d689493182c023821903dd290e5218a4d09122922623c0670bca4c4ca35931e985b17942cb859b18d231c463780670c6619fc98988f311f64b444048415082e4cd42338c1f091230b2614c5eb039d304e0b085970b3213bc64649e187fa0fd4637476b89c656da2c6c0b507f235dc7068d311bcd03f600580b518a603f41fe8cb481fb10b407e400b801602d466483cf880a314a07eccbf0806314a005c3cf18f210cc3b5800b087a02d43da87c30e6603f421e858d0a5e1014638458d8b2e166c2cc8c370a3e30a207ec58d0b32311c7068de70a5e278468180fc801731e41e784330ed610f405a8c13199a179c38c8de70d2e12cc05a8d051986182c0054d058c12002e0058d038c66381a666c5970b3616647068df50a5e14ac2918c269827165c2cd8599199a38346fa84b51825333605a87bd0f6a166438c8de7097e14bc3c68d2f1c0d1fde3fb871b0e32352a3fbce0d0e4235323b5c0b51b6a101463447698b36167430586091a0a4ef46c8460789220f343f4400b8a5e0eac62d88910fee1fcc411800b093118162cd859d0c16182468193bd1ac503f625f852f0d2e179c1d58c5b11221fdc47f87f310461b2c24984990c0a181c30487690ed603f4a204cc38b36167468493bd1b31304e2978c190a42304a65dc59b0b3256ea655c3f91bf531e605a8dfb080a31e2316c59b0b3a182c3048d0b277a36721e7c0b5079e18b42198ca18bf6550a316d5b9199a32ec661862d19ae10cc13e85fb2ac632aa316ccd70bca18cc62d92d111e64bd21e7cd49199a32ec1e78cd6896314bc31643cf80ce12cc05a859b0b32179431983cf198613943518cb5096200d41dd801310fa221c44092d110164c1420b8ca104b609f40f18caa879f18cc1d584b3016a316c968887d11e64d4c65a85fb1b02096c13e83cf1955360631995609a9313c42194d2d8d4a328e06582d89943019c6514c7f84d6556ca4988dc9837246c4734bfb8d2e2a849774a9da74a1caa409c26b2ab5039644688dc816b02d46c08c7f1c0102d6072842d0f8e1ed43448dd7194237bc54e8813091234b40cf8597031a16745fd8bf9183e11a405a8a4097f71f1c3da86891bae32846f78a9d10261224696819f031a2fec2328467016a290a5fdc59d08d62fea409c0e51a5a32846f78c1b1c4a204c25c8e00902710b42ce859917ee165c60c87c70f6a375c344881281cb34b46508def1836389470f80e51b7a1ef43da85991c261e3425f852f1a5f1db460e4d2d994237bc60d8e251c3e03946de8a9d0f7a)))) (q (q (ReplayFast.packedGroup 6 0x2ca52dc7bb0f662ae42fe878f14b52ae684a86811582089c7374a5b8bfe17f496b8a5b0d022b045a282271dc23b3c71a8d4b1ca200d421484db2b5e3b4a52dd2d7235a476c80884db14b6089c76f4a5b95862ae46b685790b0a15b455f8a5b157a069c6914d6da0223e4c0b591d50292296a6b4d09520a21a0410b8ac09ac743743b690e29aab0c642c688349a973b843b68eda9a9335246aa82751a9535566a58d4d8d022c726a5d0b50bfe47cc1fe8f0e9a9342342ff91a507fa3b526a3c297040a005c12a4d458f760d941b382971a7701bc12a4d35852e094a16dc5c90b8a0c6441a801905b534ce34d8dd29a630eac9b24d2faa765282695d3692a65060e2c981829a4f1484a7e494184d6250249fc63b127d0b3e2ee82ce887b130421e47698bda1da2647c039191d24ae3e7892a99c317b46704829843e20a2691c54d27091e76231879c9a3b119ca934d19aa0a540a68ac55d2959206e1b9881a9667069c59949dd8a9e2772643c033190d230e0db88c29a1f00d41dd4d0d8bca4c4a685c26926cd342604d928c9a0b1614a1b4d038b064fca680c46127dd154e2a993e8997f09ac65f4c4f821a313a67fc1052b4d33d601d8e0e99e30de4a8e4ceb835e5212674c1a728a533960d9932499bf15d4a014cd9874e4d4a429c1bb10a516de23985b699af13a468645998b324ada666c1c5038633261c98cc3872e04d41b5421baa12086c1128e7a997f019431a823c997700f40b080f6996b031c07b4cad8e1a5322495c527125532162b88c8486271bd41894cab8b523266a6a8440990b127463c4c838fb61cea63cc1370a85295e0d58a5698e301541eb4c0b831e061c0b24a3b947631c4231846f181531c651d8a3908c22942637c63b084928ee236846b08be28ea634c5850aea12ba631c61107b1315e3e487c10b36043c28a8c5380a20682627c1f9065931261119508988f118c5e24c3f987e02bc0568e3c987f3c240548fac9827304c7f882e31fad304e17d82e520e52fee0d6809103410f7e61f83df18260fc45fd43df987e0f7c77283e91dd930fe6238c13187e2fea623c3df1dc530fe609840323b92fee5fd91f098270fdc6094c3b8c1607ba616cc2d05d20c048ab4c2da06a0bac7f74c25984a0bac1749028984b3fb4180914a982f305c8b283011fe5305e17582e92099304e1fe83e5243d2fee20183eb23c90f7e1ef8f0d07c63bca1efc3f507be3be259cd3872516081a2cec59d012a0682599c54f0b4d20162908804965723244524ab18b1e164c6174a9f9cee3ac41718ed8949b0afc182466d8cda17822dbc567083652a42db8185031215143dd92d494870224234865d08811ff6019821d0152321c3fe8060947b1ecc3dd878c93cb1f6c39949e182520dc43eb81a70a9e169c46b88d311aa246c435932b0e5a4bec176814e93bb04ac43d49d5834e053a442c1a908ce545a43dc1a702a120163eb94f88fef2b9c2908ae88fdf246c39347bd86da058a3dac6a525b11dae35286e28d1314bcac68c5a8c5b155454f46058482546a2d0c5c903c110f617f843c89130d0c9a241d3871a1e420c6c0cb01ed03860e9882f102a0382001c18d0912000a2c6c01905ad122606c8118887b052c3b88bfa879f08ac9a241d1aa8e07420cfc22110f5065614781ec816b0c6416a4003800602d462784051931002e16b836a800b002c55840038006332400183cf0169000e244800500064e4405a87c70f6a165c0ca8cd90b1a33d40cf8cdf087a33ac678938d0c0a340427884270d1233a433f85a1183d18162f287190d2e0b046d387688b1b10ac66f819f87f233c20cac0b5091217940019391033e18b43b581950c0a02d42448003033e18b41fc858c832b16349c883f9032916363b587ef1bce4e4434b858d1c1906563b587bd032a35cc34b869b1b1a34ec60983691a591fbe3b585e527221fbc302cd150c0a35cc0dd826b0c6a0eb4aba84291ad91fbe9c88d27074e1dac2f29391037618d46f3858d1c1a130c9a9887d11c2182c3048cc28c5b067c9c8862d1a2a4e4405a83e3189234623b4c76d0d9518b60cf80b50fde1a5465d862d0ed21fdc34a8cbb07f2379c34d8d451a5a37ec25e834726911da63b48e0c8fdf067c05a87ef0fef31243fb47ef8fde182c30483f919851fbe2f287ef19551fde6bb83ed1ac51fbe01a83a70c6a09ac0dd88e311c241fc402887d2ab615749a9462d8c6a06ec2f287ef074e1f0c3168deb09861a5c9b593528fdf18d413581bb0bca35cc3028d7b075a1db434b907e8f870e9c26a82c1260e4d4a3b4c3f91b19067e9c880b50f8e067c3da818d0f8617fc303876909da1ccc3f78d351c1a22143fb9585053a1a2c68786810522321405980a91431221670c8427016a1f1c3da85970d12378433f85a1187d1fbe3e186070f6a1da439987bd09da1e349c880b50b2e1fbc6958d270eda1c6462184270b42348a3f7c6070ed213b42ff843d016a221438c87ef1bcd22163e186070f6a1ccc3de84ed0f1a02d43e3868b084e067c2cb818d0b3a02e451e8dd10eda1a0462247ef8d2e0eb431a826b0376179438c87f71bf656143b68d090c1641fa3b4c5ff007a0f02303c5ff007a521a2c6cc13278112461488dd8891302d42448002891f082c9a2448b803e03da244cc491b4a0fb470340fd910e202cac7400b9876) (ReplayFast.packedGroup 6 0x4d8c685402f810600bc2fe909304ea2c8436d8b0b068a04140d881eb8b8e17143e48d47016616740498676805f07ac2fe90930ee6431434190b304ea17ec84e85c70b8a39ec117802f08523d4485680a9266a20049688415086e0f9433b90a703ea0f620f5c5fd21261dcc86286470eca09d42fe8683216617ec84e85c70b8a1aec585847f085211dc856867701263d440338e7b005e4cd4400880b01664b4444381ad082e336429684b30b15020e3dd87b30f1e07ac6c98d6c80ff1bd439540018106000403f4d9384ea2c843b790cc9adb07ac8494b458282151a5a1c2af15b92c2e50286bb856a2ad20f5cc8f0f761ecc3c781eb163a1aec3b78b208d771aec5904851a74a16aa35dd2d31ada3cb4017868324be07ac15bc20b1e5a171c2e28b0506fe3f240548083140a200c23b884d0cee0a3c15b41eba3b235b40f58b4516161b041a18b4283d717fc8d58d6d1dba08ac86f91d90bc600bc0dc83a704162c8458286470d761b2436088dd163e21f4443833f11c221447c88b0f03d602a415b4d6d8072323e13b82751f2100e66c680389423441410a8f2c807317fc2e485e3163a2c8455a8683056a281450887730ede4a0492f92d3209a10a401c8fc924864cd40a3880b14ce221c0d685850aea53dc64784af24dd28468ec91ab201e470c3b6803925e2474c443842910163e4499a91ba85b707b48eb8d6d05b628446c8c7c10f661cd458f950124f135b62fe90ca85b707b48eb8d6d05b5240e37a86870e56246c4814d8781260a626bdcb1f0d822c126b6c7bb0f661e3c9418a110b922c8458282ff05ce1b048259163163e0cfc95842db83da475c16d8a1184e63f1a16dc1ed05b6475a43fc8d9120a1a1a16dcab505b60d2688182151e550b6e5618a1122560b6c588834922c507b643f8d4d1ada21fc0f68d4d0f761ecc3c787c10f661cd413a82770d023e546a5cbf117de1b045be487f9a9621fc6b6c5fd0d6921fe6a587b303da1f0439a887f212a420c867825f044a1c6c8368adf17de08b414b8d6890ff1f043d987350f761e3c6b6887f2aa20df43118bf29ae72d241be8b5e9adb1f043d987350b9617243dd91db22e21c6c1128adf03b22dfc17082f9227a40440658ca305ae313c012813d06d2092c5f78d69854e2d726a5c1ed1a96420c1128d63846a2ad26a5c7c10f6617f439a8b1d0c462c7a6a4cb1106e62c826a2c5c90b8e17143dd8d4506320b5c00c813904120a5c1b44b478d921b1c5a34d47830a06440594d23819e0b5a0f6c1ed1a4635242ff8d4704ea0fd42018ece9a471a146918d498d6a351e3428b1c9a471eec3d985ff0bfa1e3c6b6887f16390b1e34c80c1058d28462e485c70f762b0c6a283690632034416b41ed9a9207b4508827704ea1ad42ff8a6d9f0e0ff471a4a119a9207b435a85ff1ada09cc7cf896d87fa390a43fcbf106fa2df2324c67518c507b63248d4d10fe07b44b6842d1ae525b643f81ed1ea61eec3d98793218e08bc0a685c70b8a39f405480290106200496783fd213e17ec21390cf215e1dc44b68a1112d711dc33b41ed8b8e17143dd87b30bfe17f4115878f03da10a44b590e71f3e3bbc8f680a90052019c03e88011066292414783f10cee111c8f3496b87fa0fe47904445888e318a0f6c20b0b8e171421984450cee0a3c4b581ed1f3e3bbc9049211015205343b88a11157a29b20f6c60b07fa17242f18d231c86361c7978f27161a13541738d0f1d6a21f49588833061a07b252dc3f1215125b6147829710a641b24b5d0e707fa3a5243fc87f0d0225ac7a3822f0b8e171473780a9141a11dc33b81f507e20f64844496b8d02082c3dd87b30bfe17f4115878f16162d144b5842912da182c52d8e351dc23b3c76986c9006a56ba52dc5c70b8a011c52d80a9141a376423b828f0ced296e7c38f951f1600bc36495ae92db436c1fe8e8692d71a042e385c50866358c6a584450c16011c33b828f1bb202a449ac3fd1f0d21fe84a85ff1ad9192652d86490d6b1ad413a82731ea51ad67a38277212919262ff85fd1b1a192413a8273126a3e7c7e58f3f15864bc47ae887d042e20cc6b48a491c8519266c685fd0bfe192410b82271dbe09dc7b08ac31ea919263dd87b30f1e178c6b48d470d0209dc4b68afd12d62b1c7b08f951f0e3cd4324829725e23d5443e887f0c161fb431586b511c1351e7c991ad23b6404495492f1158621f487088331a8d35a62e385c5051e0a94153867708ee28026a3ca491dbd2b0e2e385c51a8d296e3dd87b314b635a46bd8ac3042e41743408d910f1e1b6c3148b429b231a045a2876f20be17ec82983f920ad2b0e56086811ae61eec3d985fb085a1e3c86790c70ee22b0a6bdc7bb0f6617f43c78d7b042e089c74a8681168a1dbc74b4d7b9b1a1eec3d985fd0f1e17fc5608ac30d0235ec6914d8d807a076a6c3cf2f0ee23c9a6bdcac10d0217f42ff85c70b8a35ec2148d87015200a41fe89f921ce47b423b860b008e019c33b807d051e368c4004d8787fa3e7a6bdc3fd24221dc49044d6994b635a42ff8d7b1b03085c1138e869af72b046bbc6811adb46b41fe8ede94b735b452d4d73a13e0ff473e4d6d9ada2ad41138d4d1cf935b62ff85fd25ae2ad41138d4d1a47390c7978eef1cc600d426d92f1028e0bfc44388171016039c55fc00901012af60498ab9835a)) (q (ReplayFast.packedGroup 6 0x3bec1f08eeea10342048f383ef240542061f283fb245141be88c83f1225541b60e395951cca0ba475b505fa0be3982835d2f3082d2b0e13892ad04de2b0c7ae50698dea2a72833c3c30a29417e1748eb2a0bb04a482bc0df27653de61758f7884db09b4138826f1f25054e2ad8ce9265a054a829c6810e492c2e5a18b0b16393e0e3e9881a9ebf0f6404d82988c93399c02b86489beb287c19a8a1c94030acc5154039856628d2017c02f00723d7c11987b30f8208d42fe87351b4231540f982971bea2df45008bef066a2e72500ca011f0609848854df58f761ecc1598a1f143a28d419a90290d821b1c6fa8a36a0533e1413b91a09ebf36845a14f459e8a420a500c27704c63d7a4feca0113fa3fb623289fe98ab315415982a714293f46953918f0d024632714c053040d36666cc919c9c2f385c7144f8b84960e4a7c3d0ab1fa20bb48374f55a5ce0cba5a1cb43276e0acc4fd44e189c2144a743c7d7153937ee2b9878c856337ec15382b1158939a60a0836a805f36840174dfb9bf62b72733c0570409383e9ef8e66863f014c18f402f805e383c01c4e25a182098c8344e19a17e1a048604e0f9c4a383c2e28e19045e36ac62a82971bb138667128b429bb338646ec826320d60fc48324e259c1e17147124e29a0da09847a94e2585620a9c15989fb142a08bc6d582971bb21a04131906a9c3f215c4304e199cfa098c7344e1784ee098c7a14e13ab2a39fa707cdd718aa2d0c33a822f03ea0a5c6318dd904c641ac83384031cd13836791927b07fa4812700c6c11c01381e3638e01ab5616aa6dec6f5125535365f48bc717de06a404484670fae1104a6a85aa958f3c7c94d8ee892d73bf479683e31de1217642e88ec81770d6416c402f817600bc2fe87b31a9a36f41cb40bb9c0e00e42ff80bb158e38042e385c512d617fc56394231c01381e01c85ff01762b1c05b8e019c02121433a8c5598aa28ca700c343146619641528bef17d22d6c3eb852b07be11b433a951107862f1c469808927c12b1e2ff85c503b6003c6d08ac69bf70a8c5ad4ac7958e28041518dfb14312b1e15282af158e37ee33a848507b20f7a5a1cb43276e28026facd03145537ce7008dfa9ad30afc1894d4d8f761ecc6a6447ba4a21a0492940bb9c0e00e46f982a7056617f419885c70b8a1eec3d98e0d284619dc6b48b490faa188c6fa8b5f0f1a152405d8b590a5611ac2d188d712360cf439586f5169902ee23d80ba9c1b1eec3d98a1d142a28d433a8623145237d42308a370f1a15f451884850a564942703c039068637ca700c6850d06412a6fdd0330d0240c26f9c2b1056637ca6fac64d0d824a0a6f9cda113f537463e786c10e4d0ef63d9891e80732c7401c83bd1ba137be6e38b1e9ba308d46e887b30f822ad458283390e762c7a6f5c89f1241379e98388dc9bc35704504431f863e081a6ebcde10d06375a6f0d0cb0d0a42d26e9cdd31bc239c41f08e729bc30fbc1fd9098877b00e41de4dab888e015c1ec43bd9b420b6c585822f03ea19d45828c631bb21a0473d90a707ca42742fd83bd219a36ac6eec6c7162937668658a5b1cf9375e34090b29ba739dc84d83e521493746841868121012aee58983c5162d2ade55d8ab69b97511c2d54d6388fe4c6205dc1b50b8e171498c80ba92071f54481491f836a4f72445c88b123d2aee1e28aba807300e458e4d359f9202a4796483b8f661f0439940399ac600e469a8da11075370ea118d9c907717f43e087b30e6a17fc3dd8b1f160a20ec6e58dc3233d372e5858cff1b8d20ee58282db051e1f043d98735163e2c2c0f982971b8e467c8bc91091f021b1c65f883b19b1371e19a8b0e9b4b1f243e382d705aa0d6406781a09ac734d46d285fd1ac63cb43dd87b3160a0d0c58f8dc38d8e1b0458a8d031641358e6d08d629b6b069c54e4d638bfa34d46b18db49b7b15fca8a4d638e2228140548d631f9136d66d58da49b5f0f142854dab86862c7a6d2cda11615368e7e48f3d05da3dda6cecab505562c026c8c6f50e4d35362be878c9a6b353401cc0391a6a17f46c84d359b3a17f494187bb0f660d0c69a4d9d8bfa4a0c2e28d8d03b6412c0078fc71e5602a46ce8da1836207aa6cec9f9140608541769103106a458a6ccd17b07fa3b2a0f5c1eb1b27065c05940bb8176025433b4039807217f43e087b30e6a2c7ca8080ab0e3649f26bdc74f269535b67d980a91e1d2c1e23b80ba83db2c1c59786c1165900e62fe85ff007207b46b1c7bb0f6634d65828b1f0d821b1c5908b15191f160c3c64039868600e216dcb01055a281201cc5fd0b8a36340ed800f0071084e113935a83db48441fe8f2e80732ad458282271e5e398c9ad82ed106a3ad2017c1ed05b6323c0f682db005e00e41098b1c953b14ac35dca9d0b55084e84987b3005e1eec840821316421e3c36d8b1f160a0ce46b14213a1021a0c8598773218a10b4214909d1ea242b401a823504250ade3d987c10e75084e35d8ab5266a084c155880120b64b3c5618cbf20d5020e0f98cfe80731ecc3dd85fd0f1e2c7459087b30bfa1f0439a80830d061dbc969925f1f9200d415b85fd0071020e59085fd1af64762017c0830bfa424c13a8b1d005e34d40414d4590124cd269ac5fb0bfa42747a88035212609d42e485c71cf608bc0548d45016a34d483a906b2b1e) (q (ReplayFast.packedGroup 6 0x216e083906690930954035942084bf32143eb802f0cd219ac3dd87b30cb21f048f98971054a28a4046852b08be349c51b8d0314561b1c956884910b6248494d8331066a287c67f941f03ca0af4149823704be097411c8309144a037ca3789eaa5374a6c39386f5143d4ab646d889f0b464e8ca32854b13d6102c2bb8a2ea5370cf40554d27854a28a404687d70f921eec3e386590f821b041be8d2706620cd450f810519fe313c0f2929b0a92156c2a689eb145e06ac09b94b10142068294dc5a311a6235442289090526098cad94d278d821f5c7a285490ab6153495f89eb145e28b463c84871a4d3d1636087d7263d35ce0d389ea92e300bc33591f3190a523401787d70e2219a42e485c50f761ecc32c87c11e8a1a346818971066237bc5898a0519fe507c0d4852b1b5634742d5840b11a6225ca1583c5162e4b1c97380d5095e05042b9854492e33d143dd87b3005e19a468185e30fae19643e08b13140a25c458a808d035214ac3638d729e8b1f5c388802f0cd2178c32c87c11e8a0cc46f78b13140a2c844b88cff283e313c04681a90d8214ac0f282bd18c634742d588d711a6211444b829328560f1c1e28b17258e121c97383471a621d04377869c9e8b00bc33485e30fae19643e08b13140a2c844b8808d03521b042958d739a3a16ac46b88d31236211444b8727100a50ac37a86ef0de22c5c1e18b0f258e0cf467f941f25ce07941a38d3105253216017942526661f5c01786690cd617242e287bb0f6619643e091f3291a32143468d030a5635cc198833516a228545a98b4d01123474a8886c719fe507c20588d711a636ac48d889708820f1494d8b5521ba4b1c03d80d514de15dc2574d738a561f5c5a88a1516a60224a888d730d8e235c469833d1236225c396844107c60fc486e827704de4ab47a24d738a561f5ca888b53169a235c36387ee990b1f5c3dd86590f824d8c642833516a228545a680890a56544462788d318c6225c22083c5195a2d52642c7d7142a4d4c6b98b5f0d8214aca8888d72632246c2ab854d100a2d4c6428b56a6c71f5c198833d142a2d7c5a686c10a56544437a95aaa6a71f5c6b98b5f14de1b0429595110ab64c62999c02f0cd62c02871c91b21c54ba615f86f506064ba442a817726654ba6181885510ae21ac48c83510f321c920b7c92702de4ba29a4c6c901be137299cc6f500fe0afc54e891702e24cce42f8312a66350940174db58fae36d298fd3190b45281e22f8a06a633235c46a891b12121c9c3d09370a0db41b42d2531380d6095296bc547031e145a712d2d71c494c1e046919f81fe467a3f7c6f50fdd4bfe3a2812b25eb1de440f814ea5e72d7435f8b52a5e31b245bf52ef88165192642cc8516a9467e1e286fb233d4b5e12e9416a5a7087c1068e92a0ab41549695069834e41a2969d0b3041a43ca82ac21f042e415282dc227042a087482d52ad8bfe17f49084e17a55a385a95fc55b0aae15344f58a2b190a28ba2bbc577281145c68b88726a56f1bd4a9e529b87ca0fc439692d3251b0cc411a52298fae16aa910c291069d48268f691f3054728141518a14a3e727ec8f6d1ed055e0aa458051ed956a0a9456251e782220cba7edc21d1fb54786a4595b2a3bb1f5c360855b19d20dfca8551db88d614ac4814cfb873633ea890d3b10b5141d60f9822c95f71f5c57d4c17982e448483a90cc985b30b485b8fd305da41c2836d32d10f5384e8368e129207188c481507585da0c0483a487f88d621fa8d2ce7b05d63aca8d0c1850a85467ea1f8440964715e458a42db98aa0b6a581d019204a0f8c820446188d62c0c33a84611645463e8c78227043e39d28cec00f07b1463e859821d1e1945ee9c79356a2e3242448c514b8fb216aa89ec7d90b45448660b8fda9f0f1d3ca604c25984a3e1a43fc62310fd438e36387269b4315ec2da417f82fe1102563d1e1158d367662a82db163935b61588d9d163921fe295887e91df0a9c3118b5c90ff1f6443f85aa836b3c7c3408f20805f17346d0802e809311dc999402f805e06d4477867518aa0122477c02f036a071c2e385c50cee23bc87192ac98c3044419648ef805e06d4024c04916391ff62358a0a8093071c02492ad21c63152024c5e305b619d48658d6d0d02071c11781f518c60a5c1058c61090a23bc7b48ea3222e01243fe48ef8bc6281410582db051e23bc3b28681038e08d458287b3068606cc58f86c11a6a528c3724c619e1a3ec488f802d18c2321a860cf0f24ba0fc4910506f962644f458b4d6d8cea0a3c10581c7045e079414b81f518c635b489090c120de452a860c033039e209c96790c101523cac77d83e310a63bbc2138f04a2433f1c72183f11f4d35b610581c71f6644846b690c0a2973a9414b8e9491df18d44778654a27b0f145215121845e0a5c89086852255442e3dd87b3071a1e4a477c8f311fa4b3c41888ef039d44260d985b8a1cf1b048ed50e3852e08ba86ec1a90a5616ac86dd2bf0161432e2378461140d431e1f7921e9b87236c44f85a30b5615240b993f495874104174915a8177034405d41b5805e06d41068ac31616370c58e41b5a18e06d2560c58527f906d61588d9d158102e60da847f0171431ea118b0aa18300cc84c958ea15700cc0009099aaae073a844ce6305d23ad2841d16305d2412a840d0811e42) (ReplayFast.packedGroup 6 0x4eac3948b07043e0c2a6b4c339156905e60bc8b1c9a774ebc3bc4cdf8ba2175c33b481f829e207c9b84c8f894a1662591c58914792c1e1b68371160e2c42194c3931a9245ca086c32b065204341024b07859a0d9469d836692ff1b643dd87b3191d1cae3598a3c8aef157497a42db8f9e4bba0bcc1730f661f0433c8d6d2a1a1ecc16d817916461ecc16d817927d62c7c3119435162a2c7c58286c714ce2c841cb86e506fe47620bcc1730cf235b43d987c12a1a2c140bc857701e20b6ca1881730cf235b416d81b116362c7c0bc857701e22c1c23587d906620cf458786f512fe2c842c386230e562a7448b81712216217c6b48b1092ff1b044bf4b078a424f3c58b497f8fb206c44bf892111b6419c89e4577960a05cc58d8a67034e11ac58f85772296235c3ec82db036219e46b6802f19be505c6e38b0699bf05cc33c8d6d067a2c3c37a833114ce2c6c0d387d92296235c48d8de09577169ca6288d711aa1e8448d89090e461a04ad945778a562c6a0bccb1b162a05e42bb81730cf235b416d8abb162e0d0c01787b30f82364466f8a669b23146c3ec82db2746234c44b9421010a02546808b128aef05e458d857716092c1e48d93ed161d15de0b98b15163e149c3ec82db0f761b1c58393e90aee24846c88173163e25fc16d81b10cf235b401794168aef236c44f857722792c1e0b98b15163e1b1c29387d90cf235b416d802f14ce4e8c46b891b12fe2c1c6c8cb0f1b8e3642583c1b1282d25fe33c8d6d06620cf439386f5161d05e60b98b1516360b6c33c8d6d1642155c4bf8abb162e11ac28d913d11a6235444b932b160e299c0bc8b04960f2c6c2ab851b227a234c44b8b0716262ae40428d0082f3155c0d3837f268205e46809421012a2c4a4bfcb0502e60b6c33c8d6d162a2c8458f897f0a4e155c01781b127d244f446b88d5123624246ee8dc7282f0414a04c1172807517411a497f8a4e155c33c8d6d06620cf458786f512fe248446d93e922794fd615f88d711a6218c435953705220d32977c1a7277917662ec867699bf06b439a823528ba351c0b1878b257915de580854b1632337c2bb92ef16254fce094837126812c1e0d68b06a7df1b643c64b07812a2c1a9f6c62300fd4fa622e80b6a7c316140b553df8382071419453dda74a1ca29dec37f0ab61b0498cd3190b4d4ecea9e874706f2432e4938778a077164c2a98745117e23aa6f0c6230e5537763ec86bf0aae25fc39487a10d021dd216dc67902e60b6a504c08d1a0119b6338866c92ff1f3c35f8726923f118c8cf417382e619ac58e473792fa17820b9ca090e6e247c0b9866f0ce600bc3e0897f0dae0d0ca91491f8e6e1ecc48f8ddd02e61cdc5048b150a360d0c6728de0a03f40ec25b901e9bbb1cdc3d9891f02e61cdc50486750cb21f0458990cb01060d0c5878ce51bba2812837c37f14cd358e821868120812c8e2bc93ec94131cdc6b187370f6628240d98b1f0b6a14a45914a0982e619bc3398675005e1f044bf8b1f010628245824ddd8112467c58b4a09961e1bd43ea86231626371c03f89211172227c83793b714121cb46ee93b2a76f03fc6d753b3a6ae1a8c93d506fa0de216c52145099236142435994f88e6f1cdc58d53318b1610ca39bd42302e619bc339802f0f661f044bf93310a4a14ac58a8b1f06861b5c39b53318cea2c4c3ec87c1140a544446988972662290a55dc10706864dea4bfc973276d043e289850f021e0f624bec3b50762143a230c1c5076a1abc2f043bd83e6234218ac97d12fe17820b9c66b163a19ac58583bd277a19cc33a87c1156a189c58d8b1302e62c7c99893c107aa2c5c28f922682e719d455a8b131636189c14784610ce60c541ea8b17157605cc1118ef882e71bcc29587d9153a1cac0b98921113e340218acab5163614ac3ec8627051e11849de866b161606c404987c90f8e041c43493b3161e0cdc37a807f153a245c0b881a710be299c18a94f302660794a1953b3820e19ac58593b319594f063d987c1020e1ccc3518512a77b19ac58593670cde19cc01793b792ea17829d9c66f0ce619d43e0864907b2361c1978017059a095a284c6fb01fe1eec3e088b510c614229d8c10506824dea9c8c2ed20e54e363a7812f0a652cd65988b3f0a3e2cd2598c52b0a462cc2592cb250a46146c5964b25964a14a459a5389a712147c2918b3ea7132cc42928b24916722cc48b872aa70b118c9b5c089233d4d9e0e181c11b0d4d9695d85148a131424a598487057a1ac23cdc6a30dcd1cb624f93568e531cb43cd8728a5e71e2c3724c49878632aa10dcc490435315e9798b5e855f5094904425f8f820f541ec9357279e006462b84e302ae03da017c02f284a00bc335825f055e50749b1ca31054a2d628f6c3432b510abe017825f283a2c6a151c523233d097e017866b23da097c15782a284bf00bca12825ea3e704dc257425fa3da097c017866b0f661f048f99363054a543451a53638f661f04a868b5c854750941515353878a32aa8f6c25f005e19ac58f931f23da4ccea128a04a6630f0c1e2929aa63f1ecc3e0950c9a07117c5a8425f805e5094681825f005e19ac5a482a514394a6ea638b16a0cf15242ad854d14ce2c64693c13702c9340e12f8b04990b1afc3bc425f84be00bc335820b23da4cc41514971867a08d212fd33104bd))))) (q (q (q (ReplayFast.packedGroup 6 0x94e3e0823902de012462a80830cea196451d848504a60acc01c8623143e28c450e852b066a240c13b8fb084a71f0411c816f0092315404186751b5600bc32c8bef17d22e745be8a33178e1f5c29586f5066a3534a8883c511ae438c129425f8f661f04a63825f0b69212628d8bd28e572f742948bcc8093012423f80b684bf184412f4599a70e0822024c1b1005e2c1c02442538f8226f45e88bdb0e5a4da2024c04904a6508c5ae4253a846094a241c7d710ca217c46d89170e55094e0248b59169a2d2419a823916b6094c0b7865911de476c13b82631ed101260d8802f160e08e40b782a717d2166402442538c7a2122024c049047205bc1538bf116fa0df46a5802f173a06c424181071932175c31e82530dc64f3c52b912d28ba0e5c6ee459982de0a9c11c8be9047205bc1538b9d16fa166468180491931340e08381b10f761ecc3e0825326ae4f3ca6f84e319ae1e3264cc28f0f8219dc30894c68b330124241c23902de0a9c5f78bdb0a4219645988bc684a718f42eb823917de05bc0178bd10dce1b1c896827704c63db211cc16f0f8219ac1298483263e35a464c8cff067a00bc33286670f8204141958461057a4f7c335816f0cd21eec3d986590472261c50a8b5116aa178423180890de6148c1e282cd0d4a11045a48b4f113622641b788b510da36bc97d817716ae0d443a38b5f0ad216641c8879084731f04082832b27be05bc0178239221d32666b4866b0cd2196464c8a15169a2d445aa846301120a8a64cc1b30cd21ecc32c82a51452287c516808d0a46467c22e85b8908f27344d189af1352257c4d087cf0d7e165437993b28907120c129c66b02de00bc3e08253284a4c7c6818cff067a08e49b1866b142a19a45a8846701121f5c3328667005e19646c88b550a5654441e28c988473199433387c1283e118415e81e50cd21f243dd87c70cb20a94514894f011a4a441668a1d144a0dbc11c8293108e21b497d834d145e04a42cc89eaa553129428b519d8dea19a4514808d0cce19944a7894d0bc21f5c2c7839d0f7619643e0852b08be2cc45168107003628ac95688e90e9e28bc64784a513d6145c0d385591891340e0b7802f233a19ac9b1852b0fae19ac3348659142a2d245a68d032a220cd437a801b11ae438c5a9519d82de00bc1528a31143a3d8650f86f5066a1f5c3348a290f761964295845f166228b400d8a2b0d8e4ab4490872684a71994333866b02de00bc3e09425263e50dcad6919d283e443c4c385e1059a094c1c992a91ec1443e33286670cd605bc01782a5146e253c50e85e106fa1b0435282cd04a60e4c5128239221d4676335816f005e4dac8ce8b49066a2d329b5c66902de0a945188a371452287450f837d066a4daaa1bc33d066205bc0179437233b19ac9b1919d0cd2196400d852b1a0550de19e83310cd205bc1528a31146e28a450e8a1f06fa4dae3dd86590a56117c5988f45257e28b2681ca1516a22d349b58d0316b150c6138910ca82f1d1ca608bd8a6d74dac5aa519d942a2d7c5a6919d16a550262a68b56a7db14ac16d53eb845e079414944f3876a0ebc27953b787fa38f29d7ca730d8e2a129a0d3550dc52d161da83b313622d144d053338ada14fa959d2b30ef54c7e5ae82a5146944b6896816ea6330f0c28b4d7b8b1e35ec599481f8e8a1554095881ea60f4d2c2d552f58d821f5c98c52ef8a9e04ac49e52998ada54928cec1a91b7944b689682611f95094e31e8252a27b005c04d9432a217188c93c50678ace54926eec27104c641826e3c7bb0f661e3a395c5a30e4e15243954dab93760acc4a642af838607040e294dc82df05bc98f82ae9b231f0462792f90222318c2308516940f225ca1548b38c2236aa0b9c45f078a36442d5416f963e05bc3d9817302f306cca51417382f250940b9431591664eda0b9c1790cce19a4017816f00361f04332831502e6196458d8b170fae281c5808b13140a0f143f78d91a9aa50aa503c46d140d006e33386690f821cb4083897d0a2a4eac00d83d89663023422f919e960f041419e94088653041419e937a862b14ac598872d062905be58f816f0a522c520b7c32902de120c0bc432982e605bc0bc86690cb235a45838179065205bc3e0865902e619a458a8b050d8e35a46c893df283e199c1ea802f12ea2c4c58b8a0527560f1423186a508fa488a6c8c33d160d35a60d986670cd21ecc3e094c70b6a097e8ce825e960f2c4c502846316022c4c58b9307161d0ca60b7817902e6120c904416f963e2c54294816f16350c1625286b082df2c141828179162a199c332802f0f820ca41988dc727be507c4ba82bd0bc20b343528b2316221b1c5908d490aae1d1c9b8816f29890ca61578179162a0c1401786c70fae19a45898329161e1bd4393892111b64ccc3f7c1a908ce16aa194c9730cce19944ba85e10f82041419e832b0d4a0b345918328855f05e40b982ae860b05e458a8173005e35a458286670cca1eec3e083050662371ca0f93df189e25d45338cff0bc22c1c94c905702522c42182c30514ce1b1c3eb87ef27450c1633386650f761f04082833d06564f7c15e8a670d8e1f5c06f93a311ae25d442c85e1160e0c126b4cb050fae1b1c6b48ab514ce4e8c6c887ef91ae1fbc5874d918d8e1f5c3328173005e1eec06f93a311ae25cc4ba88591236) (ReplayFast.packedGroup 6 0x53129bcd37926e14fbe2b793eeaac7075c1464deb878a148c6f594f8a6c34d847be80a91d810a0e0e181bf0505516651b837f143943763e085129bd737aca1546378fae1fbc46988970882235c48d8d1d0b1e1bd403f88e50e4e182431b86b90d8a208c1e483f121ba01e403b87f528b203ec97752d78cb2110421f83c308164b5aa76c38f0f761ecca76554793d60de451252b3ab3a21827f3d2b328952176ab18a1e85471b043e7839b0dea0a8c15f874706e62172151c2a3175134de5ef85232a8d217669b885d06053f867f082911fcd0a8e5a78087054557561b8837315210a8e1518ba4aaa355442918b76aba70dcc5d84b618112021c5b0481f86fe207aae8c37f17793e1e19a87d5055a2d5c7c38b4ea25b1ecc0d98da10f76502c2be84730f1a337c89686e6ab9f48ac93d83e324092d961568b64ab3356645e855cda31a1c648c855cba316495438d9250ab932e0419a8ba0ab8b2394a9e8bab8e8a2eaa95bcb69256e2db2ae1cbd50e5a2f7aae0c54d1511276e44b89db17022db41e1953d258e1bcc5bb55bf96be2d241b98b4ea77b35cc3eb8a3713d64ef450e551d83ae08d28aed15d08e254728aed5370b1e19643e0915d17a22ebca6f8cfb17c554760d486590f820ab4aca8b5116a6022465594df2a3956ee32c87c113d628ac51294df06e233ec51755b986e62ebaadbc7d72b2a4ef4aba55b3873a23945cf86fb17b9436e86d85a88d771f5c37985210d7556ae06a84ae978f15a43c6445f946a28545148a31145a023422f87d7178d5546aa88b68aac7558c5ce4df59bea28d2aa3cba116be2f2caa38bdeab4f06cc3d984730b711d9e47287670e455656546958d855a29baabacbf1055a2d7aab1c2ad1699555e3e98caa948b1b043638a44953b06a454e555196922dccaa38b76953b1f5c2368a9caa8f023448f4dd996c637642318bc892af25544ab93aaaa8b1f54519553796fa0ab45a45533a98e111c2dc5527aa4628b27b3cf671461548e5aa82ad17b53d9e7b38be8aa3b153c5ab401b8a5614a42918bcf00362f62a8dc5250a3e2f4c00d8bdcaa2f4e0ca8b951b0a562fa2a8dc2ad0a562d62a8bc52b14614e0e51a938317dd3d9e1568b58948f28e41e28a46859f39dc1f590a480471f04167832b00464eaa750cf5901523a841488e8e9eb33d641488f66aa1b3b640548f8eaa17160c37355099f460fc47de53ef8f761ecc9f755058d464d0aa81c2ad16cd4b5e3dd87c125ad41b6094906ca6131f3c5f65181a3024c248ca54fd87660ebc240842ea97f1f3c40d45878f761ecc1c787930f1e161c37345818f761ecc2c094bea9ef091c03a54dd8f761ecc3c787930af61b9aa64c353069a1e841708722a95b01bca1b4dcb9b961022a54c5d50bb619da8abd15705c642da89bd08d226e0bac8e354a196da2de453983991af5008e01182d8a0ef471434091c29fbb3f741769076a91751d49f49436a90f521c34286811e1d521e78686831e5552165bb8b6d16f2243c5ba54538d4a0b5a90dc09508a945765be8baf06e22a327fac2eb1fe9358e70c8d6305d24572891d1232436100c1f48ef4a4373c7c1f59226a2473c2490d83f124a111ee23d86850d0649e287fd0ff0522449a561cac3217d43ee891829121f5511e90282eb227d5106a2083f9080a3b3aa20d1ab07f63b72a1fc37f17e5469e8e691a707fa3b628aed15b0d024572a1bc63d04b147be78491ef07fa4942a0ac01103aa50529f4c01f05b14ece30883d49b27061c6c9512d8b8a44b29b5cbf1151a0de45d7536580ae318a9b1c7bb0f661b643c7531f9522153c5f3510fa44a49cc1f88f1c859f313c167506992fa4d926c8c287051a0e2412c49db96e650ac5a4484983ae18022e9c1c3037e0a1a0f5d3e90f8206c4a1081970232509404a85d30092024408f8dab03aa06fca9080cd26ae07ac04794e106620ca404289db1b221cae39585231091364605b865908fe36424edc5d319be01243e08c631b56531c0df81d529c2511437383c113b62d0e28f872a93b71964706859f221e2d0c363906893b3148c4ed89d90a52538460a49db8a46276a956c28906ce09622ecc0cb0bb1476e28f8bdca33f184c1174153834e054a834c7d716fa2da4539862320d144b62e38676a21f2f345ca919f177d17662ec9520a1c71b8451e4f6d8fae19a43dd87b30cb21f049cd87930d661b9c35185490a2e168c1e188d711a6246c44b87270dea2d34a158b9296872d0c5f545d98bba0b5a2e9c5d30bb137665ee8bc9233e2e7a6d5c7c90f761f1c3d98daa8b331f243dd87c70f6616626d5c235045e0cf42cc4d9197b22f148cf8b9a9adb24fc2194bc78de62f1a6a6c6a526852f1e1e284411136225c45a88d32b8636ba5a1cb5d17ba2f245988b9e91df05fc5c9404991de01240b78bc70cd62d0a6a5c00f00220282681c0d106b20b4a64cc05107b12f1e02488ef241105fe37983c502fe142a583c2bf296523bea1281b111de240e04980b291df01246b6425d9bb20974138912b22320fc475243158166024c6b6425395ee147c578423980de0682024c25302de08e40248c550f82020c47782b30072287c1598a1d066a1bd43ea8c550cea28a40d9825f0c4628b4291831491df094c0b78239009231543e0808317de2e745198c550cea2f1c04481b30cb2097c23182a317b5)) (q (ReplayFast.packedGroup 6 0x1242e9957506161c5c22592a7051206cca8a81610231112e0f593830f761964083810510ae549c42e844b0ad652c2225c5930f9e3e1cadc8bbb10ce2eba185c1eb2706060ca9b95750d82029c0d9804909c20c2c1ca8289254e041c082952710ba112c372887a88970e6c37985930d821f3c0d987b30cb216d42a485651f0e2eec69d430b830654dc27081eb270655d436080a700921eec185885d0c761b942418289050e071c0ea891d03661f243e387b30b7216d408c8cbb196a007c00c844b0141247619a80f9031e0dac15e83131c3e0c0a241c183014e01242e9824710ae120c140887b9f2a02a477044838c7a06cc3d987c90f8e0a341ae81a10906112c2dc485783d64a540248103257207546d5463b8f6605e40534581831e065c03a92b889c355d41bf95948307029c0d981eb00921f243e386590f8228740c18a2509c2160451b83730e8e18ec19e8105283e313c9538289050e07549858155194624740d0809919bd18ee9c19545143a37d442e82bf10ce06040be92b3062513860f58183014e06cc8968a252706551450e80490cb228dc1ca874705124a9c08381052a4e37d4a60885c830707ac3d980a703664a5402485d30f921eec3e387170616060c1c58da10f1e0a3414481d503ae091ca6e92b90d4a0d9c246c191196a0462185c1b3067a4a7a0c1c1eb2706287451b86c10092174c94a871713d65164aa280a71bea217437a8a33030628ac06f855d091a071c185885910ae24b448c90530ef91236143863d2b4e120e8cf867683071ecc0bc40a783d64e0c02484e10c7621eca76804903d64e0c270863b10f654dc7b39595091a04a41b890572b32029c4bf833d0f82507c6519286814f138402481eb27063d9c31d887b091a54dcaca83710252415cacc83990352174c42e86f5066a0afc8ae81d719f603e408383132a4e14840c180a70905457631d81eb27061384a9b80491ece2174246959506e204a482b915d050d33ee32c858f0fae123437a8cfb252a1f04974866d057e0cd41cc81a9272e0ab4043930317c54e5e5a88b5701124c0e0c194df2a454ba632c87c127de1cb45f18f872a4d4576a9b82bf27060cd437a8f670fae1f0411b834d10de218ca5983132a4603e428a83c322ba111ca8b8c3ea337075c143487b9ece06a4a9b87d70b1e1964aba887b091a0dcc3a395d72336219c42e8105261603c4acc52a78f921f1c31e8259295a01ac0d0486787321bd419a8866a3370e64198833d10ba1bd4433c2bf11da219c4398177862605dc1a8487baaea54dc1ca8289091a575411b887a8c7707ac94a80490ba61c5c31d838b051a07540eb919b254e4afe3dd87b30f1e1f243e393630d4a0d9c0c28191196a4e5a953c7b30f761e4ca85878ea33701242e981eb252a1c5c31d838b0512091c14681d5257218f40eb87bb2512466c1b381910272009402c86110cee1784226844726c60f04217519b8f661eec3c9878f0b0653a238bc7bb0f8e1f040d58135071230440b18367048e03bc074944525725774a79463b83d6138494a80490ba61f0438b863b19fe507c1668c4f03f60b2c55d8289050e0d640ea81d7004a19b4981807503124a7a55dc2cd0ba60d5ca4581d5051918ee0f593831ece54dc0d4885d066a18ea38bc1eb27063d9c270953703520cc431dd5172b6d13860f58f670092138455d8a3729da07ac3d98a25143a4a549c180490ba61eec3e089eb02520dc482b8a2b14664afc38b85490a9e1e348718a2f0d6652c4a1b8287038e466c67f941f03f64b9c31d519b944a28749c18df510ba536415f92e90d0244ca38bc1eb0092174c9c18a1d144a27ac95f8a3306e204a482b8a2b1ae60e643eb858f252a19643e0919b19fe507c62781fb057a4b9c9fa8287038e075c953863b145e4bec3a7887110e623b446d87170b4d18ee3dd856f27de14fc31d85e0a54f1eec3d992a70b52235c469885910d60c0c97d86b3145e50ee2b7878ca7eb4b9c15e8a25143a0dc4094905714561f5c94a85d30f761f0411b863d2b1252b41a694150a8e21c4a458a2f11b61cb459985212a4d466e5198a15143a4e0c3eb858f1bea217437a93f519f616a451786830ade466a95fca15144a27ac1b8812920ae28ac6b983990fae163c94a865906620cf442e86f5057e33ec517856f27de438c3368a29011a060c51681072b752aee0f58a25143a3d9c9c18abb06e61d1c95f892726e215242ab854d145650ec51752bf943a289495f874706e61f5c2c787bb0cb21f04435953d0de61bd4516885d020e507c62782bd25ce4bec1a88517145e048c631844d0a8d4afe3a383730fae163c3dd865906620cf442e86f5298254f45168927257e4dc2270c1eb143a3d9c94a80490ba61f243dd87c70f82138451b8abb035604d41c48c1102c60d9c12380ef01d24ae4a2281a12bbb013c04e8cff19be0b5a55dd3830d823d9c3eb8d7313d6156c1bf8a332a2e2aea270c1eb0f664e0c3eb92950092174c3dd87c107161e3c3c9828d05121acc2a481d503ae091c95c84e10b0e35cc2d388d712365774aef941f189e51d2aefd3831bea576aaeec331067a576e39386f510b9161e3dd87b307161e3ca7586a50b0d13862908527145a138451555d9835214ac2d3487b9ece56542ad848d289604a443888db103a33a4056887aabaf1afcacec5270aae) (q (ReplayFast.packedGroup 6 0xc2c5cb445f8e2e2f7407f8b9e83070a8c00d80a70cd201243e0834708be0cf467f941f189e060c1da89c5129626e43dd86590b1e1f5c4d789a3168a27344c386f30e8a22141ce934a83070b342e9818288bf0a8c00d80a70cd2117c43d8bed16c22e6c1cd86f5128a2d646238669178a165498480490f7619643e090dd232614541e1942b1142227442587ad0e8a2f840a0836706d608dc14093ea928b21ec15180a70cd2311c43d8b59014e19a45e28bd916f6117c5cd833517da1b0498486591bd521ee22f82a30036029c024894508da06a43eb86690cb21f044e389cb12b60cd45a68b93010e27a443d8a7c92b719a44e581a90fae19643e0895b011227a49f68a7d1b7a2a14a6f851515120f0c2a6955692b719a45c986f512b5272e0d487d70cb21f045b9808913d221ec53949c783521f5c3348659174257245c089c713962d7c5e5839b010e27a454889f58a5618da4f4c7bb0cb21f040d5838926ea04d41b3854923264c64655494588be0a8c053848311be11b40d48945172e25fe37a833512b714ac4abc7d71c01251636081a90fae19a432c852110a216ac19a88d711a622d444b88ee91bf19a432c9550890719a432c8d3688bf0a8c00d80a70cd207ac02486590f822faca778bf317922d8c0d487d308be43748c9848307122a3c43dc55b10b632aa241c01b0092029c5f990dd16fe271433386650ba61f243dd87c70f82558c14683670bc207540c28191026a050439686a3151e32d42c58d1517a5117e15180a70cd22d8c0f58bf300922faca7787bb16ba2f745cf839d01fe21ec22f83310906464c1b3836b050208d2241c2a303d62fac5f980a70cd253bc5ee845f06622d8c5ae839d173e03fc43d84830356006c08f448396ba07ac5f58bf30fa6163c33494ef0f761964547848319d2102c469854729b656ca22fc04903d6029c33494ef16c62d741ce8b9f01fe21ec3e981a917921eec32c845f06ce0e24547855b26a521ee0d4858f024604d44108a8f11be33a222fcb9f0fa606a415e91932966219446d88850b522f942a49524854707ac51880a70f8221ec67f801b08be2514334833d283e4b9c4a581eb0545254e1468287072a06ac95342a38cd219641514945814e19a400d887b08be07ac5f58bf329de25124a5c7c126ca145a4a2c7d303d6289c5bf833d103627d448ec1ab023d21ee22f81eb0cb228d451b8a31144a287450f87cf0b1e0c2e1b9830a88bf029c33386650092174c0f587bb0f82215c22f833d283e0b3443d838906ae0d6414381d712ae1784230868d0766256c4a589450a8e1174360952912a521eeab1894f0bc1117e42b801b03d601246fa845f1462287451b90dd232621ec1c493ed13d521ee3dd8367026a14ac9de445f83d6215c05386690cb228c4151ca2d0a42117a0c1cabb23364eaa00dc0a70cd2196407c8107020a006c0c187170f860a8c19a95c917362e445c98b970f9e163c0d483990e8e119c29086f3260d0a8e02480a70cd2041c082801b0306196407c87170f860a8c1b6868d08ba21ec0d4891d17422e5c3608850923b06a43eb858f1a6e1b04428830b175121463eb852110a22012151c10502020b4c08386690cb20a343e1868d08ba0a8c43dd309175a2fb4a0b8b9a8547041c08286690cb2163c3eb8d370d820a8c5c88b9707321d1c3798c1b10090a8e0e381070cd2196415147c38cb22dec2c787d703522e0495b8b7316ee234c23385210b551c5e5f58bf316fe574c55887d317622d745ee8b9f07321d1c15f86fb11ce23ac431886d24420c5a0c1c01b020a07ac32c8a35143a060c1b68a371462289450f87cf0b1e0c2a2b5c59506171d1c433418383d6041c0828df5146a287405386670cd2040c1ee8187031e060c0b180f102261b945229185233214ac523418383d6006c51a80a7291a287451b89eb146252fc512401b820a041c0cb8187031e029c33480490ba607ac3dd86590306112c1c4830b046a0754140836b1b4a17742c0840b0906006cae487cf0c760cd45cd8b930ad62e5a31dcb7b16e62ddc2b5c5211a39006e32c804903d6029c33487bb08960e2418585d3020a060c11a828103aa061c0cb818f06d636942ee85810816120c15e81d72682071c1b6856b0d1a117438b801b084e46647bf9197220e1f0c8bb448397d653bc31d430b80921eec225838906da04140cb8187031e029c2e981eb1bea120c0e381d505020dac6d285dd0b02102c42b8a1d291a19a43dd830b13d228849f68a2290af07ac51a4483830608d2225c28d03aa112a0c1c0a70cce19a4081810707ba04140cb8187031e01242e987bb0cb2060c0ea81d70d1a1174225838905020dac6d285dd0b02102c241863b084e006c5634717831e0dac15e871717362e843eb81a90d8216a4a6683028e2f063c1b582bd01f20c4c48e88650d82236c5f687d72bb118ee5f58a8f17e62f245b194d719d115ae053868d08ba041407c8b7f16f61f5c0d4856b0a5616aa2b5c8d710c60c4c5b444838092174c0c187bb03aa112c1408105030e065c0c7836b1b4a17742c0840b06da029c346845d038e0cc433481eb143a28d41858a1e88970414080818f0ba60a241b3824705ae177495c430b831e0dac15e80f90626247443286c1113e286ca328a3e8307040c6d540a7814e44b43d981832a6e029c0d981eb252a) (ReplayFast.packedGroup 6 0x1f0c5f0404b8f661eec19e87c1283e174c0828665282a313c1518023003e140c3c6854927360db416c866919fe4b9c4a5845f057a07943eb844b2bb2235c46988d510b24cac236889710d621143eb81a90d2a018c32c80dd25f60c2402585210a4e2f5c9f78bcc809706a40448659195621ac97d80630f761f0468e840b009604fc544404b875221ac97d83990352163ca13906d025201e4a4f87f9069a1d3402581bb291d0c265418bc327e64fbc5df40dd84b629fc5d4899b169e267c5d29427010e0a4ca32942b046e4d3c1e683cb050e210469881c70fea1b1406e83088547172c151444b8fae4b9c33294150f82313c33485d30f7619644c98b770c760a8c29086f30816008c09f94a083d70d2c3e0818319fe029c334833d283e0c2c024801b0cca505415e8c4f0f6607ac3e487bb0f8e27145f594ef05464a44352939b0f1a0db45d8951b0a9206a42d288d310d64bec2b98be4869707ac5188857014e19a40c181050f8233fc19e941f06164b9c4a580490036117c3329415189e07ac3e487bb0f8e19643eb8a15129e289450e89eb145a0e74151929102520dc429086f320ae35ec51593ef145d0c2e0c1833d0f82507c00d80a700921eec3d9838b059a558c9cd87930dce13bc94342a38ba617240eb948b050d060e053866906160d2c623830b06962e6c5bd8183014e19a400d844b00920a8c2e989b927562eb415f8bc5066a2d8433386650f82120c5ec81070e6e2f3c363848d17c2117c54581a50949117e0d5838f08bd12961b892fb294e5392246cc8f094a2a2c96b837101be226c42c8a4c89070d2c5cd8b7b0306029c334844b175a0afc5ac8bc5066a1964a598865113e0f14a15434b861611b402485d3014e060c185844b0546120c3eb81a90cd2199c33286590f820d2c19a8999169a2e4c5c893ab091a2e5c0838737172a149c2d588d3112e22f4a1583c30a2e121c2528b990a964e32246c0a7169a19a45c987d70352196438b434b8092174c05381830616112c151801b0906199c33287c10696041c39b852b0cd219647b6836d071e12341ce80870a122e445ca905d14f914263eb81a90b56235c48d86f50e4e1b1c9d789a5134e18dc5df448d930226145a88b4f169a29bc04483990c6d0d2e29587d7035219a432c85ab11ae234c45a88970a120e74043834b11de2e5a1a5c7d7035216ac46b891b11a6163c33487bb0cb21bd439386b327360e3c24680ff06961fe2246c9ad13562f0431b8a868697218c32c86f5062623941a589a1091a2ea2284c98716aa2d34246c5092755120e3eb81a90b1e19a433386650cb21f044c98b6d16d22dcc5a488df27560e6437a8467020e1cdc5ba85270b56234c44b88e528561d3c1e192a916f1117e953828888970c2c0c1801b014e19a43d981eb00922faca778bc916c6163c0d48bb1173e0e64225845f17ba03fc41088bb25c1117e5cf8b5d17622dfc05386691792271433386650092174c3dd87c1020e0a8c9d5873717a6117c40c848327e62a3c289838f0d464e6a241c7bb0f6615242ac8793071e2a3a22fc7bb0cb21f04435889728560f0c28b84a50d462f949cd836d299d112e094812f151e2f941c79300861707ac518885703d6060c00d80a70092287c5128a15233a0a8e33281d7050e096400b8daa8307006c05380490ba61f243dd87c70716558c9cd828d0896161c0ea818313724eac9b186a526fe06142464183814e523405381830092006c1c5828d0f66174cab1858703aa0a8c3dd939b08961f5c3c985492bb2234c44b830b0906235c48d86670cca1f0422f87370a563db2241c331066a266495f93aa88bf1eec1c5939b0d6619a432c8805172e26b44d58b5517822a1c1cd808713e90c2e33486590f82264c5b98b4911be4eac233942b0d464c62151c1830f66006c3dd804907161e4c2a480a72ac6112c9cd86690ba607ac32c87c1138a2faca778bc9275606a4351951b1bb2169428b8b5d11a60f0c503418383d628c442b80490036029c1c5956303d6060c7b08a14830707ac50e401b814e19a433280490ba619643e0801b0546060ca0a8953038e075c185833d19fe507c01182bd25ce3534346894b08ba117c2b5930917da2dec3608d3509061c545d68bd907320dcc3a3859311ca23b442a8873061233c406c930b151515ae33487bb0cb2163c0d487d70ad61eb43608d3509061c8438a85ab11a6225ca9e8b4f174a0e74a3295c50f87102c09f47ad8fae06a4334865917be2d7c5e587178a4205ca09fc13f0a8d15ae3eb858f16ee276c290947689073b340548f8488bf2fac5f98b7f0fa62ec440d92a1151d0c2e0c180a70cd219641858beb26122fb45bd8b9b175a2f141b9856a8617012400d818312a6075c15180a70cce19942e986590f8206a422f84fd09061c5c3d686c10e6e0c2c19a87c28e6f1cb439b430b8d820c2c3e1cb91172a0dcc3a3959c86171f5c2c78dbd06162e9a3d6c7d703521f045d0846d2b92273437a93ab2b86149c70347178fae163c32c87c113262e0495b93ab11a61cb4aec855716e9120e0d4804912a6075c05386690ba607ac3e089c529de2fcc5bf95d327561f4c3968bb117a61d1c2ab86c9297a1de222fc2a30352163c0c180a70cd2196422f87d709061f0c38b846d0de6148436087d70b1e21442d5833511a654f45c847179752)))) (q (q (ReplayFast.packedGroup 6 0x1d1ca6185a297a71bfc37e85e0938f1c344e34bcd868224ea2bdc57b0b612ea63808732974f4cd49728414974b1c0c0414b618fb22d825b1c7db0f192d860d484710b552c96329946b0001295e36a89e494471c0428a45db894e151a05ccb6315b9018e2bf936d035e2c4c25285db0172018c0838a230b6a56c409b87b10a26291452b80ef271e17241e08b6115774e0c2948a9fab3228aa543c3d52766280630a87ca80c756c403149f59576010421940638afe06bc52280f10afe2e9403181af148a03bca2e89f50b8a0f5458995651751018e5d285db017206bc2bf936d0b2e018c09a94f302ca044c5434063974a27d42ed80b9094a06bc2bf8b1326da0e4c0b4816b026604c407780f104a21b9450083c10b8a172470b83d505b22c945828a9f2706018c4d34a018afe2e941c98ceb035e05a4099816b01e22c4c2528a0104a2385c6a48b25234d2e962bf81af0bb602e4252936d0b2e2e942da8a450f6e2e9c08981a1177705541464ba7835e291407892a1174d2e962bf943d17492e9e0d78b13174d2e962bf81af13ea2c4c5d29345148a2ea407783d5176317140f04ba5837e176c2bf81af0b2e075c0ea83c1174a04dca5c843308424ae40d087b70b692ea63958ac6974b07540eb83c10afe06bc2ed80b9094a2c4c9b6872b16c31b94500938300c638324fac1af0afe11cc2d945db835e15fc0c8929d02ca176c78a847301320274a06843116c20ecca2281bf050e33322edc1911446176c4fa8b99802e0f5a511c57f27fa06bc0b284a5144527d62bf819127fa06bc0b280ef0bb601ac5d28085094a2c4c9b695310b6a56c43e687af29622e64ab282871c2e27d25ccd3fd17312e9e39586e527062e5c42e8063066a46622edcba5094a028402885da974b15fc0d7847f0b65176e2bf9531253a176c1c78b61035e06440b280ef27fa06740cb84a516264db42cb8bfb173255941434b998dca549c9c18b970a46018cae74b97aa6e287255dc4330bfe2aea5b1cac5055a27ea2edc57f0bb64a74ad883928bb72d840d7857f032205949fe929d26da0e2470d85dd0bb62d8c21295250ec233341b59445095a0144a984b63a6da15fc94e83890bba06bc0c8816501de03a49fe8b97078217342ff8b62972f15fc21945db81de03a42e385db28ba2d8ea229521009e08bc5854b61835e15fc0c8816501de4ff494e84a5168a0e2498985c70c862aea5a2c2592b12171c55dc3c10865291ea4b829f0cea4eca252c1af0afe2c4c55d81c3148e03bc07485970b6a56c43d887b3168a129408f92a30bba047c08181c3090634bc7c544a5853e044c2528a8929c607d41a24b45838617749dd4b138fc616d255dc1af148e03bc074857f0b6a56c43d887b32a760a7425293ba956312f426a926e951303bc07483a3277606840999444950f08d45854a478afe06bc522d35102c928fe0e082a0944f17141e04a23835e15fc2d9847f08e616d43db87af0f6221a4a639357193201442e880a129624e3a510c33d2541286e1b98ba694031b945bf8b7517022de435f85290aa249da252c3b1075e25f425245dd87660ebc21945cb8ba21b9a279cb1514022f4201ccb1f00722fba252c5cb0bba1b8c56384f30949281e37985231b5d27d658b8b1d16262c645908b1f0b261bcc1e285230cba34043a28d95288527a658289df96fa0acc50e49db8ba232624ebc65d270927561c7879493a71d5451749cb8b061e524e3c111195a4bac46f8f54935b1eec3d7868a9357041419745b983661f8c2dc421d843a25124d3d27b07e248aa4d2ca5d15c20de4567499f95162fb42aa8be0933730d46208555155512362468ada930300c4670495b8fae4c224a9c1b31b41252e331942a928b17c4643472d8e0a1cb2477c70d18c1237e30c8e668c930e34a75443b8b2a10ea280c5910a01184e309864886171f5c2d3426984d20c2a45dd43705152286450827d04d6418a450cf6304ce3d22134cddd04fe09a413d8f428e6f063c2a142218abe2324440407180e214f40a1421997b2148c5f5420f8e6e0864110820f22012216309820290f7462c7628403232921966c9937a8cef1844223867690af51048d348458362364c08c481b9c660ff47bd480587fa0f9491847f580d2561a3e3c4bb099a49aa3e1c4d3099612e481c47ad89aa12f478d47379d2239e41088f248433431410c90588e2f42e47ec84c721911c5682d92d31c1d18ee2f990cc8c6f17ac94145878d2e1a64757456b8d321b42284c6970da1129625289d70a36277a252c5230a52274a246cbe905562d62129c2530a4614ac5774483a572047a22fc4b7099e3c6a225c44b2406484425c91fa8897112c25b84cf24e1112e93e84c324c90f3613e93fe87971abcad543a99c2e05ba1a6d4d528c90d2e7c8827d21250c2e7c9910d04ca4252184c7c10c22043c9d942a3a072130c80d41eb8256153c4ea41bb8dea0c420c1c241026a0e241b4413f8e8a04ac2aa853281bb033435840a799d24bb4a2540638d821b1c5ea404b83661ecc3e095328047075411a401b814e507405386690cca01242e987b30f761f0400d8183067a0414a0f8c4f057a0c2ca0a845f25ce0d2c0f582a30046007c281939b0f1a0db40258b7b16c22eb45e28a8b01ba2064623806281bb06942a493f30b062f3a031c7bb0cb221ac44b92fb087e) (ReplayFast.packedGroup 6 0x4b9c97c4d3381260a7a692c1071a3f1c042894d118112147c68094d516c110ee1ce843b129533b619b8b6899b706a49144ccf8fba4f2a662c1051c5132560b7868a98e71c348f347758c461dd25c6c24512712e1e1b982bf299e543ca59483d907a213415c4b71888633825b5c5fb0dd12d2e3818bcc932b4b146a447bf8de6148c6f0477d86fe1b043be441782520de40a8428b8b8e175c374420d95c20ad451b41e9a69a1b8a051c0a31929064e27592f28147380c0518ced04fa00cc0f488f5073e0e8c1068945104e20bc967880919623494ac495711b61028e63984990146356464a8e031a760a0469288f5052232fc96788f304b6064cab08dfc83d3380c64a81e919da17c41cf80a31ab205141ca81930722096c3b2865511fa20c46c7894483d30e7c0518d59028a0e441408c951a4a333c2f28dfc83270e7c1d186350c663494ac48db08147028c6628193028e32520c9c19306da1efc3db8793082e028c662836d073e0e8c64a8e03006209fc58281e919da0a2c98a9589105e36c4404957083d331cc24c81e90c0f13acab3441783d2028c66282e51a3e35020c9c0a3198a0db41cf818b032632540b18147058729ccaea8a7e83d338240518cc505fe028c662836d0316064caaa8c94814731cc24c803f03d233b4051839f0742532c6a082c31c120b9c1b687bf0f6e37dc3c8877117010b0e639849903d2181c67641e9873e0e84a658d4118e612640f482c31bee10ac7018c951b6217c40198416858731cc24c81e909e217ec1cf83a12996350417187bf0f6e062c0c985490b6a265416187731c0526561b687bf0f6e1e4a161c5490dd22e1c5c786a30a96150c5c641e99c1217d41cf83a12996350434c82e306da1efc3db83a31c061e3c64a876f16e200cc62e8cdb132a2dac5a582c3104e20c40f48d249a1713546874a498522292266dcd0b05c64b3c4139314999f09ac47a839f072a1d946dc88f3259e32c61488cbe98e731cc1fe8dfc882f019c13f863305c64c54a008827105e4b444048417010214b41bc8cd71a66378a644c59b28cd319624e92988d231f943484c5d8bea55ba3bac52b0fb211ac99c46bd8d7a192c3ba4c4b8b8a174437442518cba555a096c373025908e6128806b04712936381873a90cf17c44334a3f92fa144c0d080cd2a4126060b0828c9143524c000463b8bd218ea437c4b7099e3ee2433c03304fa386a42ac1c3147d0d3e13e834e902332b446f88ee8fd70e8c3f2866b0f951fa63f0833f0e7519ee9d5868a8a13228488a909f04ca3e7a0f7c7eb03dd126662584991a22360c6df8cbf259e23cc31a850904b61fa224ccc8910221424644959f04b61264632807c893319ec4008833093119ee47a87c90f6e0e8433d82a90556079c5ce95c7143d19ee644867b102302a462e480f8062051c04047e9aac235f23bbc5f118b2251233dcc8907460e7cac48d650a12096c6c1867b19b62514019869d9a8a20ba33dc3a3073e56246b28d83191218cc284825b0502353c34e8d3918ca19ec99a8d89101623f4453469d873e0e84ab48d1f199e35bc6c48981196119ee1d1839f2b1235946c18c892b3e0eac284825b11ea06e462e8c65008e4cd440092d10fd2352406280c10a5a35bc66b8cb08a13360c28486811af914266c18c8904ee1f243db868b1639126647a8c5d149235f21a7c34f2086480c2629264869f407c26884bb23f50c4ea35955a83a317d40e8850886231f4c8f041818dba27920bbc697093104b619a82bf0dea1d1c3e786c102ee215448b8927149a0c0c6e887250ef21ddc01b84cd0bca06044378cf106a20d3c0be812d0c6a099c433867b01c64c7440841818d821d1c3e782bf066a05dc49387770ef21bd448b87250bca21545268dd1099a0c0c06c886306220c4ca59860b01f2060407d88670cb219ec317852b1f1606dc01b8bcf17d226dc5ec868b0f624d5ca6f848717c21a742aa88e1101e038a7c5c1b3023105de42f886b02ed3e1e46f809f19c13e16380850e9ef71b7c36b85e09c8b0e8c33987ca9c5b38c472282eb1c593db62b994b09ec7041c7b0c1ab02313d5622e8e1e9e931ec49ab4f43872a106c7074f1582821d841b34ee191e6367a20fc41f266539e60d9952c9ccf15e45fb457b8fbe15ea70fc5790b65386eabc93149c1f0504a144e0d8ae614fa703c7590eba1782700c25b1a7537ae01f84e70781377626a8df88ac336940a488911196158263ecda5008b011444a4c7598ea37fc2008c7c918f10444638daa98eb0ffc2018c7497531f845d44dd9889e32626dece210d924c526d2c5950b2236926d7c4e3271d36ae2c8858f1b5d2cae2c885930d2e124a2afc5910b261a5c25f855f1656124a2afc5910b1e1db425f855e91bb16442c984c30d2e36ac46e4daf8eda157a6d5d3c9092510462ca85910c6610426d2c067082536860a485609b2b104c463d2d1118d27562c489d49a9318cc20b4d3b80824b3269bc7110d7e1b9493d4d358daa1b6c3364d3187421c0c3e54ce180ae33822d9c1b30b653456380873499ff4a2c1044cfba222444c1f88e9a99d73e6c7d183e31f79338630c83d8984b305c1f68c24999b1c2428a4c8fa8c60b52643c5f52a91318635f92f08d571aac35387ca8d2311f43484c478d421a7c3e54c1b8bfa1ba25f2c75706d52f5e3e985570d92)) (q (ReplayFast.packedGroup 6 0xe3445b40fb81620074a1a89cc8163129494a84a5130e253c043801d139a0e744a183a5075e0ec41d983b50cf21f742838171135217742a485890ae615f44af89b1137206940958591087210bc23a89a3251647ec46b88d311b2236c44b87f9101a110421f80f9078e0f241e2840f081a26bc2cd92c70a2e266437687b90f82169407d89c50fae23a46bd87490a622684058807b00f225d4006838b11fa209414686530c421b0c1dc81c70bf102c61d783b501620f947cc4171803a4acc4e6401d8a0210ec0b889b9003a257c2a4854d0e7d14061d783b3253110e622e847108ce26f421c89a2887705c44dc87d30a0a253c0d485a911a614044d4851902e226e44a781a9094a261c3e9858f0fd20e741d783b3076a141c21788e508ea1bb48c589a3087627140b992708a33141425292948a0b05c44dc87d30b1e1fa42528987073a0ebc1d983b529fa26f432f808d085e11dc4d1928b0b46370c46988e9112e462c68092868a0300744af85850bb910ee28c897c88730ec41d9919082e30074031895e803b0ebc1d985a7137200740d2894f08fe10ba00ec171087227143e787e90a0e12944c3839d2316169c4dc843b11d621b467882bd11da04a404683b3076a208407c88c1135e03fc4cc85011362159c29f87b9283e0cbc19e801c8a0312944c3839d087227148c587cf0fd2141c2d389b9087623b40b88129011a208444e88c1135e23a443c8347028a1d941d885550a66140442385050af2489244ec5a7137223044d7817106f210e44e283b1076616dc23989b108a6155486587b302f226a221dc5910b2a26c42db89a282e305c48cd89ae82e310ec0b8889d087227143e78507094a261c1ce87e923160ed41d989a11c1e26c42c888e7116a281a21dc89d0fd20ed41d989a11c1e26c42aa812b087227143e7918b094a261c1ce85070b2223a443c8533280a227c47685a71372023441088c1135e40ec21d8f551351230607c929e913b0ecc25289870b4e26e41d889a3256e11cc4de921b055a253a3f4c3b3076a1d1c8d345a78a0e10e44e287cf231612944c3839d07660ed42c781a70ab64a2c2d388d311b623a4a9e91a68a0f12944c383b10766196432f8663137a46144d14439811a22744dc87d30ab610e44d88745251604ac8f089af034e163c2528987073a169c97788d301fe22f44cc85330e062f34283801d11ca1fa432f89bc811b12944c383b10766021c046894f134611dc90d4439918222744dc83b107660ed4707856d0a7e52e43dd819108b6268c4d083790ab605143b283b10766264c1ca8f83236210e48dc48c1913a26e40d387d307660ed44d488c11c1e268409483790e8e4992460c9a9113a26e41da89b124e2156c0d387d30a32154ca3d85a6913b12944c383b107664afc4de91e1135e467c4d48b1313624a4c2a9894f118211fc44e921b1412268a589c567297206145895293894a4a4a95fc47d0b714ade1d883b30cd211e422952b38b061772954c3af07664a9e2c48432894b508c252529f87620ed4288529988ba10ba948c7af0a7d386e1bc8e1a858b33a47c182c4a51f0904144518b87620ed437a86f313324b1c4d745a59a621c044cc89af0a3203fc99f85a48e7f462c4d8473d8e7e151a252c4a50e7a4a3a4bec97d135d4a3e4dc928b075e0ec4563528b876a14ac28f9287938a49c669289aea3f7152467485a5139a14942c189a88e7b1f9439e519f8366544a252c94f233e12944de83af076610cc2b3857f0afa15e44d8895f139a26a4095874523f61f44932c9932453037c3648576a33f467c910c3af076610ba8cfd19f090947ee1bf8992a3cf06cc58951e18e0225f23bdc3790ef512960d284a512bd38361d983b50eaa38328cfc675233d469e4d087451c1e26c23cec3c525c2147c3ce519f87620ecc04f845aa33b498c8ff84c324ed466e1d883b52333041c28851918cd2114a8c5c1372971461623a84528f2f027c3cb507385fa41ca8aec50325ce034496e512d8b8a174433d4b338252069c3eb85211666235c46988d5123621ac99592fb029e0b7c17694f8a1971d142a987cf0d7e22f4865511586825222888d2b5296d44360d594f29a4f06ac693510788ea338286ed0dd15ee14a457450dd8a56149457550cda32242dc17791c6a193338485cc4750d1931a66348164a13f1f849e550778d06029a836c755030212ba831c013002205640a1505b9a4a4b9c9dc505988ee3382445c88b0811414e46d9510a08709041ca828ca0735624219501f87124f1a6a5c4491a953f9e09e94f69b971f64311852b1b953f660d3854f22413f5e29586291b950d7e320835f04b13ee6562894b15a53b867708b7c9f2b1a8c3744f8ba08a3f5c1758ff09dc3287415a8ac88d631ebc3584e1b8fa6156c7f34e098b8e565a572cae508ce2bd2701c57325b937f635184ae9bef1b5436d85e09bc710741ee4dbf9b7e2b7a6f0c1ab1512046a6dfcbef056a28d26d8c2b515a92ece1bf8bb29b1f4a3c83b4af18a4e14645784d89872a0a226c1c28103c530ee3c58c1a847b098c14886351876001c11e4d7d84ea4c326b7c0ad028e000227dc58309f508fe31a823f259e3b826b2d01d09a6483a6accb5305562f426a7cb53055228aa5c6c5d7171923de47b8b5b055228ca6a2c66b003535063d8957e8feb1fd496488529a73) (q (ReplayFast.packedGroup 6 0x2fea6d8c00328c536a600194f29b4f000c9c3497d800625f23afc0030ebd2bc600192da8d27000c34940c78006031a3e5c0030f95068600181a095d72bc45754c858f9e32126bdc1ab1816046a6b5c2a91459355e0018a8907b134fe33f930e95c711c45714d3582563f62697c23326892bc65788af694f32de45bd854d17011a2696888a30d1129de53c855b0a9a29da643c033190d05de6a4800902ed15ae2fa82eb0ad534ae31a907e9a430bf413d81cd105a20ac47f93051a171b442e088a699cf052465ec0a913d527be4fb89ef0a9a27c20cdc3d70c35000e0cd8002982b148c60a4b27965e15345934b3b8aae152c59d4b07a79a2c1a655ca79171d324e3e0953898db149c9d14c5d8afe547a347c9830d1d31664c789cc98a73f741808ff49807237c656483d8bfe5172085c83d021614425c5d1931c1d29e653c855517152f4e3f28178979b07140e0833d27512e3620a92c526212cce3aa8dfa8eeb0cd43ba4973a07e4a1480d494783564ff40789394887736e49629572854b174c152843b128d0a9615782a512e52cc61f08fa496270bdc5bf4a8980aa314a52bc9bd02c9294e039864304a9027604e8024941306a4aeb469d88d23fb210ec26f015200b434e821c907b143c656870505ad0986130883d197d281e3e087b30e6928062b285b5030e537a4f1c2811a7518463088a00915b1ca426e88ad1231007600e8de093a300746fb49cf803a44b24e6c01d2975272600e8b8c938b00747bd49c1803a381a33dc01d0cf526f600e9472937700745e949b9803a2a224dac01d285926c600e8d34890700742414581803a16024d7c01d28e919b600e866c93530074a9a49a3803a34ba4d0c01d2a41267600e8d2a93330074a224997803a53824c9c01d14a5263e00e9368930f0074a574937803a24da4c1c01d275524e600e893892fb007499d416d803a05b24bdc01d2645042600e810892f3007495c4977803a4aea012c01d0049178600e85e092eb188ca97496f8eda194a1d4c297050e0ea24b3c5c11245257e1608da70ed1203634c880c92bb4b741ca49598d92155c3bc45a9834e16a23f4c4cb0fd10cde37a833692ab0e2ca2a47bf8faa1efa2eec7552875012e0d9804a8163147c2ee403b807602c23f5c03318b918ee2f98d0a8bef17dc31d45978b2e1faa2edc13b0bb51bf637e8a5692a731d465e495198ea35aa4a7cc7518d9253663a8dd4928731d46e7493d98ea34fa48fcc751a4123de63a8ce691d731d464948e998ea376a473cc751b51230663a8dc8916f31d46ef484798ea37323e3c01d051e0abc9dd4659834e44822ecc1a921b505fe291817e84bf155497f404b8096097a1bbc1c50bb105ce28f81728507134c3e34269850625cc1348377050625cc1b7898e86ef07140e18377275a267221dc2af054a25321bbc1c306ee211c0df81c10cb20ddc42381bf038610eca18906088770a4415743779392211c12d81c503860e041bb843b12b9227663a8d56908f0a0c4b94571826e15c49fe4659a1a2414413390e0855f260c0e081c31b0e0aba257c10714450abe4c18659095e0abc44e8484855f211c4b389832a761f041578997130654ec0e081c3262e22dc4dd81c50f760a640c8836b133a56b44c7833106861dd44e048b7895e26d244ec1c103864c5a423c9830382070c98b884690ab2f941c84847930619649b38855113a211c4ac846713a122760df81c120a921564c19367095e278c15a8954908f12bc4c1865910aa211c4aa4855895e260c32c847108d2273a16fd07120fa0b7c7e9484788ca25421bbc97313920ddc4ce4659813e19d442a44af930654ec0e081c3053206243d985b513064d9ca9d81c1296e070c14c808503121f0415788470cb2177c01081bf0baa070c2b38e170ba612bc087894712de25e44bb897b0a36247a423c7b3294509a60df81c304d120962e685df0dd11fde3eb807e8923098c248451d8a3a1fda410c525158d161e2c38eb70d363c6a406c2eb190d1fc63f883ef080248723f8cf0b07ce3bda3f4c4cf097247da3c8c4cb099212d48fe474986f22e0239fcf8d2382052480546c3834e0694518445387b6114a05cc8f70171197e5e88db1145517e62fc8ecf07e246aa2fcc3e507c63b722eec663166116a62ac93f28b4f1f8439a45a58f761e422cdc3fd222d14ce3eb85a28a6306ac0b145198fca442219bc629066e2a7228bc5830865141e3ef89528a0b1f74280cd450d1513fe1b8854f166505ce3318172897712ec8fb44a5896a405a24dc1ab272a058a240c1e108830d0c08e443f89fe49ba21dc13506c510e62c985910935106600688950831103e2fb8c02881b20041e4d2d118b50f1e8ff922507c649ca1dac02d0be231640e743b3866204721d8c0a9075f019c03e83a590061fc403042a784b64b020b8c4f90f1613d207dc4ef086503e619e82d6816317dc0e7408d8f721e3a00ec4a5074a0ebc1d883b51286261c1ce801d139a02c407d89b90b1e4a2c910845d0766257c0d382a704b6023428384771c1a05c424089a3136226f42a787d9229632ac0b9893d1b86234c1e389af01f2225c28b843f0dda1c0420688e9138a1d24298887f0c4647e42f7907e854f25d42528987244202c424082a713790ece00e92a9139905c600e89cd1c1a26c40588123025604bc4af89a10b12) (ReplayFast.packedGroup 6 0x9be1ae93cb0fba1ec4136825b04de04141cb839306ae30946e4426f83b20d749e587e10fba19ac14782af04da096c137829f0312065c04d8397068a3832137c1d904b645cc0ef92b504de277e5c489df158d195e790920307fa49e21aec25b03b22c2c0498ab904da0d7412d839084df096c13782772102077c68c8a5b0cad34163ed8d309913076c0ee800f23350d760d8809307460d746c981a0984b0a541974be79b4e081a4ffc1a7034a27fa5c4cf971f3a0fc471b410ba326042a598c4d7054509d615184db273d07660ec8ccf03b209d49f39317009e025c14782af04da096c1cb89991f3208ac8b6470999121c242f049578dea0cd44ab4abd9f163fd49c890c293bf0fe4598427583b2333c13a492b87fa0fc48ef91e9097e478a13ac27503b20a3c157826d04b64f2c1cb83930356092c1ae8d0913320474136825b072e0a3c15781d9279606ac68489990456504496f486f835228243d0892a903715445f0454baa1238f213ac1d9199e08d4117829503ea07641d1826d04b60e5c1c9835706ba09d41a181ab10d2445ca4b93cb0fca341437292ab184a2e22225c54b0aae2f9a0ecc25b22e607644378abd051e0abc136881b293608cc0fb81f50896277c14e87bb005e281c4c78d990d4a33224efcf99012e0a3c15789988897277c12d8d3b0895098e2cd8263210121be12d91731a7607641d1826d07220e5c3ab881b293608cc0fb8d9927ee0a744ef819106d6112c3ed826701963e62225c25b007221bc2254d99851e0abc024866f12db2744503481b84b645cc0ec822b22d20a6a182c9c10609112e40d82771b3107668b9826d04b634ec0ec844b071a4dcc953444b8896096c13683930466092c22581d9051e0abc0fa89990239112e0ec81ab04b645cc14782af04560d0c024829f032e026c4dc811883b3508c8b9844b046645cca11844b04b609b41c8824d06ae0e5c4ef828f055e0e8c0fb81f3052e25b401e81d9225a178401c886f23ee3dba4b6c1f322e6508c225825b13be4b042fe87390072409c437c33512d9112e12d822b0686012414f8189032e112c01e8118889708ac12d834300920a7c04d8197031200e413683910496277c69d828f055e4b044e685fd0232265c06684f308961b1c13b8fa110de3f027b7cf6f205144ce990857308693dbe8d982ed226609dc7b751f78f0e311a8f0c7890f95409e81491e104ee409a8f0cf7f0e323e028d9cf3304ee400a813d501232d405630883d887cb405480e8e6107ca409a80ad01507fa0f8c72a50159ca60fc480a517f9d8246341f8917e8e0f1c2c38385e0a3470a3c15786730cde271441d51738cae346420292aaa2db4f94670825c84e3374c1389080a2d30d0c02451218e5e1cc43e55117851e0abc14a824b22413e7e73b90bf07fa426a71cc40507da38e24b6ca1f05662e7249ac0d70f8d09d614782af0746044c08a89b903420d741c8426d84b609b469d893504ea09cc4b64935926a46ca536ca6d1f2125b67cf896d1f8d3b46a9c8d9c9d3b01ac0504cfba2d20fe48b6471ba2e61c6c8ec871d23991c6e38d872123a11f263db87c90d152a8655080e68b3733ec768859b1d393b461f183e51d4524d67688277126a3e42768d11723ad17e62fc8ed123453e6e7de93b71f35206e40d8f80a2e745cc8b7871922d946e6216868ca3673b7c13b8e34a34f469c7c651ad940e54e28d3c0ad01523b528cdc5c5040d46461798b7ea3171f6c3c751858f721ebc39a4fd3a0aa3f4a768d1b307fa3b42434c1ab10d13fde8b983011fed0b4616885e0a26303a40b3512d937625f2890c9791b91446696584b08d6b311c2f0426d84da1ad288bc3fd2359443618c957ca21311b45bd509785f2425a870cda7041126f64de81a0a1b7032c0124f958bf613947ca50d1a6de563a865c97b0f1942a64bc930aa133175c16a4def9bde2c12835c43100e60a1a832c5cf04b141869c185232a4d415617a82f9216d072eab581caa0a31dcc3b89260a0930aa45a4503d850e0d74146501ba64e25ba24ad2d11146352400484949f4f00cc84c8f6580664cd2087c701021d1dde13e86330eed2e265c48b7e9e9718cc8354db1a1624954175915284cf36c416b42659e96099c7d382652231099e133827d1ec918fe31f8424a02f0aa45aa48e3a6364c422e1d2e727f256d20bbc5ed0c660eac297869711c6170c44787f302ed2e26295852317113fd67c5830105d2457a7f7cff505ea0b747f74ff59ffa0ba48984f4b9e9642a413590649fdb04f409c80249fbb147c5bb4fd9805255621a6c34d19d13e660c4942e9ef70e8408281a09987330c1b24a4d8fc629327aac7d70352017c7eb4e45820e0072706c9b9022d381e0d880930341107e24e841e9bf7092c09e944d053915a61ab92e68a771f7c2b485b4888b143429c853b0f96000c2224df78fbe15f42da4de18aba32126efc1b3020e046a6edc7c705413756029804f03411abe06a86af25b10a8e1518dd5207a135480b4dd5897a12fc81042a3854641226e7c06f034137362f881cc95134abc564400380062a22308c0030c21323e0018c8e9b93000c886401d8006007211cc003047128fe0018a3e9b87000c72249b9800626e2355c0030d55311e0018c46950f000c5434cff800633fa698c0031a6132d60018cb49673000c59c4bfb8006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cca5f3cd3117cd0e061c08b808c831b6c4be463d8c8218f48904503a366140a541ca8328ca29ba8bad17522f20f848c1517587da0fe48ba51c18c5247fc5f75111a3fe2b720ccc1990e1136661d08d989f5f47047d78147205d41be88894f0a0833eec0a3903e9eab41bc5464de3848a3d52592c773029a2c926acc70b0e1a378c3834ae5a402410426d927a95c70ad45184a999ab22b52399c7b90f5e1cca4fec9fd2b11127e24f85e093fb3c5499049f394a6385a25ec4bd24cd119e54c89f308ce2aaa34ec9fd15ca27f434e8ae2a437263c14f5203a9c6268a8ffc6270c462b7a837ca5d055629ba7aac1ff0bc1381e856914d05d240aa0c3c853259255ca0b1c18702c500162cf80049a7f179469f4dcb8aba4d224acc7d312b11d463a88dca937306ac4dc437d86fa41ba64ac46d1ea925d63ea8974939b54ec4e64c7f805e32524e4c5c71391267601a8c7e927300bcab0475da3fa2672356d1fd12710aee01782ba857300bc15c45a1807a16821adc6ad06b509de3ea8276883f1d7420f4dfb812e37ea3acc3a31c0d176e3ac85daa3fb4d9c15251fb86ae172414085c727d2095a601c1e5180547de2c994aa88330eac20c41ef837207ba69bc4b31a6d3f5e3eb8fd6a0db1f54a83500586fe48a26e5c7b920d935be2358dca84e709cc6b746bd8faa1af23bec7cf0ef92f5e1b98bd6948b06ac52249af838a26ba0b7c02f02dd0b4617d82fd200904e609c82d08957509415284aa9a9f353c56a51e38ada10d282ac6a520a9466e8cd8beca3c32b5c1e28ad2a3bf2d5435d8b5ca3b7256c3e98bf282130cac9ef810898ab09a44cc8530864f31540e08326a39b0a1c8d98258951f50fc54745a18b42328a598c4c1166247f28d9c28706ae0a328cdcb7b06fe2a2a542cbd506fe2a12575caeb17d926d69ef89b482e30e2c9738170a2e70a04ade436b848e0daa168c26905a20da28b6c0d10341308699a946b2621305660a8c208017007c09e800a9d7345bc1138eb8959b2b7c5668acf15c204b45644491808e182c248516985220982609cc13201a423c174913895972b2c57c837f14c144b6370898285a3092416883668e931d245b64bb3abaa2eca88bc9770a2512ae4c184aa939f1f744e7868b0cca274441d50c180de096213ad39f04ea4ed415150b58d4a0432384c7090f95428e3f089cea0df41bc59050598fba1e4a82ac6a301ad40a619c8b1e86b70d6c16a4c6d9baa081259fc7d70d8e4f74636407f80fe2c3a596cb2d0a4a14a459f502787d23bf276cced9239a100c8df4ff5ab4a4c3a42ac855072d369e0f28203180723d46d34b2d965a14ac5944aed980631ca2a8c551166d297e5768a5e9fa7063c03a810897430df4539437586ea29ca1b2c3690272099c1b240b197962e845ef80b116bd332616b8cc894c715642ab8a629f2f156c1884219843214ac8ed44a7894e4b727c5c39f03412a269578a889edf09a44e8878e9e9b015408383dc84f33ecc85a827923893bee7a6827b1f1939a68608e69245e100c77d4e6987d20fac79542cf859e428c85883ef1ce90b3e167840107ce39ca69cc03f078213b42184ced8fc21ccc3e287e10e662ea43dc8a8695132a246768b7e887b179c21e437d86f60df45484cc3868608d2634cfd320aa0bdc81a4c558e0e0caa620c707283d2fee031839697cb1f5c9d39510954f15d46934a5b826a0e4a28ec50d0f9512ae32285e084ef1f5c3e78c40800b00142ad854d154d06663e281990a2907663dc81d884db26ec39942638ab657020ecc6450e0d06b63b08e6880931ee4322402f84b606b452d82a50d1a07643ee868b005e012433486670cca274451e842d04c645ca0ecc1ad14b60a9412d917303b21f844e7868b005e19a469d8263a582003c1ec827683b345cc0d6868d14b60764136825b241212ac11983931a76147488382628a3b096c69d81d904da0d5c5f282768957296c0ec81ad04b6012434592090f5e45cc346826d072634ec28e8cc304c611d419e84aa8a3b096c8b98d3b035a076434687c917f609dc136825b072e06ac23a83d70a3a3d8a5f2d57d25f2525a575cb7b0d822faa52dd425035906760c5819d016525c62e28cfe8a3b51740aa8a5a856334e49754271988e4d0a050c01f0141097662386e70b8a1c3a11cc51d15d5077e6ea8200835b096c0ef8d3b035a07644b882b083bf06b40ec8c55016e0ac413b81df20b208ca0efc33d056106b612d81ad1a76076462a8d470562096c117957d04ba077ca1041ad83b23154158826d04b609c40d682770472351c05b847709562f941c88ab90b12326495e858d8b8a5172255c58d2582003c00984ab07b116362e285c90b1a0f6211cc25b04da315405b8a5304720e441cf875717f610cc23b878920292fee007801728fa4b020d6c1d9056209c40ec8c5504da096c1cb8393073e09dc6a380b7157211240d68d570b8a517496080130c2a17446c98bfb07ae31a42894277a10209dc4ef427183b208bcabe82709c1b369c67f4377807a0dda309d59105ad08e66c98ab9035a0e340ce823884df1e0c8f041dfab36062498985cf19fd0766309826f262e09bc9f281d904b633840ef461384de076412d8b0b27ee361c30981dfa2da077c1314d998e0e1f2a612c3a305360a740278be69713265c08c4a5b8b8a355a1aec00307ad) (ReplayFast.packedGroup 6 0x3b62547ca8f16fd19c61ff84011db901d6099807488ab4b5422a867107b54ae68df91c30e32471a94ed25b0e32495a3a4d2b50f2e1d2294bc0990cda4b5279bd29700491cfe79b873ea4c708345f844c7a07e49dc2639262a27344e494e8058934f269c791507b83ea41ea4d1c1f513454ade670845720e54ace4d18208a143493c92a84bf248d0d661ac8394906b004c96c85d1106917de5af94651795048685085f702414abe04c8458a557401c18091aea5530e7c16951418486455a2ced01d05d245021aec59d06b94a9e4ed957ca4d755d451b49dba7ca276a523ca470136027c1eb52698d5a506c8ab521d99c217e2905c1f513713d7e79282152201276e4ed8ce10b8a3d7a8fccef105d63aa25c5c1890b6924d65c582d48947128c49a4f378296053479b44c39e46130c78951f19ece4e0c2938a9ea3d305240a6900e94c7298c52f4ff19fe2474482282e522bd128e35684a322af1f1c14c507b852e268a540ca8106e25742621d07b18853a5e10b82271d2d44e6134915714893fc67f882ff05da44e27f8cff105ce40325c4c7d70e4d1aae0d98b8881434b8c65a80a101ed1476355851c9e77397c0548f3a89c32e5c27091eea26f1f8c13650c1835e05a49ba90c0867f08bc19f957ca1c30c64ac94cdf99be1b9a839d49725d655f2772c22f067a55f26d7c22f067a43824d2d36b134a083415a954693b74f9467086ad13b60a62622c1f3045d24d614c8191032e24d206ec29b0d5a0a643e087bb0f8e032c06e4bb38f8e0a72442d3570f8a1c221fac9a128410fce1fa83f309ea0fe42028ee489eb0fcc8f883fb1e190b0e27a8bb305851d2646f8201110a013c22d44f58e920b0a13bd2a5232613d204ec2770fa61f646224099813202722d2c7b30b4927b62c0811888cb11944f649ab93560d1263dcc15168614a4617c51b185d126624c80a307f60fe463d4aff8bb60b4a29cd073226d0fce20083f307fe3bb20aec15d02ae068228ecdaf0a72147457f51a980ea25da8cec1471f8542862fb90a095ff1aac9c04afd9db646a41fe91d295d32bfc57e4ab195622ba225bc4bd096d2ba68fc84bf241d286e9409207098649a23d6c7ad1dce12fc778479194362f5225ec791097a13548f444bd8f2212f49024a5f94be2ba23f4cd2525d60d12384c1070a261ec438444b7a33a1fa490584b724d5150609b85409037206c5f647098f721f04384515782d204cc4cc508fa5620b5c080811880e3034c0384a81955e0dcc5405073a43a455a4f8c9f1211e0b9c839508fa2be0b8c86149f1a3a244e4175908e88d3119c4f88469152d47d63dc87c10f8a1c22068c0d105ad30565a18c14a3d312fc8fa4ca3a1223f3c0a48f4691df23bc55a496b8b8a173c2e88ca3188120164b5880523d20fc490749c1953601ec52045479382151a94fc9ad27352fceae48bf294c3157453045978466165a94cc0a9174d4a565bd8b8114e62dcc1a68b48a50f1f5c3914d57800606846ab809900494a1600181a100d600928d3d1a7015a02bc71a52118e0e24ea6f3cde70ca5373e0358dce9b9b194c9938dcc9f371c0439d4e379f36484472083f91c6d48461fd84051f39224e449930ea213442450e51438dfe450a4b6d425054a1994333896c99f733ec8b74e959d2a0a4475252019cba136c79151efa8b227aa8bed4b7264145e605491689ac300d46b0516b8c6a35827e9c1971fa544be0b5945f0f2941ee2aa8c3698db063c0c880588b2f165ca95868d20f644bca4b8ac68b2f26b4a95907b03ca23d49a385972a5656a4346907b225e08622cbc7e50366165c636512fa20e531a83dd52b2b5224ec5448e7f9cfe4bf280dc6d90dc2178273fce7f22f2101475d4e7f87f20fec7644e6b8cd6480a170ce7f05ee0b847354e7f9d6e0b7473f4ef5a25e41ec175917c9dc709242f04c718cd627324fcc02d0a3317c480d81ce854727e4151847d0a320a8a636cc0318d90cb6670832c95df00fc65a4ab7880a3b8a151c2a313f3219458542a3a17254acad49425205231c408e8d8d05463384a638253255627e455b8fa301523bd207dc4f101f52b9e5738aef0a362ba2573c51f0a4a2b9a814c189272531c608e8d8d043523be8148b04865b23bc1ea8c710c2a0cb2369c6750da5450e38083da87eb47bc8a18f1f07ea3ba28a1c40307ee480289fd27925ee3c8284dce7707e24292369c09f054112ae21184aa8d9b34e4217436186c2050a2dec6d30b7a1b3283cc2fd22d538a615e92f88c2f1554525450fa5d64ad428785110c2e38a27fbcec70eda3b2a7e5cff720f12a16a9291931e2925ce5428b748977406484d82e9227d129694284bb099a129225dd285097625ca1a5c34b23ad3e868aa82e921653de679e82e91eed084610881cc9ee73dcc1758fa09ea7484417591429df73f2c7bc8f5284f309e477d827d04fe4232899d133085d058e0c7816282bf057c0ac81a083b31f040ec51c18b8a4f428b6c0cf22d92cc6333861a85472c2c96f920884eb09d415184d9166146069438ac8a22347048885175a2ea4602821d043050d4a4e3bf8755251718fc2194f8ba8a61a94068c0d1019e3e2c16a528796fa0aac5a447358fb61cd2938c2eb22a94996143828d07165622914c6a50dd1337e66f8c4693e7096c4f952218c7e31bc698521d85ce0bf483851ff8f02)) (q (ReplayFast.packedGroup 6 0x256297843a812745cc1cb40918a1a1854353870e810b0674042408f82aa1a4a042c3cd010a211407480ef157202147f794250322023c0488093012a40a44d08c550b9a177ca5488250dce47fc89043cd810a211407480ef079a021455c83f5012a175464c43cd879a021442280e901de0fd40e081bf038a1c5483e8962879b021442280e901de0f32246c357257511fe25a84cb24990f3685186d286ef1e84392426d8c0209b21aec5f1079a2512042c0b7033a021218ac73919061ba2042c08510c902ce2fd87310c7a1ad2042c08501664d147f794252842023c0488093012a504c01f8ab32a8632842e28c9920fa4602128c61107b508061fd83f91cf506c637e908e810b06c404280b306290666639951907b9021623f9421108a151c0d88903016611740428191011e0254143828d06be3fbc9718113284a06649d882010e2a0d7451183c3202a1f6c54c8f55091a069c2ac8ad315c2094456e435d9fde06c4a12835d06ee2b520cccfef25c6044c0d8834503320d744ec4547836202cc7f78845266e4af42e28095193211fc0d88fef1206509454c942506ef2084246432989723b9a0ccd2eb0ad22bb2059c0b31fde559c0d889030652351c42289712a8502ce0d8890308fe11dc0cc81b112060d0c7f7837701663b940178b2d158d02ce0d880b3282609a401e945d134217140668c9923323ab21bbc1b10166504c048808f1a8e09a4481834306523fbc144828d03ae07541bb89a113fa033421985470b164dfc12c85cf193246644ec419983320e5c5a383291a8e1d643c48787086627cc5298855217a464c25b419988fe0d0c0d894252842240c047809103320a1c1af85d30fce36ba2e9c28706be0d0c5ca90df1b5d0666a1094130122023c6a385d30362240c23f847706860ca47f781d703aa0a048518377019a06641ca91730ec218fa0ccc47f08ee3fbca128cdf0f06006c0cc47839b26351c7f781b10f6228fc84c89d883332ccc0cc928b0f19066621487830c8a40540cc89d9958e2d0c60a89d9185d151e1348f1520ca151a3accb47072e0e443ab83290362351c6c987591c1a08ba5a3c3290362351c0598d930eb2504c1bb945d168e21524b8c971045d437e3c487e6a1b746148c54b95a4ca10ca199cb7506662e525d8c3d707aa003c5d850cfa5a2019c6a4463f8c7e4cc2866c2c30bf143163118728968f171c9894b0d98c22d1c58650bd9fde2c52629cc5322ce433c174904ea13b09743e54cdf8bfa337a84dc333161d172e2e285ca8ec31d84a4e952499bf1e1c66f4fefa13642727d7cf2f05fe398a64ec5ed19390e061be83809d5b3ebc5634e259e2239d41758eac8a13291c772438187022c1216fcfef05bd09961328e2507c21422857d1751ba60bdc402509d908a03ac079909d214706fc1fa509d908a03ac07990a296232c441b88a669ce339c4202909ca147351c1fa81c3038a09a414388548da708bc0e083f48543525c15086d3276542660ce8d4706b9251e3b7908086df0dbc1ba43a18b0a251a037c3a11ef645b4037495daa4a257283ed07d2131426e07888449957179c6554e7d9d6a39f41758f2ea0fb41f484883ef210942664d39099202642fa84cce7305d63ac41f89146a12f4a0c175916286c3491485782eb229d01be0378360a12346947965085a14e48c41759148a0fb0fb42028e731d560bac77e5049a4f6404e175915a9f9f431494082eb22c13f368ac927705d642f27e5d1b32132473218ad425062939ce84d840507da39ca2b1c1490ac532ae38c86ca98670e5c8d9839494d314ac655446794d2119a618c105023118b62328c330a4630c43168c269f5f00bc59a40d7832e035c04c4ca3994628727cdd1af226a0bb48034f75945e28c42a68a3684c7098c98f4f5f83224f9a748cf5f044e085c74844a1803e128488b410b995a042a7b8c02f163d2e860f994b687030e045d04267a552099a7b7c02f16093d3e7918eb105d639da600cfc11eea0bac7a74af98b1e164c2ca8c0094c715b4a584a6194c6298457c4f3785522d726e1c9d11376370a775cc03041104e600f813904b1391e8098b7a9a6f3b7410a90de942f35ac50b435582520d52690c7211dd62dfa651d0491591087e10f82271c8d2ac614a8e9c94372ac450d418f831e1442621cc43194605241748f7098874244174913a987b0b2c79b4491842a1242556c76f155908f610b823c842317ac10844a7a3fa486a09dc13b094d02762cf809c97cb1f8c7cd4b3f89de4bca584c5d5214527268fe89c89567071486d47678f9e1d9a12ec7b104b91246340849082ef12fc0bb4aad8bda3482554c39b23ed29fe3b28d3694d7149c59f4a658fb63dba234c52b17c9119e5a08b370aaa29aa232cc3d155a2acc2a68aa8831f063c0cb91a886f7119c234847108ce119423441cb8066072a1b7c37b06de29fa07acb0d14ca156c58440ed81ea03b40124c3d9886156c2a78c3c8e7f1cfc7d7437596da0dd458242f1a9c607f43e089b485df0ab451242d185a20bbc17890971f9d0bc617982f11fbd0b467e582d1210a0bfc7e650798f6247d2809c1a914393bae77590cd05e60bdc8464721ab961c84ae64eeba19a41e483e47218e3a1c8492f4d73835235ca177c2f505de0bdc80947ad8f5a3baa28ec4e30a394af601e8cb4a57745b416946718ce2) (q (ReplayFast.packedGroup 6 0x20669d83cf008217fc934834704b61a147528e951c8608ec03280311082202450a80ad1e1e10b404081491e4d1a163428405224d1a161e780410bfe49a41a3802b1a76096c3428f5d129302a420190d121ea18e421390ea8d0b0a445248837107e08ec9a78fab084e1a347d980af0d0a286206dd04b1e56440c8958fc70056011c05481b9052201944f38a13129208ec06d94909d6f3bbc202920c94f71dc453d4abf957e038a756cf5f012502be05480af1f650c2e290830a8183134c01580c08c13182498d4e9d84fe18cc03388a728d6203a74bce970296051c7e24e979f2605248ea4e658d0238360548c209a6f34dc0a581491f2134de8ce91d290eb10d4219847526410c1618285e0870721d41c142839a6e0a0c26c84c124cd342e5af8ae1055228da64ec65f18e2353a3dec76f0bda342a368c6d10b823272368c5ed0da24f0c66c47999cc23acc1638f2c860f17e440282ff07c90c0e183830301b21ef21bbc79906ed35ce2f68c20954725ec3c940c181821a645514bc78eb234ea12ec7c104b9241e134890684af17c412b45df8bde4c42150c09f0541128600984a0860b177c182436b8fbe2f1a133c7c104cd04f609e836a9563013c558496b810a35ca40dc1ab22710cfe19f82348987070c9424365873e0d9212ec7c504b9117e22f84c28897112c40d45d58baa25aa182c5d106092c9613f8b249bc7070c6f14dc993a22d8a6dcc6dd16c52f1e3aa8bc69b5f06cca52478d935a509415287dd0f1a1b6433d4d818dca2bda1fac03f09ce4f4a1e6c3f507990fae6c0918307d63b226c0c3e908063af238bc7171b023f7c26090ba9b0312fc26c8fd495732ae457045118a26144430a83d89aab0c049074d47883610c269bc283098d0d76822835d20420fe48264cdf84fa103a1d8c02f07610d7666f8e6484af019c4a28f4b0c6609f412b855506b9337e7a0904d209e1a042f280a9005200bc610902d084e100c81a4cc98bde3fd2650c28f20e50f261e488f295ff10a43cb4935a32624d47078afe8a031f9428043058e0a0c120c4c1910312059263cc16b14cd266e3dd8c7918dd0016002899a8c2f156c30b4c8f89421ee43e0864520f12d965b28c1e99130d0c3724c17951a56344f540498092144a608c0851ece549c290938296d71f241d18b4b810a02e259dc08520c123d63e480b8845b23d40f2822c8aa32cec2a88b4096730e7c0c28191026a4af2324c5e103f707ec908410186861ce2005c00b020204720d8c4eb16d504060d5800b222a04040d8864882032ce40d5800b222a3d840808b4b02060d0c5eb8c4b040e1c5259cc00b12c60d0c0428b0b0e6604045a5800b068606ac88a8135073e1f8459c87148203002c4b18f610202504c1a181ab222a04d464481dd29021724298873310760e34664829f28fd2d2e0058963068600bc55a49638356407a035ce13182e101455e400b810a03a4077800b0686044c6e487c72412002c09a80f1071201ac32483670eb61ccc60d828c849f4c44033955c80d70d041a181ab211e172499b828c801701ac0d5813501de120c950873926be4d54005406b83560e7c09a80ef09062d2c078806b0496093c12394f51ef60a8c1c6873912c6312c67f4483810a0a942414b4b826a05845a5935f06ce4a9439c4b4b81de03a409a839f035602141528b4b1ef637543e380991d3a4d7c6084c55948e53c2617c08506862c2a60ac5c72a8508c611882a2933f3b341758ea6920f3fb49bb426384c6267a254c4a9271e4f3a133c7b1063a099a112d479120d088e75c822504463b725f3d35f056e2f9a5ebc0f1296a3d825cac111254d2d1e0a38a669687009c599c71910512cb621b8cd2962313b4ab34afba2ca3adc202915e95ef2bd47968ef107f23c8a57acaf507f60ff493d4af5a41e10149024ab994ba0dfc5644a119d2e2842550c7dd16152a663d889aa82db520c373816d0d46445a29acb6d0a6a2de23acc75914c3552c4ea408d8f620232199c33315a91d661c7875894bf0e3ca7389d527ae1d62529c6d50cf51ad62e585fd0d690a861508796947f173c2e3948321952886239932084af00ccabb82569437556ca358db8940312cc9be84b693fb079447a8a2119fd27cea5b848493b30e0438d49a18b9217146aa4971a3265494a6c4963a8be08c20b1c11302c524ae0b78ed08c83079447a81c10c81240e8f3878b0e7122fe0d98df690cb1a640608aa090ab1b943c0909c908b22fc9df482588e616e2410c6a306111eb63d687d915f51eb657a87d515ed1b3e2928bd6839b17d40e6882d11fe1b3caa0869722a11e265308a5e8f0750944fd45b58aca127450085b50f7246823b0c7cb063a323a12bc033039d09560e1897904ae09543e38dc8858f0bb416347598b1205aa387c3fb0e1d035e0c880d68e1f0f8477c46d38f5a24ac50d46a78d4e0fb42028efc86eb39cc1ba8e7a8693483493c83fb1e55084e10983488d63360469b46a7a4620fbc79646938196099a31fc5890f2918f63d886b08c27171ca2e45d383b20cba2e6c3ef080a485a2acc5591e7241022acd00d1f1e05248e54547a556421a27cc5c50b92184a21dd29d249d0fd61fa8403204d0fd691883eb1e590f36788925f07e2488a1bac3ef214d0dbe27b842d09f107be1b78b1106e906768e991cb080a3b6a026c04d03dd) (ReplayFast.packedGroup 6 0x28448fd8347058e3a0a073c009042e1b2c2f480fd0dae1a5401a802f0e2a082c35882130d023364ad7888711062204745880b11fe4c14312865314221dcc9eb8e911c9209cc2148e8c801303f436b86950d961c5410a935b0d623a4c01a802f0416336443e88871066205c40582ab14224f5ca9f8e612742004c4078001000e002415482b501ce358417285bf1d6607c41869452855733644409305110623fc443880b10fa20cc01a802f04161ef43688d7d114e0b9c73082b5055616fc759933700fa172400392b1061a07c210ac71501fa3a4c36b86950d96082c1098cd910fa4b3c05e8cb11d460a046c6948103ba076c2e391fb002256843cc40fd8dae1b2c34a8035005e1c541058227015208543848a1129021c1c140910321aa03f466c4707844e085405487071fc600bc35881472206228466c4709844e085438a86cb0d2a1b5c05487071fc600bc38486b122061b4617f876f0da11c2601a910319b221f444380bd1016563c99a90d521d20a049b9834706ae0b1c86c4707806a00bc10593d71b1a440c5088cd9110e220440593052b1e000499a90d521d20a043588d7d029a1a0c748842921e51b5e365871504161b5c11382150e0e3f8c9eb8a11099e43f2383c4d121f91b5e36587150dae1c1c73084d11e3d1c1e10593d71422133c78f46d78d961c5410582170dae39249eb8a11099e3a3a36bc4d11d1d1b2e38a820b0d96089c10a934521c91b2e38a820b0d96085c9a28e888d971c5410593451dd91a569ae8e4126ba085c71746258ede229c32985c10c4a1b2a349c27f114d1a160e18025048e4b0231cc9832a71181e11589a103c1129e0428b9689334b4459643a3a01e12648058f351ca240442f2802f0746401c01484271cca402224cc3ff20191226523926a847b4b3c419823c8747403c1fc900c827309a42f082590eb604e21cfc59701710dee3fe8a0c86c709049344291810a353a116c085153d08960428a3a833709041b181910449062e213845a814702141d188f50316066c04283a30686028c3e48aba8317066c04284990f6e062c3e283a316d60d0c05187c92706418429593572b063d9a0cdc085074623d4116849903361f241bd9567010a0e8c3db87c502f21cec7b3829127050dee1a1808507464e0c24c9567010a0e8c3db81791ece0a4629580a283374d1424c40db8dea2e22040c0850909001604080050db2559a002c081000a1b5cab340058c0e001406d82c3072a3b7c8eb8405239d036e11d8a44815f3c9c93f840524e902062ff80810bfe0f3cab384f1015e504c25340af8336559c2bd86dd09e2139404286071a761d6400285ff008206fc057946d0d1a0e7c144829101b656241bd801f252d02be0cd95670af613c404286071a7602bc3ac8787073e39a434685ff037e28ec218841d0bc2341c308439fa0663c3c92c8ce71f65066eab3845d010a02bc30386b30bfe0f3c0208d3b037e0cc427284f10dba12241cf86ad139231644c794b70502178400c946d03350e7e2ff878d1a761d642838c11073d122669d8d070bfe06fc38493570f8251b421382810c890e7e7b3938312d61f5c2d5885111ae549c48d92eb2bb502be00285ff079e34ec0df87b90f7602bc3c0897b0ea6186c1cf8d33016e559c1448d9308ee139412c851317310e7eab383cf015e1e0430384f10eaa34ec3ac89ad000a141c1cf8289086210f68be9588873f121414894b7182d02be2ff808189121b8a002d345010a02bc0028d3b010209041238249050217fc02081bf085a1a34ab385830af2137c34980ad06863042057c0050b0a559a056d079222d001669d8081050202b41cf808504820924002941d0879001669d8081050202b431c80052a5634ec0408281015a0e7c31c95250d0a02140578247268a01040df9117068618b434940af9e4e47540578fc48d273efc79080af239d1a1669d80810502518231cd46107e910f669d82810bfe06fcab384f1226e43042708b9724d6439c9c14005a68a0d0ca928d3b01020a04056839f010a090412485ff037e1f9c21e87b90f821c1c83c869306ce04d4002443d815a34ec0408281073e54940428241048e01040df91172ace001409a93fc800b10f423280050c5a442a21ec4e123a90e7e0208d3b14c21e54278818d16724dfa056c0851a760204120824705020e7c2ff8041037e02b43ab946d27161e4c3ca905922421f7c1c180db81b6445c6088f20870713943cd40db8522036a056cd3b01020a04148808501b602b2148ce9720223cfc0a6904681b705ac65e8fc7080a3efa057c0a923dd02b669d8081050205ac0428edf1cc63c9c71580ad1e323e547978faf14f502b672180311a7602041408edf1e56030c26080ad087a3cba056c5ff1a7602041408edf04820d1c12d81bf015a1cc427089730dae19ea056cd4d0dc63ad434a82e5070502060428d3b05120e241e780410bfe49a41a3825b01020fd458880af1e4e3a9474a8e431e32285406d80ad1e0a109c78740af879e01042ff9269015d08ee27886e481b718e49a792c918b502be1a38d3b04b602bc8818f5d21ae00a44a440af868e096c06d8fc71ed629241488837142a20fc057934f084e3eaa06dc0a9142a0a44895840521fd020669d828907120f3c02085ff24d20d1c12d80db0102398c7f48fe51e7e0a4452492c30475)))) (q (q (ReplayFast.packedGroup 6 0x211a022c03b116e23a402288c106d6250c3b6822112a2104c4a984e7077623dc2ca85911b56232c47c82c1123e278c3ca8bfd1a8e3072209c3bb11ee1db411089510b1e13642b188cb11f20b0448f841305fe34ec140889c8827136431d88e70eda163c2b188cb11f20b0448f80730c8623344888149006217b449288650b8224f4491869304b6553c44e43bb908e011446084cb1b56233c46588cd106223e448887eb058215ac44e891f0ad224f21b5c03b116e23a4423836b12a20fe44a6436b808a230421584df11ce0dac2ca8415112a20c44058045118200cc13e88c32ae2104c4a94045808a25441dd88e70abe10ac4a143bb808a25442ca841511221fcc59584b3150e0daeab388f6808b00d446e403b916e011401d836b006a17b41dd8883119636ac24e84291bf20fe4708449d8bda22346d985ed111a0fe46dd436b8076011445b84d506d61274213842d1b6e1db46d588cb119a23e448882c11a36136c6d98dbb0e3255b42de8d3d05fe15a46a944db916e011401d84d506d610b42138db71b56233448888cb11f21db424e8cb909ce559c6dd8ce31b6609f44b38caa893b0dac26a803b008a22dc24e8dad165622944648dab085a36da24ec42706d7135445b80451ace136c26a8d670076011445b85950b2619446bc876d1b56232c47c82c11a26214c510836b0836301424e8bfc90a7214c20d8a518b2a163c57c849d17f1214e03986430b22164c2c793db184e30e49ce94c68ca3135455d44db9ae2157c53d44d5807622dc02285ed0b2a18cc20a889525a2202c41888f309b6135466e827d1eca251415a865089ab00ec45b80450b2a105444888cb1b56136c6bc840b0b22163c42985170b0a15b42bc8c39154a301c3b7847508ee354461a84d514962cdc14093e52a05214e2ca859110a6159c2398bf690a716542c8858f17f2306423a84770ae6307c5208c230c9a1dbc5948d510502210e9f28b6489b710b42ca84151122232c6d587f3165617b46f484db19e6559c2738ccb00623a746ae8d3b0b2a105496888f3112a210c319825b05022e9c3288d29055a214a26dc595082a2254418880b006609f446195711996104e0a283f48077011445b85950966104c01d8a611af2559c2138cf3150e36da01dc045116e294401d84db085a033455b8abb8852359a55bc4b30b2a18cc20a92d111e62a1c66e8cbb0d263542543c415112a20c42f6827d1b79136e01d84db09a610b465944db885a35d201dc4b30bda165401a84db099e331c0668a87085236cc20a8e21174e177c44a876f056a20c46ad803b197633ba543c27d04fe33bc65d8d5a94a310b45288035099e23746f24a519aea12e46b844d58c9a01ec5284413916e011426584d50eda12cc2f685951aea559c2138cef1b6609f471040458b2a16445438d85156e12ccab38cfd084e370470e8067008a104a31dc0670b2a16446ca863a956f2a1c6c284271b822adc2ff8e1d18fa33f255bc067150e361445b85950b22104c44887f311962cac6f88deb19aa18ec2168e14950f38141fc8e1c94f710a46bc4a61899e377231dc5910b1e36822b0c5910b1e319c2b08c76844316442c7863b09aa0882446cda5111a343a524cadb05522d6245bc8b71c4d284e014802f253122de6538e230bca00bc34088b71b160fe470545df882a4b142ef48b7916e16542138b8d1b8928460178c6a888b4d5ca6381b30fc6479c22285b8941b1d1c5d5456b8eda132c2b547918f222dd201bc2f5006d1d8e4d183d5100a04d43b149bd81e24e02070d3f11ec100de01b80e092f3021415287c7048625e2387c70f158d25e64bc81a08e1f26f41fc870e937b26f41f783ed1dd926f655b91e49347000c1eb465f810a197a4cacc932b511f0e3ef93e2897f51b430d8aa2850712fc14187c306b925f61748afa92e702a4494435182520d42263ca67034a281225fc283098e0d7425f903692932dcc5be8b6913ae2dda1adc31906b5251e4ca86528147028c6e746b581461ad242ac0a310a923d60518be68ec3028c3b0425181460942047c0a3011d22860518aee891b028c24640b3814602ca28ec0a30a390576051815c8143028c05044c38146130a443c0a31aad057e051815e84df028c1374271814609c2440c0a3202921a6051912083bf028c0ef4851814621a2222c0a3088920fe0518dd48007028c00146118146184241bc0a3188d20160518a868ffb028c67f47cb814632d23e4c0a312f91f160518af0818f028c06347bd81461f2a0d0c0a303411eee20290c687d70fac8bf4737a9be127439b41a78ab6069c674932d082d1ede06f86c706b904ee00f94830dce04ec212479b86e20e8a3ccc0a31b9e09623a9cc2f1905122e008848a8e2b02146ce470786821c0cad487068e130e5c00583928e0f02145858ba51b391b5e20d87968da30d0452646cb900a251c2fc42e785ca2bec17f8feb1c9a0ff47f942e585ca0b9c1ae46b18022007c15542cb80220b2a0cdc38903351a5611581d703aa0d8a312c0a3035626f2165c01f22810b1e0d989868557268c4e64273820a007210bc0130596042210acfdb1cc1084eac4828883e3021465140fd899e13441ae40e79b5244f2004c20b0e2a00bc3658695006a1b5c07e8009042e039c109868119b256bc43e916b1d1602f474082811b1a52040ee93731c92) (ReplayFast.packedGroup 6 0x53c1108aa50b2a301c20a8045077600d463a87ab0f3e11dc23a8a4b186a01ec15a8687055a2cdc20780e516ce338c6a9836b85024f92160c3bb008a17a41fc888d1b65088620a804500761acc3d2859502fa1e7c2c782210a9210a42b6857306d6383c16083a717f2308c23c8bb908ee11d40a38a410ef2249c4358353046e210a1d3c221082a10a40878045074e32e466a8da50c664b44479893919a10e9e1b583bb098a13446f242c186d608842b9856d082a10a40a78045077600d42ca858f152e2a6c55783a708ea2aac3268445058213146d6436b844215cc2b684150852053c1dd85950b1e0dac54b8a9b155e11d420f8aaa86d700ec35182210ae615b420a84290a92053c02283bb006a1acc63a87ab0f4a1e7c2c7836b14a2308c23b84751482270460f82b5081e11e40a38779125e241424980e5111a17a434344938076354c61d8ce288f3043c02283bb006a32e40728cd486d7088401d86a30ae615b420a8429021e011423c8cb919aa0dac60d8ca888f30eec268822100761a8c2b9856d082a10a424e802f092611e224ecc1b0075124e26a804488f301141dd859519c633f42ef868119f1088624e94250cf2053c0878415077601142ca85910b26163c23a8a97147201ec23c853d044233646b0887d0b82228c2498cc1029237a2110c53d0b2a163c0a7849d082a11d454b8045284a28e403d8479099a19e408783bb00761acc3d2817d02ea1e7c1108c0f0aee15742628de8844354942ca858f00761d943298b8522ba23cc06f8caf11460884660453d877612742ca841508ea163c0a78a97021e29445c280df0a0733441fe8c50893b021424e44cd821e01140a3814d199511e608784790089127620a84110836121223cccd502923852208c3bb076e10ca0a7c14f082a11d40a283bb0b22163c20884290aea16242c28c351872306420fc44509a201141dd80351c0a107c6d94445821e01141dd80351972335420fc64d0581104620a814f07760edc21984430e1d0e9e08783bb19aa1344702414f829e16442c78595180e043c20a84291a4d053e2c8858f0b2a301c1dd83b70aea10ca087c479088a107c20a803b0b1e053c3519381019a104460d810f08ee11d415283a7093a0e5c2818397072a06b41208f66893b11140a783bb076e00ec20f86a308f24e04087841508ee0a941d384110b1e466c42b43a7819a04dc1d3410f8822107c08783bb076e16542c78c0f0866163c23c841f0b2a2fe422287a502fa05d43cf8575152e40145c24411888a043c1dd83b70ae610ca1d3c85101de02620a7c10f07760edc2198445021e383c23c841f082a01141dd80350b2a163c2b98575029e2a6c4b08a97155e11d4555841107760ee401d8445021e383c69683a71b5a370469e82210d36191c45488230c3a36ea0a7c4450ae6152423c841f021e036420a804500761acc3d2859502fa05d43cf858f093a053c40c881d10d624c43bc8c0f177a11dc1a98a55046e01ec5a08573050e0a2460d85db1975127622285750ae6107c2c78a8116de107c22285750b1e15cc5408379171d11e608780fb00751116087803b01f6107c2c8858f1832107c2c785910b26309c01d8cd71a4a30dc087804525d64a942948db31bca350c6d292cb0441107e01d85950b22164c0d98445083e335c5ff8d2526ae1ec46fb81790dc9107e01d810f093a06cc23c86a32702107c29d86e488f300ec087849d088a03642b38e0f00c653ec29f84790f724d5a24ec4ef09d24a446d7444588e6105220fc7010889043e20a810f08e6107a23cc03b0d661e942ca817d02ea1e7c2c98bf51526301424e8bb4883f043c20f84cd007616542c984df08f254c45e044df80c64b8a23cd1e70b960f62087c41509be0214242855f0b22163c2ca8c07083e2fe423c83bb076e00ec3d2817d02ea1e7c5c28561181e1b946259005021e326454b853d10a115865b887dd0eaa18444408c9925c6165c09b87c48abf11e426f858f083e16545fc85950b1e12bc60685291b2e10e46ff44df8076137c20d8cd689bf1054221919908f1136e01e8234883f105401d84e909b6107c2219198883f105401d84e9083e136c0408f4902f1104e2da87b10825136e23c84d9882a16542c98473178111e62c885930b1e2be420d8c26883f105420f847909b2106c57c44d988fa105220fc41508fa163c2ca841508ea00ec27484cd0b22301ca928bb7083e4bac5d19425054a136483c89ad0e6d136601d85950b1e1b7c3708b85181a04b460744798b2a16442c9858f184e11e45ff44cd8852105224ec3790aed10e61f183bb808a0eec21c8415882a211a21cc42d084e127401d954b087231442028cc6887310b426684391b6618ec6fc44cd8966559c2668db719e60dac70a44cd899a33bc26acdb306d6381224ec03b2a9638446688dbb1c3a18ec1b584b32ace33e221cc03b2a96101462884270ac110564a7840512990eee1dd8d7e88271ebc39b4411805e0b021ddcd75080a317a1b5c595082a4b4447988951062202c2f8827d128a3d9415a931085833694972957084431a6c0628438808b325c6268405193d00ee16082210076329402288b7085a109c64d88c719210b06110803b008a22dc2168c9b0996325a110c03b191600ec64b83f9193d03960728410808b23ac01dc8b700760dac4a180450996)) (q (ReplayFast.packedGroup 6 0xcdc1e18b0f195a2c5c11086ba887300bc2128b0b087211f458d4439805e281455a805f084a11740178a67098e2c7c55a86291fae0f0c1108db50d761bb494d44258d1a2c2a211c46b2295087e39781670daa1b6c4c742038406002210ac21f0429107e2a68ad8882b49643b7925a88231dfc3c287bc87a751a41e3d0e30f190eee5248a308757032cac542a78bda18ac4789305054e25ba108c6330756179c30581b911c241fc41386c904210e9e01e8c1b011e03da1a7c4f1007e1a940c6858903610c96017897286472bfc242431d8686265217acc630d150a8675b83fb07f23caa100c2011ce109de3dc870104a1099671c8fa507de3902118c61507a6128401241e38bda38320ecc0370ed5071615f8afa82e31a244009570827727bc30b8a4f0a9e295208dce3d1dfe39dc79082571e39042e213917681ab415437140bf9e6e2b7a05dcb0b0172090414240ab959229741b88ace806f021401b80ab01760e2c38340bb81aa071435280370db61e1c3c080ab1a6219b43c58db9027610ca055c0370db61e2c3c08db90d4a0b5c00983c12abe0e2c0f187870032464c6918d1f04a20d5c4b892a5011e02ac2528265162902ae00f8d6d10d202ac8ba40378f161e1c35281c5006e0b5c4b8801f01761b9c51f85fb08664f6c49f810b10a902ee01b878b03b209da01bc0bb02ce0c7419181710bfa00dc11840ab9ba633ac1e38b0305ea052453a834f14cd00de352878b054205c437085fd0bf6178c05d8167064a0c743c3878104b60e2c69682d9017e0064128811b036631ec0558dd319d60f1c5818149006d05c60b881d9810a03520b8c0bb02ce0c8c18e82330d4a1b9c0b880bb02ce0c7415140bb85421a9404280d501761b9c0b8816e8177035435280bb0f161b8425692dd03b21a9416c801f074e10ca0b8c38b1a5a05c2150c70d02ce4bac0ec92e682771e2c3c386a505b2457409d41d9871605ba06ac0d503b21e1c3c087611a5a04720ecc1d90d4a035416c801f0f1645741dd41d98d4a17ec3c381c50cf5035606a86a50bf607144c1946881ab076400985fb078210440b3878b03b203540678019071634ec1ab85fb038a1b74150857b038a10c420f8e17166a105220fd079083a144220ac47b16390a8600988bf084e121464782a11b39104635280bb0f16076406a92dd003e0eee2fd81c50cda31bc1f0843083b3104435285fb038a076433683e1077507661dd86a505ae0d5c2fd81c503b110461dd86a505ae0d5c2fd81c5130607660b3842703b10eee35285fb0f0e0714347878b0d4a0b5c21883bb071617ec05d8411074e4b74383838288231e2c35282d707160d5c2fd87870f02071469881671b3228fc19183bf1bb636721ddc5fb0d4a1e2c3c38781038a0eec60183230bc2059c3af866d07c20f8a1ddc38b0f0e1e041dd86110e1605bc30d43bb8d4a17ec3c581c50bc20eec1f1c42308610eee0e286a50f0217ec1ab83bb0bc2108c322866d07c322fc24243bb895617821dccc03040904ee00f84252442171c09d43a78d4a071449f8c6f0bf619b2157d425054a260a0a7c28f055e263a047c08f029d0e3608989b8807700ec3b342c1807654f212ac03b0ff1092e01d88ec83a700ec47241678f0e1e043de408f8b1206ac0b3808f010a074ca2f85fd178e44bc6bd81651a4e0e343c3834304560644099943304961e346ce424b854a520c6b686b483a71624522816702de059c07480ef046a044c04780f10686520c0e9808517660b020e9c1ab014609520b3c1ab0eb20e3c2c4816b14be53b4a698289086603a407782ab2b11023e4ea808e82132acc084408f810a023c1d38d9c811f059c0d58589011e053c1c780230b4a0aac098913082cf1624047814f010a0a9451e816705360a740fa81970039059e0a7808f0b12059c9b984331a7608d20b3c1ab0b120214152813528de0e3412581d302ce34244cc41d38eae074a047c08f0b1229121bdc37b08da11bc59e43a78fba2c8c345408f8c7e056c2c48a3d13aa021407480ef011e1f1c160d4691b3908864778b050e0e426c55a417d82b6023a0bac83f040d053e52f808516162a8463f4147810a282a087cfb10d023eca072c51107ad01ee3f086db284a0a945294045805e3f6201dc03b082a10a403d8045082a165423980e5021e104c5df410f89b201ea072c41500f611cc2ca8591178501161dd804501ca135c6fc40e5808a043c6634045821e0eec26884c9199500ee208807b0ace00ec03d84150b2a16442398e66807700ec03d84150b2a1644239857f152900ee03d841500761e942ca859102fa05d43cf80450f1611cc60490051705011608783bb0a060eec022814709a2356a03dc10f082a0eec022803b0b2a16442c7814f0442301c55280e5077212cc23b8a4b00f60b041d38c8d0b161d941f081471972388466a43e18b2a357c7108d52874f1044160c2210b22163c1dd80e5029e2a9420a804508520b040a484d11bf10b0611085910b1e0eec20a810f0b2a301c2218cb707c63342072c5910b1e08840a78aa50b2a301c0878415008a039422182c1029232dc21c8cd081cb039423c42c1882a16442c785950442301c22183bb0852366c1f08df881cb16442c7814f04422a940228147029230641dd83b700761acc3d2879f0582145c0728c3927aa2402072c5910b1e) (q (ReplayFast.packedGroup 6 0x4a2409b843d05110ca60428d9d01cf050c08980e901de06ac04282a50f8e0e342f480e680db185404282a501d203bc0a1817d01321f1c0aa816102260d0c07880630356023c1178461065220fc55885d1199a26644de806d0a82127637282871c2e4e2424e81ed24ed185604282a5028605f40aa80f10356185403689990006185eab3870e8c2b03c40b089f48c23110c219414381e206ac11a82332ace4c940a145e9810a0a9490545e384fe2d1a2edc7db0bc50e46134839085e3003c17841038206045a2eac6ff0e750f8601a83e084cb2f3413244a1805a284210bc01f042d008601084a0874f13a41d341fb867a07ea2d3c7391a41165606c8c428a974a8c40d453b837e1ad2284c26b1435136e1348c3c88c33b9411a43e184d63322132c33d0c91070e132854a8167070c05943b98d4e269a1d5d017142d0ea622e8670840308047cf4393a96e02e21c8cdc70db244b21afc0851b7d0ca60d589fc86430d140d98c3085bb0e4c047839084df190439a42519dd20ca4778420588da2fa2048cb4d16920cd45ae4071973a2df419a8bee802b08140488071002a0cf401f820791be1c3a00ac595040a00540388091064200f4143828d007e19ac077904302ce09bc230407181de01c400a803d045e16541468205012230cc8218c73040e54ac4d54207807a1654146828700220d7c00a803f001e1f84128870e80e300f42ca828d071600543ee82870022333ca1b868a802b081c2ca803d01de0b748218015296e02141f04015807a1654077803f040a0b748218287051a024400a83210752059c13784330c0207fc14a83190482432c6f1863d022a01c47bd42dd840a0244042833d0171081e01f83f2840b136c048803d007e003c0428105040e081497c93a90656525c3d887b907724f2c770821b22ea374c4ef82dd222227ec0548eb2840b081c079808509b6165401e803f040a3b8432f8dbf0d8e46cc6968af6840b165401e91b3007e165c07784db0122165401e800f0baa0814182c66b28d2410a103c0910e064ee410383051a5a169a182c595007a46ca103c0912772021426d8595007a3b8405c91b3277200f401f8d2d20b6291c8574091840e00f411a8113012206cc10380ef0b2a00f401f822f0b820a34143904304820a543e1853b20c60682048c2070b2a00f401f85e9045e02446a2946901de410c2e04143a92e1c3a048c5db0b2a00fc01e8287040e08bc14683ab0bd2021400a8013002203bc08981150b82090412281f7052a0e540d081430a120244182878b08662dc421a45c1aafa1c3a284c5c10a12134462a430590920c12048d199298e170403880908bd3176c1a182068bb7136c103c595007a00fc00a828d050e081c2ed8345010a03bc05c8241048a0e5410f87db04d9176e1038b4b007a1654143828d007e090412285db22ea2a2430887388bb7165401e8287048a0904146800f256a52dc2ed85e90c2a1e1c3c088808c2b0054008800f072a03b437245e9802a17a2308c015151217a607783950fb61e042f1c6db1b85176e0098595007a0a1c12082d30bb62a245039029053d176e01e803f040e042c2ed85df810a3b822edc4cd07f63bd2103c03f001e176c2cb8207256a2c2454491748bb750942ca803d051a00fc00a834501de044c08a909f0e1e1a344e78d4b072a40f40d045c1890a44ca2cac0f30bb600bc58f85c10b2a3dba2e0c02f1629165636385950bb605bc01f94691b0116562ed808509e600e4294802f010a176c01e82211b3a08bc0f284f3007231142ca80ef098e299c2e0837b036627a436386f50b1e0cc43938921122e207442f81bb163a28142ef836d072e539429d8b188bbf00f4a8682e31c31176e2e083430441170626d82208b6b0a1c11045a5883a116a0c5c2a5031612122c9c08500710dee042822106f60d0c01c437b810a27a42c9837b0b1516560178b0e8b2702142c8802f140a06a458e847104420cf44bf8b0e86f70214110833d005e163c2c88331011e131c1bd852b0b56235c48d8b0f163a188c3fb4591805e2c6a13bc7db292e09dc3208d148b1f1f5458e458b805e2c822bdc7cf22e21de22bbc6c1218907b658681ec8ad703642a4814918f11596042837a81231f04048845a869753fc1a5418b8132062a2b1c22b0239158639c91908abf13b4aa143838bf60e0a1d3c0cd0d460e9a2a8c1051a4514f64b586c31515140e3728c6106b9042e0858ec489b305149e944458b7228ea085d19510f6465c2f2802f0216461c2228f7e82170ff408544d5972a525a268c6d7090913364cf8e6c82b705540ad81a0827f04fca388a428827159420944c5939247f490881d720e912b6146822081cb112407240d381a647ca255c2fb05fa0d7204ec09d0b551296018802b1c6912762a88b271651124e92990b1155a495223fc47f249212e492d447788ee497a23cc809102a052455f44779e22101492a4461a6521d5443a442587360e645c843138626367a153c60b054d05c6018814902e1092e425824a866f3ccc21283371ffa109c7fd9003005e40042f28e4f088b00a47324439810a0a9219bc45d066d07ee04282a50b8a173c0fd432788c20c9a212cff920020fe47ff4337a0023ff41ff8ffe84430214110816f2a722c2a110c02f163e10e40178a0500c62c6c0d48ab5084a117402f86291fae) (ReplayFast.packedGroup 6 0x3cf401580c301f210dc6698419112a01a440b8f6901c60a0469b40f98d4a0f5c00c80f8829717fc0208fb1085a3f0c2138fa90a5e559c25980951f020f3c7ad81b92582096c10984b1086e22ac45283d507ae21dc44785cf0c06005cab981771ed23f2414082592a963e441a38f3d0ee6052c1c240c19f86139427385c31f923cf46d18f770bda1db40604213a232334a0e4cfc70bfe01047208fbd08023ec42138fa90c6610b47e181c32ace12cc960825b037e13f40e487b10f721f04380870520f214343228fb7050214bc7c88793092a1b8c47988a71f91072604a8f810392559c9a28021010a0cf43969357172e0b5c27284e71b450726ab385ff1f7a02547c093450d1a2f4c216878d2a563f0c1a1833d17ae0864396935728721b8c273919308ca368c534417d98e2008452340959c823ef404a84011f6102561989567085a109c7e38fc31f52047419885ff00824b0412d84f109ce3f247db817d0bda1db47c8809513c63da20e2c06d01ed05f6359871d0ac105d6303800f1069012e025851c82d301b424d41578c6a24e411e88f282ab01b4031815d06da2dec0aa88c510e6055c0058bad02d22a9c5f04169a5f6533c15e93b91735055e0b4806d1af6018c5f58155117a249c5bd815d06da15242c48bed26e21d140ba415580c605540318157179e05f42a481c500162eb40ba890f271a2f642438d24838b05f42ba806317d605740be854916f605a40ab8bcf06da2f840e28bad00c607240ae41c58e8a4dc4493886b025a243c97d8b9b1c522f620bec16902c105d62ba8be082d3018c0ab8bcf02ba0db403681ab16f6023c5f686c902ea05946938131026a2f842258a0d175a05a41ae817d06822fac6428931124e21e4435938d25f6121c17482752ace1c5a0bec17d16f505a65f683310dca0d040b48b9a82eb018c047815702ba06ac0ac81c50dca312c1a0834315b605d4004416997c237f40b441c580c62dec0478bed02ba07141a1833d17d62e6c0968bad03930e242c841c58aea018c0ab8bcf16f6023c5f686c906622f840e28b9b068a002c5d682bf170e2bec5ec83cb1a490716031808f17da2f843a28adb02ba05642a48157179e2dec364833106da06ac1a08beb190a24b4493885910d6071415e92fb06062eb40e48389163507160ae836d00c6023c5f68157179e2f843a2854906822fac642893110f206ac0ac8f7b04420e245d6890f271a2f642438c731f0e4b1a0becb9b1a0607120abc08f00c615c45f083a1066205741b6808500da06ac5bd817d17360d0419e8adb04420e245d681570a920594a68819115b62b8c1dd8be927ce39ac1df887482fb018c1d08b7b17da15c45f0817d04262eb20bec33100da06ac031817c842704d456041e780da29120c1c1ab00da4f3a0becb87279e2f620b4cd25170e2f620b0c06d1af5057603693510a61055e5f6874f17d62bac4ad93710c5224b4498891b10f21c94a97938d0dda2f64243935682ab023c5f640efab722df2074d25521620bf48df40e788fe4282069c45f04a1034629094f9274a0c2a04cc9fb03ce2852036c09901ce0344069806d01d203bc0d58287051a05540ae848281e31f1c05c409981ce034406980e901de021407882a501322ac414340f182fa0a32068c0e701a60a1c06980e701d203bc0d580d1177625e2068c18302ae05a406880f1035600240b08113182a1e620b0c0f101a6039c0b08c151b21058603680f100c606ac0518105020e1ce40b0418382ae552c0b4c0d1207105764bc80a3020a077a0abc0d31302039a069c0d101ce01b407480f101de018c0d581e127ae17142e3815d01a6055c0828cc5020e1ce40048161847204ce544810a81a7039c077806d03c217242e3934501a203a4078816102d2055409980d3051209644e694b7133610ca0b4c06d02c2002406885a102ba4ea407380ef27ae03a40788063035605a4140915703061ce486e810a8307021454491ad01710586073815d011e03bc03681e10b92171c2e293d7010a4d1406880e901e206ac1528cc5126e068431281550266034c02b828904b20bc436983330f2233ea0aec0ef00da07842e28085268a03a4152811302ba24dc31280570e1d057603680ef01d202140788c9d035603bc07480e701a2021403681e10b8e044c0ab85c927ae16849a280f1140212dc63980d30f8a1f1c1a28ba90171055e0b0815d05121f1c3cc40d181ce01b407480ef035604d41c480d10226055c9a2828909861c3a0abc0e707120a32068c15701ce0e2409a80e901de06ac3e38183122a3dec3ad80d082af039c1c4828901ce0e2409a806d035602141528247133220fc05c859702874d1414640e7844201b603680e901de050c08980e702ba1f1c0ab833d01e206ac1098d3b045e289c3fe4213828601b407480ef0226039c0ae87c702ae06ac04282a50e1e221c2c6846080db03a407781430226039c0ab80f100da06ac14484c30c2e0a32073c08504260ca46ce80e7065303c40a18213065201b408980ef00c606ac04294d325120a2405189f31689084e047806d035605a4078814300da06440998135026e0e3411595670a964b7c21982130c264f6a1c6c06d051a04dc09a81330286044c19e834301e203bc0318085054a08bca9585e92afa55ec834849c86531a34036814303560ca4a6981690862))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc8bd8c7a833f09e40cf81b703821c6431181fc8383497c8598aad24b906de35f8476833f14a41468b2e83031e5421d90510a5214ac2d98c2281d303a492a90b124a609ec3b7847b1b9901c6030954b268a01c40c08adf033e437495c80e921de4954858925124a62ab413d876f0d6e3734108867924662ba42158794833f2b7caa584b309da1e540cf849300da14ac565419fa5722b7a0cad05108290606aa5823d0e66462c0368ab880e316e456f954b257216cc2bf88bf1571018603884ed0b66018434683cf01cf0a341bd407180c20f3caa580850d1a06fc29c828d13d10186aa580018002559c2d34001aa961c8403880011e22101492f4001aa961c8427680710002495c2028f0a8003552c390807109ce12cc00087710eda4712000c0011daa46f47c691a70d2e00a407389110ffe2024003c061000e0112073ccab2385000601780e71efa46249b0814d0d2e000440388ff19564632073c2f30b7a244c3fd833a80e313b425991bf24aa042c92782f30ee216f448988771f5a0534017838680730fcc1eb80e72a9601c40c084b309da139c390803924aa491c34b810b1f5a00bc0ca90b105ee321a0cac9e30831060601c954b24aa01c408595670e421ce421e40718072552c92a92530bda3c241e790b1037a11ec2509123105641cc427828f187e0ae201cc06d00721c4401f954b0e420f3c08a81bd00e20f0445085c50d1a06048cc8c7b28160fd41f541819bb24ada038c03f09da16cc075807123324d5c97580570c321f046a092b306f501c607584ed0b660f3c01f82530d1a0fac1bd907b050d00e6aa581c1010a060456f8071079e0cf43468b7f00724e0c0fa81950b92550c276906b132d06569588299080a42cc938925e80e3060456f819f032a4d1c036954b2a8637ac27685b30d1a41cc8cc87f100e22574316419f832a500c0f981f500da552c0e082350bfe0a04ab38d390d1a4a9c27685b3132e108403884650fe10606aa587390b7201b4aa5803f079e044c08a8343068206f468f8ae7256a12cc27680eb03020b3c1cb825b033e0f7483e81cd0799067e0c887c703bd06069ce8180832b17fc11a4157aa961ce2073c3d707e6039c0ca90f302ae43d4346822f0d022b720cac19502ae1014346822f290e2b720cac157032a08bc110419584b64974aa5925f02ae42cc1438fb100662514413882d114623fc0de924b09721a5c0cf81952a9a45520cad0b324be497412d8fb10066251441688ff037a492c25c8697033e20ac98288271066032c0df91b309da0b4c94e830d04ae248c91a85bf032a56220cfc80d0ed2455492b84ed037d055eaa585ff28ba0a040de868d033e055c786802b24ba447c6588065108220240224157836e055c2028f0e836f101474f419fa1e643dc87690f521a63d5c38c868109721a5c4af8bd109da43c2073c3f301ce552c92a40e787e60f5c22580e7107a0a0492890ef24a63c2461f84912239039e13e81b7037a1acc92890ef22a642c492392531b62179c3058699075a039c784819f104e2384319842b2465039e92386b3249e039c3b681d100663eb213ed25121621134929803f00da3c240c6802d09da493c7d6827d0c461462226c0cb0d6600fc042822f15be560407883dc88971acc1f98d2f0e721c84085843d962642c220cd255249e494c7d6895f22390fd6821839687d7304439584ed0b650f763e283411a050f5e1f9848f231d03e607c8ee305b10f5600a8ab2873f237c1cf43cb810a27a217fc2c306c61382177c5e5005200bc73241ad969e0bbc5d7410f848206b2038d0292816021403881f500ae043a038c11d00da40a4a058085046a00f4038810f292e55f483981070e1a0cac0c683f509c610d2087c7390036116451d82fe80e3502c04281f3079653c451d873907d601c40878df4879707cc08e8235010a0a9467092a708ae01cc4cb956707e50bfe39c872127050b967cd82e515f60bfc7f543bfaa960472076c773152101560ad805501d90e363aa8f6c870b26c43e4436b94ba0aa44f543339ca60ba47544171933a3a62061c0c302e1040e9718102865300bc162430b82ce0e52181c3a904790bc60fb94b6837b01b41fa41b7836e06f483842d78eca140a14cce751e220c0471292b11cb109d637b860d0a1509661c5937e84a306cc9e7423d9daa470c2028ed8847316140b28a5b27c108c66c394b705360a6424287b31715000e001845107b9084e2fe922883fb49847da90b70eee48da097c66f140e19cc4e240b7888602dc22181fd025e043c4fd41fd8012463c1b588de825f113c22684430d1a07f41b680b9296e4f9411b8281231e2b44523840b08362bcca0c874f025e21c443c8537090e143a0fec9330171043ea4380a9021d0726007801703fa26d20e1c65d0fb234720dfc015029701b40c640f98bae0b3412c40e380da3d82060c681005e2c7204ac73915bd01a62f886368057559c2ff80951f020f3c02092c1037e070c01589c90596291c0568231093d00ae7e385ff008202547c08e411f7a10047d884271f5218cc2168fc30386559c1e78f5b03724b0412d81c901823edc0158fc90bda1db40bb86550c0623cc24c83d4805717fc04a8f8103863ef472084012ace01047d8842d084e03047db814b1eee3f0c7d4852f0c6612cc1e78f5b008e06e496093452a96) (ReplayFast.packedGroup 6 0xe121b5c08506d506b604281ac85ff021417f412f887204ba04cc085013109b621c826c831702140c5453d810a14f2191c0850645134604284d08277021409d421f8872087a05dc08501750eee04283ba898f021426344bf887212fa139c43904e50b1e21c82c68bb7021468545d788722a8a2e9c4391b9102b621c80ac8b9f10e47f645c9810a305a2e3c08524c505b621c816c8b87021449545bf8872174a2dec0851ee9035e21c80d68b73021472345a78872176a0c7c439031d0eae04283aa8b4b021493545a1810a47c22c7c439255d163621c8884814302140504589887227b22c0c4390d55158604289a489c30214270454b810a44222a0c439203514ee21c8d588a730214571453788723f4a290c08513fd147621c8c408a1f10e452b450d810a1a72285c4391c89140e21c90a889e702146b5401d88720072271c43913a10836042820c89ab10e44e244d3810a274a261c439137512e604284f2896f10e42c044b1810a2172252c0852a4d127e0428f66893b02149c1449b887219b224cc4391351125621c8996892710e44c34491887225ea247c43912ed12260428a1c804b10e40124485810a27ea23fc0851405117e0428a0488b302145074457810a289222ac4390bc1114e04289e688a3021450a444f810a28a2226c0851455112e0428a32888b021450f443d810a27aa21dc085143110860428a2c883302145184415810a28d2206c085146d0fd60428a2e87d7305c54f81ad01be1e6a1eec5cf07b61692024c04911090f5e042848508690f4e76f83cf812a1a0401785e504463b3c71a83a9085a109c76d8ed30c664c4447988fb25a2202462d8ed7037a0e8c71584a52ae10f36017868112dd0ece01e814a875b030404a43a987523b521c9c68d15b90e1eaa5885686eb50941dd43598b060f4a1a5d37928a10cee2158ebe85bf31a401b82de864f33dc99a42f7880a0252167cf47212a0b3c84680950cfe00bc146868d16390b3e04a8e6f084e4254177908a812b025411191aa812b3e448eb82a7010a3b7421691d3059e05ac8f4809523b21e543b680a913ed025604a916f1f220a9c21691d3084e46ec16783a305ee472427283831f2a1cc43c987510026512217bc4c10186096c69d834a859f0a9c21391bb085a474c7c88edd0052475c01780a9043a0c9c849409587660cc404a82cf23ae3b747c88029054e08cc01780a905ee474c19391bb084e2dc42fc43279f2218cc99a81b71016472447e83a71246476217bcf91054e0bdc21691aa85ef3b7415383b7085246ec509843724390b3e946809484470edc42b4095895a0cc411193d70662025215cc0e702390a9e1d491c2812b1c6c04a42a5a13e07c20afc15f08650a66a95873a826f04dc891428b8bf60762141c893197d09f6a41853a82eb08ac0ba427b9f5a38ec2028fb0839b1d1c6f041b18cb625020c6c7df08e616c20abc06d1a4d04de3dd8ef307da3c32078d4970c32135495383270a25039e05c811502ad02e6129800b01720d0c9a291e701cd02e612980f100da002caa5873316c60e5c1a19345010a0a9409880b881e3021412983430016479c09b848501e24ee42138749072504de1298343010a02e40c6825306864d1407893b90016479c04282a520de07347708221231e16d46168add04821cc410f8f951ac637cc1ca82791bae349457383ed05d22b0409b8763228906361298343268a12b2098d0430262087c9ce4131a086087c4f240f1826200fc036818d01e204c4278873881e304c4065834105a600fc1a19345010a03c41ee80ba8263002ca09911502621ce41a1919309ee0a0c32f4131a22a3e2a005c25303620d0404282a504f606ac00582d305aa004c00f8019026217244c983c084f706c41298343268a0d0413d86fd05aa46cc110427b84a606c41a19345186612b20d8c085054a094c0d8827d2a7209ea13ec72f0e6213ac2fd8411106e0a2c62585e084f710b413d40698bea01a213dc1b1010a09ec036800109da157c0de92e3039a10ac2e28d2508a509ee042825306863b840d89345185a0734215941325a906c641d84eb0bf60f04216842b0bf6094c8dc87c106864d140078011007e4d44a0981b10dfa1e2c3a9937f029e22ea0d8c253068616e427580850362312c9e083db08aa07341eb8ae7224509e67d0903084d33f2c14382471a2d094e1df873882130054084423d85023ab2108d3450b2d07f615282c70dd605e20efd0771c3507461c4928e838307047788e5309a63ba207ecae501fa35920e6c45d0889070607e920082b706840ad8359065d05c67658ebb02e238ca0dbc633081a4cd20cfd23d24ee3f0412b90c2832b3e8c909922504ae42920c0c4ed0f2903a62c78b1e80e31c3c9af880480c339cc01cc375217d000601c83f307ae552c00080612a9603a425984ed09ce0c0c0ca807121ee43bc87a90f321da1c642f686971956242c48687ed260a00bc340864e80e3552c07484ed06060654038954b010a018407484ed09ce1e54134803f045e17fc69d868d05121b343218073015a060461f847b14b106063ca81811e223c347858f0f290e1c641534181880a0fbc244921e81d30c0c03883432a96559c0748181036e067c3ca41b780da2a3a0cfc03f07821724aa581b68303552cab3803f078203a42e481810856067c0dbc08d117e)) (q (ReplayFast.packedGroup 6 0x1b0431181430f424a1a0abc549005e156c0b08a6682874de4299413182de04c40d587150b863dc4a3481338442047411a839728be2762098c22120524d1c11a82331ef655f469d870e825b07cc3df83310989043625385a50d821272068cd25292d02fe1128136816f19d42cc40a1844a0204000409981320284110813100a50286110805301320904973952b1572410c1ca934526ae291c2fc40998132014c11080a127ce4c5c04d83d5050e05d47cc40a18b6a4d1402993e513b602041ef409980a6088404b824327ca4f9c2868053012e088412193e727ca276c040813680a7028402982070011014e021809916960d14082952b0142014c103832e80a72d2c02181f1016e02840298221017e2b843608af70442010c0298b4b017e353414640bfa8d24a7c14683910bfa53a205bc043017e1052050c22100a6050a04cc05304420a3404c80a105520ab456e80b7278a084205bc09901420aa41568add2a56014c021822101a251a494f828d0cce0e4405b40d18132028415482ad15ba54ac029804315c204349a280d1073e1b2a086c053095903468e08d4d021902de2fe90b50dcd02860218415090a07c419c821b0012237c9a2917481331144562800916961a340f28099158a014c0218221017e1f5c23a8b5100be18a429587ef11ae0a3441c81c704520ce40f8409981420eea029c1f1008608840298099011e0e2405b82a90bb6115c20a812d088a271c02980b709e6014c05b82210132010c15484150de6023c2ed838908ae0ce43a386c106da018c291857b017715240ab85bc816f088404c8389011e2d2c029836d00864db41dd91db08a202fc0d485db169e0ce4360886f025a2d4c5a689c7075603442b8940881332d2c029836d0086088404c82a9016e0e2c53780bf169e04a40df905706b22d4a05bc05301320aa4537805301320aa402180b716b902e6360892112620ddc9b840b780a60ce404c82a91696176c36087cf016e0b6c1dd8e7901762d441d5805f08c618a41e2888b02bd02de0298b4b0bb60ce429180b7075502662288221026602641c5840c8133014c0218b4b0266105419c836d017210343ee8457088a026415f81bb10c221b4a6784d31b4e002205cc0431696014c20a80b906da0e5422b812902fe0a4482b81bf917e0eea0bfc457138e141c27983bb28d213fc1e3856f07e904ce0218415017204cc3e786c100a60ce41ce8b4b09e61bcc0af8921122e22e444f852305b60eec73c87e5089e198c0bf81d308ba1d142d8856707e9057e29194f88267014c05c8b4b067202de05b80bb9ad21a4205cc36b08a5014e242805314ba023c570804315be1b040218adf06da023c570822107122b3c3a380630776282414881a912b62b3495089c706622b5c2b8841f01a1014e0298b4b014214841dd804315be14ac05d80b915ad02ee40881328173010c56f87d7158a05cc346847515a50286a0e8b4a80a72d2c0a2804315be0cc41a2805315c21b043e780b90522037c2ae82d7002a04540df80a115da39e456b83bb0a42034205cc05315c22d2c5e9804315be0cc405bd3ed0775014e0218b4b068a2b7c1b6822107162b3c094940f06ea415c14889c715ae13fca3483c70ade2b62021c043169607240218221043e014c1c480ba80a7087c02181c9011e171c11080ef00a6080c14240538086014c0e480b918ba1c3c1108a4707e6117404094b7013e02dc1e8831f02bd087e02181c9011e171c05c82210e1e0744077821f0502276a10fc22104060a22077c5df01de0dcc56782b508ad072605c8053008608840e4821f0e1e276c0988220843f1cbc37e821f0db6053c14488690822090c122870f0eaa516a0e4c0b904420724399883b044e1f6c6828c25048a0a04136422790761ccc0e480530442410c1ca828112660a6c0c881750125072611082890482010c399918b039104c612081c88173014c9a28043044202e400581ab02620a32109c4270f2e02020ffc57502d507262b08221072a080a029d35f0442089c9f28245296e1ce42d380530f620a6412281c903fe4ee413984d50426410a14cc227296e010c95a811d01ce1c3a029c8f50baa003c00c805309aa047407180f6844f1ce411082b726be089c3f18063149a1cec61282450b4e130c2fe9042844f010c04082b7044e40a4670829e844f010c15c83de8407089c2f841a388420ad45ed40438fc21a2c41d87e10d1619a4332909f161213541528043002a01b405081150531010e3f0868b0cca2c2426a804328921a3484f87e10d16199458484d509c6080c334845d0bb61c3c1e18f4d1f7204640718897034606cc4698adb0f125142021cb090fc21a2c33284e309aa003c021934518364f041ed870e80871f843458221213e00443328b0909c6135410187831b220a442ed8a5d01be157402191b91e75080e10183410fc21a2c3328b09213e080ca9591ad12da043410d84d50425080e584909f040517c61468add268a0a046bb8094844f0f4c11380948bd301b408e4205840a112a012c06d1566009406495bc870b1b6c1c291430e1d179e14a875c897f4e2c25f4085810a129a29cc53917d117860d685a5094e127409684b08873568c87043eb887218e2042c08507d5012621c8048826310e409841fd810a07f202ac43900a903e621c80f8873f02141cf43858872) (q (ReplayFast.packedGroup 6 0x43c5c087d30a961a3423a8b73022e29cc0178b0519d2234c44b89910cf226341948b6d0b7200341b68289048205ba006cb7b021e2e043e9854b0d1a11d45b98991091219e408b8a73131a0ca45b68ce9001a02a40e4809b1a6a14947ee8b7918ca2dd2006c48916f6043c5c087d30a961a3423a8b730112045c539802f160a33a446a932b11a6225c4c88679131a0ca45b6855b0b7217640a989dd02a2016c02e80d9024a049c0ba800d16924a5444a894b1a920fc47e3411780fe17a2052cb7d16f6059c2a585b9131a2644244802f0bbe0f2c253812f0b5604cc46b88d311b202a40528889123621ac44b88bd022e0f0c4ed8a43046e09045b98b6d174252dc0b9839916d207945398129034e09545c0814316fe188c37a84070fee1c8c2f9830f06aa1e8c3a5874d1f8e183c83f4117830e2ddc083811701c629ca08bc48916f6177c1e584a7025e04cc2a580a9022e52540d5411789122dec2ef83cb094e04bc09981670a9616e42d588d3117a02a408b81ab810209ea08bc11716f5061e2448b7b0bbe0f2c253812f0266059c2a585b90b56234c45e80a516fa34445b98ba1292a05cca788b69084a29cc26880ff25de2de2097c52b1fba14945bf870116ea0d0c010812f00460aaa099c4a707962dec0b3854b0b7216ac04d88d316e622f4a4a93e5046e04cc5398173811e177c25383cb296e07d4a4a82f100fe142c62a83db09a20e8453c948482672db45be854b0b722dec0538b8102862dfc6b783c3022f53c43cb84d108162de42a78534813710dc04d813316f9026e5bd81670a9616e42d588d7116a043c04d8a7300fe06ac950806d022e2da408386f916ed043ea3481430cd6006a04dc54b16f6059c2dc85ab028a19e40178b0511a622f44c6899117020ca45b681c902e6061c335893302ea501c04d809707aa043c5bc41c993222dec2a58679131a2e041948b6d028a00bc58288d3112e059c2dc80d902de05d63359043048224cc98b82891f3205d44d6823c830f2dec0b3854b14e6264433c898d17020ca45b6802f160a05cc147866b048224cc144809b012e0db469a8b79030e043c1ea8e4a82e72dec0b3854b0b7216ac469889702df2d240b9894b16ee0f0ca9594c682cf1f5c3e98b7f1702050e0a1814f80e21ce2042c0430686436c038c07100f7330c0214071810a1b6c03d81e100e21f6c1a1935f0f25021636d807b2582078436a86dd011e1f6c01b8781010a4b8c1a1823327723bac814875c810b1b6c240807b807a01ec397811c80f701ec0b3804303aa05ba03dc071008200f436e87db0f26004404787570db6175c03d843508664a4c22184bf008607dc04240718daa1b6c03882af029e126c3e086dd039215f404041c982d60d0c18a40718efe21a408e86dd011e002c971877f0fb61ef438086ff10d20e1403841bf8786291c25881ad094a2c1c33041bb86f207320cec4010f75066e25982d6800706440014051832e01420c6c38f02d105fe2be818c82d71a345a5416580da14c20b1c04306bd006e00d805282bf2524244415d84d60c4a0acc03108f104e600f813881cb0bb4432405180a203920abc2e1099903863f08a98817f01b4281407f81c20cf40a1813100fe023c031806d1ec6258c0f385e1148e0c8c62a80be81c3050c07041478cea02041f941438686010a05dc345028604c4198806300fe2d2c2ef835f0b8e14e400486290a561b0418c87290336248407788db1e8a336c05d414382620cc40318add00862b7c3d6808f0bbe2b6c106852b0aee121482989208267020423d413182ba079c0ac868d08ea10b40d5806d0e1e3d8c4d140f585ce088c17240e997922e4c36080da81c301b4070401d8442007419e834300fe14040748131026605ac110816f28d200bc1c083d3074602541f880f515fa46c469d8135a19208ba07aca670ad603d4233897114da34ec2ca4133826203a4110807f02de51a433c820b005e01b41c0809507a6215c2028387033a20f416791cf13f24742098c0e900fe05bca34813107020f4c04a8405005e00741988221068601fc280816f28d215240988381164203a4263950d08b2051c97a847e826303a400e816301c503a6074801d044201fc346816f28d20e5c16e8135035601b41a1823902ca1b942168af681d3088400e807f02de51a41cb82dd026a0d0c0178ac103d901fe110801d06f6018c1a18593005e2c74311807f07020e5c04a407f803a22fc1bd401d844204c400e823303ee1c1c0b7807f011e1f6c13787b901d20db40f78a65049a0d92074c01d02de0884119813103ee01fc13787b903ea09dca9c83cb005e2c7407485650266050c7e883df01ce34ec16f4143864602042e9841d0f2d04cea3683231b1d03a648182530bf101fe00e870900fe0e04129885680ff00743848168803b00bc58f801d0262333c08e806d02650076098802f163a007404784c701d216442c9852b00fd03a600e8593005e04c41108507097208cc29481f31bde042a03fc591005e03a42c9807f274a108a03fc221005e08cc31181f31bde01fa00ec3cb005e2c7400e85930286018c1be86230129050e00e858b0b261b042c8852b02d2162c0178a6706fa131c1d68f96803b04c4110802f17f6050c1198b3503ea041c00e8396828716442c58157005e2c741b685650b261f642d188d71236) (ReplayFast.packedGroup 6 0xac4ef4029800a08cc670868d00b619e401a800508fa1c3c213842d0072559ca9583592b520114014800b1e063c940b080a501120ee41ca871d27f21192014c02f0e1e00a405485cd184217b41df83b8808b00d401c870f2ace0d6402d800524763c7c887816100ce02a409d80450a5a433c4004089812a0534076405b800a08cc795927907de1a34883922e808f0a3400e4035800a00ce0e38234800b00140e38d19013619e41058005008e016c3bb927f00ce00cc01a80890b7601a4aa5904b029255c40e5880105d20bec9689163012a316c01b8f9524d9022633c820b000a011c02d877701123e9a02dc005008e00cc04d8035041619e402d868d084e48fc9208519128a490c417954b101240ac1928f0280b7071c68c4047806a011c02d8fa8808f00147208fc7038e082c33c86331a320ed2002c035000a00ac7a84005800a3cac00280471cf6019c04d80350cf208ac69d8f251d26096c0528f2d0eda25bc4a388f30a5e4b3c78b8cb1037a3a8c73082811d3a0252052d5672a96139473080a51e2d011e023803480b7109c34640478d1a109c7814005813600d4105867901e208ac69d85ff0d1a010412d84270782039400284e5008e43a4081923e808f011c0548029075d011e014805b008e44040db90f881cb19e401a80f11a761a34213825b045600a4072805b008e43a48818d732209039633c803501e234ec346842704b608ac014809b0416049408480e5020643a2092c0350d1a109c014820b07624902084d23f03c64a02081c0a922d22c9488d828101290396033802901c903c611790c90071026e8dc8035841619e404d80351f3a47ac0338eed01520114401884d057500d604d801d01e2075c01a40e581520e94022403584b619e421784751c6e0d2401a81032b5e0392081c3490bde00d4387825b0966040c57b8ced099e318478f923b01520c9a081c1030a0a1b92081d53910420faa072cf0307f648ea04dc01d01360d2434684291c6e040c12d8679006a03c4140809501ca02a41fd8b2524e50396792877301ca379a081c6791dda3e7490380a9164a025414080f1845e030e864870e8137007412d83490cf21a34214820b050e08ac06190e51dda026c7ce40c381863f0c8948f2501520f82061ce37006a030c1f0916b015203962648f1e81873a8c1fd9124813745e4889408981523caa018cf2507de49ca005cecb1c66026c19b81251d7603c4736800b1d82039475f80311d860224052c4c1018500c600581251d7603c473680311d9a3b240528e851d8210b4081403181ca3afc04d8337006203c4736800b1d82049475d85ed1d3a0f4c2168ec71fee052428489e31d31026e0928ebb00163b0404d81251d7603c473685ff00163b042168ec71c6618cc0848ecd024e3a9c1d9945d09ce096c76183c91245049e0928ebb01e239b42ff800b1d8210b4763810b02123b3426586331c6637ac761911918b50426092954b1d7503c60e3821b1c66002c76081251d76039475f8257011103960058ec1024a109c75d4089885a3b1a005c45d1d963b2433f80e5024a3aec00589e30111002e0058ecb08ba3b2433f80e48017049475d8ecb1d32002c22e85ff024e0cdc719934526c2082c341916904c210c4742828f1d920fa475e957d00ae14ec08483e301e1049e0058ec71d96049c47d88091c6605240188812824f3b2c7648d3f1c65039611a821b0725022676483d300163b1c765845d0cfe0394719400b824a3aec19d8e3300160cdc0188ecb1d9219fc2f2845d26c200bc610400b824e049475d808907a6002c59f4089824a3aec093842b1d7e0d3c7538ec91c663b2c0448e6d05c6219a093c127024a3aec01f84ed025604b40a58156825b04ac7368e33024a3aec7658867067504ae0928ebb1622049e19b81251d763b2c76685ed08ba38cc018842b1d7e4d8401786831841049676483f90215045e6709174820717f47198ec7074e1a8c19b814902063aec26b817108664e6430c9174820738cc1d38337029200c42f28041005e1a04127815d1d7e3a642138d83075203969b08b24814b3b04ab3842d096638cc05283370c1606e42f28ec7084e3afc0728ecd09ca3b0c061ce0101850396763814900623fdc74e817701ca14241e98ec31d4e15a474c40a58c1606e42168ec72ace13c42738ecd1d8605dc04dc4271d7d022613f85ff08563afc0338d0d11f62024407855f066d012e8f387e31446012c68f405d891200345be805d015206d4244800d014a2df415a8ac901362dd4294851b16fe043c5bb405d814a22fc02e800d16fa122408b8a73034a2e043e882b51592029404d865d011210dc0d9812523ce1f8c36883430ace2da4081935f16f222043a2812b095e2aa45bb41259702026c5ba8b7f0dca31842948fc0821f0d0c5f2409b813615e4052409b8136029600680a48137026c2838b808137122408b8a73001a2df41598b05021e15545bc8413056a026c564410f891200345be82b3160a0ad4564810f0137026c244805d011200345be8b771a02226c48d84370a46057c09684a6821f01740068b7d0912045c539841316f204aca9893e3020e0f0c3d885131486121c42288988137479c5bf405d96e601740068825014901765b9800d014a045c0068b7d16fe188c1e584a7292a05fc239839505860a9a006d41d16f6)))) (q (q (ReplayFast.packedGroup 6 0xe2c086415f9aaa40720aec473089d056685682eb2299012e083804b04a1003e00780170905055e2198155883600c20a3c1c30cba102c39e81d2800b00140a340ef800a03ba0a9c0050345028600280a0821b00140864151800a06fa0a6c0050bc104f6002821281cf0014073413b800a06b209ac00505fd04ce0028230826300145e8412f800a2b72060c005018104b60028204825700140c5409d800a0272093c00509a1049600285c88237001429c4117800a437a089c0052221042600285a4820700142d040fb800a197a07bc005167503c6002816281db001438a40e9800a19da072c00509610386002822c81ab001425240c9800a127a061c005093902ee00287e6816300145ad40af800a112a052c0051519028e0028bee813700145f14097800a10ea044c00514e1020e002898a810300144c4407b800a2f6a01ec00517e1000e001954b0e1d000e03d945f27ae0e9c03680030226045419e8343254a4d0c11d86e51c121a84277803d010254949ed80fa810301b400182c3072a0e1a01ec0a3027a3622001c003007a13bc2788080807b000c27784f10a0e00141eb400380e201eca2f93d70bfa00f4036848b076603dc0b685cb2906045419e80c9018e09742488259265e000c18592ac80f7552c387806d010604542458015003a01ec3e580f7051a2cfc3729483032203342198e0327b5020e27884ef09d2020c1f9843300a22dc4221822f06120a7c029408389e21c3a040d3d901f501963ae9072808300142218080806300140404025800a1382009c0050b9208b424e87b7094d00361718afa800b001402993cb001a04c400987af0f661f741cb839500ca09044998175009e025c00a802480270014006801300620a0498b8052802700141108131000a0c14029400d808e001404d8041007a00149a2801307ca277c2fc90810262178c044800d00a5004e0208013001e020c3468475000a2ec467083d9022206642e285d105b20774052944f00a50296020800f0d1a11d417a40418112020c3468475000a5074052804119c20cb4070800902620262020c68d014a00140ed808908ba4d140208053001a02ec0b440a5800a026e9e5805281134a7c3ee868d08ea00149a2953f001e004494988810e1d020e0208005068a00c4544868d08ea0a349a281170b2d00c600282208057443c01580312459019e670800880cb00140294045948e014a020c005008500e6670870e801b513c8664005801a001401c822b0d1a00740ea866b05564b7c0208045019a01443874045801a00e4002822b28264b7a002c00d0cd600743588039004602fc1198041199e0a3c34680050cf211d4670908113be1794141859b04820a0486640418082003411a823303ea559c335801d0d62125408e4041808a04d4022800d2a5608ac020817d2acd011601c85ff2a5608ac598800d262e34ec12284550d1a109c96f819703220a04020836318e2427c9e58ccf010605941618045047606f4a65863c808b0f4c2ff800d213e333c346800501aa10b41f88f89008a46d201cc01d001a333c0989042801b02241a1801d00ce0a246a29469001a04c41ca400d80ce0a24044868d283a3514a34803908ba003404d840b06621a2c3e68065071214f42d588d711a6246c44b833d08ea17dc54180e905b60d345ae406780ce022401c80a50502562434680af028210a443a40af867a26b43468367232642e499084290a850296117833d0b81026ea0e8d4528d22fb45ac8beb0072102c044833100ca1a3422e833d001a2e6c37a8dd11242227ca3290b9178900e604483311a8a51a40328067005e5074346845d000a19e42198549067a003404d803917d62e6c5758b5917da26cc4db837f0dea37442bd892112321d0c3a08475113e24245e2877d0c3e1884471946481370034044833d00ce10cc2a483311a8a1a2c3e6946900ca00bca0e952b0d1a117400286790b46235c469891b112e026c23a813101d214f405280af12ae0b6c53e40af951e26fc5ae89c3298a0c444a594650e861d042f28609262102963608415173e2d743ce894b10b62f7204dc68d08ba351434587cd00ce10cc2a48089067a51a4a958475081a06a45af808701622f2ca63866318910226119806701850196a9591ed0cf2019c3878461003a00bca0e952b000a141410c840507f20a8471b935703061794a828af70e322a3ca208281072a3a6c1a38065047d019e18e941d2a5626b4346800504161414033833d0262026c2a480a5015e0fc40448135227e109c0ca40898a92109c044853f04c502262a481bd0706464c9a880930a8a3fc404440af8a9200bc3468005041619e47908e3d0bca109c08d8eff2ace18cc98884b311e623ec968815918b639740de8f12814b152410c94c726ae041c23081bd2ace4d44a2b82628137019c098833d0a0a5074a9589ad0d1a001404d84050432531c9ab842708c206f41c1842d23263c049a88e5f1e5202bc71f8e9d01260f3a04dc68d000a10b42138fbb015e3c74177923880cf1414a0e952b135a1a3411982352ace11d4216842707423384a63821900cd022653b8b8080cf4d1c887854504c5016e005840502150116054802f05de48548119219125251ac1e6403982aa2a2a01ac15514dd00ae20283ed1ded00a630f86f11b69001685c8029006a00141198ce11ea2) (q (ReplayFast.packedGroup 6 0xd0c3b2802f00ce01fc9af8017057a05a453780b108a211c467488d52656235c43188b50ab606a44c2805d06fe509c8c98d2516aa03fc37d83170a3e03fc7c7866104ea01dc03c804c802f37b41b38185092500465ac8011027602c45af808516ba017400b87751699005e0088b5f16b204ec0428b5d00ba02045a9845100a6023c53780b10b064e2ca3689cb0db21b84238833d020a0994627832b002e4b9c39f8f9926ae0f7401840818162114402985270d8e2d8446b88d512364cac06d85a9169a29bc19e816880232d7c5ac808500a62d740408b530a4e01fc02e86c708a202c45b088d71236036c5a6801103f60cf4144828d0492075c09c80f90a39020603f8053010602045a6408396b201740428b5d0162114437a83350c462a72040c28904921d5c008833d03f604142a0808d0f1e0cac62784db07aa07540b9406796be04ec04d8067012e0204041808908da0b12033c13b013a019c537409d8276114c2358170813704ec04880530136025c1a183a100ba2d4c23586ce813702c404d8b530aae4cf446a890902761d1c02e95bf12b1026e048805306860e8200bc08516ba03b414480172b12145c2788180802f01b402e8b5314de2d3c1b8905c8023004400b8247120d02465af803b88a200ec5ae407f805e2c0201dc0b100fe235c48d8623007501fe2958b60807714ac01d87d30eca043439187290dea1bcc19880e501aa044448e403b80765634044403b80ba0dfc2ad81a90eca167c061810d016201ec238933d23ba0d2c46b88d311b619f434087a10f4e246c01d80b90432040ca4c809080f702c40ba8b5680d3082c029406788e205c2031c0eb0256163a02fc069039d012e17b83d2808b478c2b681568053010c014403d85d23ac2014c03d0052046c022803d009611c4096404b808a06a402e802901e20ce408986bb02a62a7464a86ed10b5011620a803d083214ac017845f022600a402e8339008a0fd4025843d05b629ac4f08053081a03ec22b8955071612646e3404b882a017419c84190a5601fc0854045815e00f420c804508ae1dd4222810501c600a419c80af007a1064235853d087a1aec7438a6b08421bb4a1c80fa808b00a419c803d083200bc22f8045081a05040aa816a808b4fb421e806d071207fa01ec029117e00f403380450c4e017c206844d009610542948a7e809700f445f80670052017c20687d100c610f4022844d23ce1b4422288250ace113c1fa865d02ce012c2104045813615248f381130b66018c03388bf0052017c03d8415082610840ae8523078a011204dc067005200f431385791c3e49cc015847307f633849039345041d019e0218067007a105415a802880cf0274089809b00523c7c1db84f50e1e11cc033409d8642047204dc0430136044c78f85290a463bb4795842d1e4a22fcaa58f2d0eda1c745ea8bdf0016139c3f4409ba90e00f203dc40d07ea155421e403d813a026c2b391e70226028c03180a5015e00a402f88bf007a027c098841300f6148c78f409f8aba14a4939409d813e044c45f803d00c602942aa809d026202bc014805f0af23c9204fc09d233e04c204ec043015e00a402f80a3022614a478f402981e21c44242812f022611bc04e8ae1117e2b6c29582ad19b62b1446b88d3005e246c4358ab5013e2b5c0478a5d005211a486287a106622a2497c82bd014e02541a8838b159d00a60978485013a2b8404782ad158a00bc55a8029014f0db494780aa8053027457088bf15b6121407887110226029c54e87a1025e11bc2958cdb20da01740478a5d00521ae4362802f156a234c435896512d202541c58acf025234ac1a940a780ba03c43638ad5025e1214388809d15c222fc56d808f14ba027c56b846f0a56336c46a932b15120bcc17c949903d62b6204fc12f01e21c44089809d15c222fc56d8485005e2ad423781a90d760cc40c68a5d00ba04bc07887110226027457088bf15b614ac24282ad158a34445698675013e11bc66d88d7123625d40d486bb09fa235499582f305f207ac14f8ad9292e049ca78409d813a03c4242812f01de14a42918ad515ae018c05381790826387c52e83c30f622b64239935715a6121c09f40ef813a03bc242812f08de03c4388811324a211cc8f08045808a489a077c12f013a121423780f10e22044c928847315a6029c1e18a4311362224204840701520edc71b40a78366041c28a953123321c142b385790951027656d812f01e21c44089852b090a06a43b2846f013a235c48d87d5014e21fc3d4818b0e45029e56d812f01e21c44089852b090a0ab4562802f156a06a43b2846f013a235448488d30faa19f40538a5d03a22b3c3a382c10dda1bcc56b80ef06da282402e8ad526e21534a1c8ad881df03bc04a40a795b604bc07887110a5612141568ac5005e2ad40d4876508de027446a89092656234c4b480a7159e09049f2803108f5029e2ad864b014e077c0b781a683171b0402e4187833e49f20aac8bf0ae605549fc41838c2200c20bfc2a10cad05f61fe8405097505de0d7850e82eb11c4a94417385a201720b8cf8300b905060a0860481b70cd406d416f8de21bbc4a040a790d61f6420b874719e21dec1608379014e1af49ac8699036105b6144828d03ae0754342416787361bec81d4165a75224ec01b939c82c7024c2e7839482c3) (ReplayFast.packedGroup 6 0x643998b63067e3e14084908501aa1db421f401980ba0064175926f096a125c27e80f6803301740e3800521222bec7bb810d043a49940ac4017800a4122006c05d001200640e380051586005c0064019800a420a00bc03d000a071c10e8e07084e100413c400d800a3de2004c00d00ba00140e380170006002402589f0802f003402e8033038e00142028c12801b071c02e8005002e0064001800d23f20fe47a7400d80060174202800c8033005c02e8019009e0fe401b4019838e00140be4017802e06f401f8003038e08bc2f5802f00ba001400c82eb008e38b42c38f2f1e36009c34080c1018a209c4158287007202f498293111e0e56241a382c9061a55f483e4047803a005c02e801905d60fc40de803f0006071c117820b0072011c276834308c24664395922a808f10140e381870806109c23b4019803a017400b8003008e00fc0e3822f00720062023c00515f6071c7168f4f16863ad201cc287052a41ec08a80c68033005c0de8018802f005c00e4019838e014a00bc05d002e17ec0e3822f050e00640fb82970482179c059869f0326079c1854019805e082c0e38f31185220ac9828827017a08dc02e8017006a08bc2f5803905d2019c0238037009a1a04988869b018a395cac4834705920c34abe83ed0031019e0e3805d002e00d411783f1080a41cc8124039801e0e74017820b038e3cc4614882b260a20bc404822f03ca01740028067008e00dc7188939007220a4317863105261c7c389824a80cf071c01a8053845e00141f8840520e6451a00bc5eb000a071c00b8c53157a384c1ae8b330941013e0028332809b001472d82e91d5d011e0029088807b001482f4037800a00f472e4033800a0f4c17d82e31c9900660028e5505d23aaa006c005038e3d3ca2383fd20262bda004c00505fa0032002c029038e011c00281c7046a08bc004804d06b60c6435285fb006e0a2c3da86e90e6221a400c91a31dd5002600281c7046a08bc18c8d03007e032c0048032809b007400281c7046a08bc357831923660d6c1348287052e1d8414a848d068606cc08b84f70075011692a84031e4500ee1698c8105a900e6043808b00f9007e1f79182800b00a4002801f0072071c622955f251e007201cc039044200140e3828c8073007c00281c7188a08bc0fa8039299637ec1ea40398072017200fc053003e071c117910d0e1d00e60e384ab0446151a004c7c70f890016002800929960d5c01d93e50196005401c915680770014004801f0066554c0294033a56217446818209009e1f1200fc1c7046a014a004c00500da007c0048319000a000c0e3803305ba30ac16686010d5900ce18c831b0196099c00180152406052c8ab87c7022a1ecc03785dd02b5002600480050196071c1518015003e041408f920311a20a5c143401f80a6002619e8032800b00ec01b86a5023a001400f81d9134200242a8811901c606cc04c401f8086001601d81c7023a1a9401b822f0f6a0c6405a801f0032033c1ab844103b21b9427c94130b02001414e403b807601740e3817f1c6e2bdc180821519be07041fe80fc8077017401d815f15ea101418090188077394c1808ef0806b0e0c0388f94802f0c044be40119a5a26bc952400f8022003c5a98579007622fc5af84510b3e479c01a8b5d034a017400b881f16ad003e259803b002222fc5af80b10b3e01340078b5d18ae01145aa89751242246443c88b1121200d42ae8553037613745ab813b090e419a022c0110b3e01140a28034808b02c40078b5d0c46004445f84b318ae0134022845108de00ec5af805314de1574083806706623224456925509be121c239851080cf3394008400f809a00443f180b108a2014c0d986d1068620940078b4d0baa2d441ec89d7095e2d52026c01100a614a428d8b5d021e2d52022c03b002222fc5af80530336011428d8b550686377a022c011117e2d7c02e86c90076066c05887d108a2317453781a50aba0dfc12f903f0ace2d5a01dc03b16a600442cf803501be017201dc0d9002200ec8cf8b5c807700442cf8035117e2d7c00b8b570aaa02c4311857924e6148c1288b54802f02c4008845100a636bc20987af16aa148c2db8a6316a20b1c4eb833d169900465ac801716ba00441b6807f01220e3c537805d071604ec82e8b5308a202c43ec81290b0611c40d4802f00a6188c29584230eea235c4698b4d123621ac19e816503f20ac45aa91df007613fca648b57071a125402280312061011621b87f5083640aa01dc0b116b211440d4801716ba14ac21188d71236188c02e84710fb22d548ef82f92a5d005e00b814316bd005e029801701b2110200bc76500fe00445ac801707121144058847114de1f641b68d3516ae156c01d93fb008a15b401880e7205d00ee5ac80b10fb21144238807f00221d9400b838914de156c1b6865902f6048c69a8b5719d2235448488d7115e234c02e8b5312b214943d08dcb090e3d0c0a38b50802f00bc033401196b2004401d876500a600bc1a1806702d229bc00b8b53009a02c4228847100ba0dfc36480df00f60e8c78a8a85126a4a9421491c6809b00445ac803b00a60d0c03f8765005e019c3818c4f042e05b200bcb59002200ec03f8765005e019c029834326be005c0268703189e11049a380f3135e0da2026cb59002200ec5a6806900a6))) (q (ReplayFast.packedGroup 6 0x54011800b2a96000c1d38e090466005c387400b80020034005822b003e009400681d70012005400d401f801a002c11581d70002002400a8857003701b409a400b8002003402e828903ae00241198013037a009400c83b905e6002c085805b003d006600a8ca1005a005a009c85715ee0bcc73f400d851a000600480150002003400c81d72b0a0a0438780072ace06f4213818f0036004c044808a80370024000800d0032075c387855f0056552c1dc8007084e0a04ac280150046042c89f876d268e40a425b81a1012202045f9401980020012009c02300b10036117800d001200540eb828100ce0004011809107710036004800304650006004800d0002004c0eb9585050200d403881bd1941004e000800f8012005411a805f037a32840074001801a0024011822f050201c40098001012200fc20083ff1e59004e004822f004600341408071002606f4ab381d7084e0144010801b01220062010c07500a9006e011801b001200541ca80591fce123c02440199f8249f4791927b05de48f2009c09115ed003600480150046000c372823309d2328403880eb00d100260118019001a0024ab384eb00264f840108007005e22fc013808a805f00642b1801903ae0024ab38013004a4f840ea813480430064004956700264f8400684e509d607540eb80210db200e4218805100ca00ba01cc8bf0512008c3218073015a009c027402f801a002400c9567004222fc00993e109ca13ac0118051005e009e01b8079006614ac2ac402581060c0a010c01903ae07540049567001a139400982890046382400b93e100860034004801903ae0754ab384e500260a240118e09002e4f8421380510042009401740179942525c01380ac802700640049567001a13940ea81d700460a2c0098007084e005c45f86d90062126c06b845a802f004c0048023001a0a2c00c82812ace07540eb86e30d4204741158077002e006c01d40138012008c00680190502559c27284eb03aa01c400d8ca1008a004c13885b30175005e00b803880273824213804704e202ec0d985888013003400c802307e61c3c00988bf001200c42c18785088e09f2009c019001a012c0098857045607540eb80230dca07a42c281348097003400c802304660fcc3878ce111662dc4219847300961e1428b827c8097008c01dc0bb04e1004e006801903ae008c14083f30e1e01c400d8013001222fc0f440138f1609c42d680ba801b00640ea81d7001a047411580132ace4f844e5803b008704d4181403b8032004c006956713964f8408e822b03aa075c213813500430f4c025807f0129004e00c811d001a017407a8307002608ac0ea81d700fa01ec029804f25ce02b2006c01905020474006800700e200ecab3822b06620174011804500860e240108e1f017501160118033117e1d642c1803700f214ac7ac90fb02923f82021c00700e2008c19e808c807f011493d400d803200ecab3811d04560a040ea81d700ba109c216836f010a0cc41408023001a0e2c1c48021017616bc2c4400d80664b9c043800d007e023445f80370a561dd475080ae80770064140870f00e2004e57b80230122023c27d8012806b0a0401182330e1e2bdca4b92a700e20184158402f809a0c240174021802600cc03c806f02f24fb401b4019846a0174143805f045e001402b9497003201ac2fd8035194200b42c64019850e0c648d9801905aa00ec35480208047010c1a180228107012c1e98095084e01fe8e78f8f05de46da011c02304a608cc08084410e1e0e9c06840238046024c0a782b700fe02fc0414093846a094c11981010e1e11041d38ca080330b4c04b80188073024c6368162801f00e40074061851e0582002c00500c1004e1478012812f0a3c21c4091851e0432046c28f0299022e09e800e811307f40074087851e04ea042c133001d020e821800e81030ef4007407f8d62003a03ec695001d01ee165800e80f30a3c09240778946003a038c9db001d01be147810880d341ec007406781ba003a012c28f0049017e002820080b30a3c07b40539392003a027ca47001d0136a5b800e808f0a3c074403f851e039200dc28f003500f614780e0806f0a3c0644033851e030a017c29f001d00b6122800e804f090c00740198482003a00bc57f1816062402c8176801b14dc2df40098e1e060c1f94005800a00a2003d123033a04dc89183e707fe3be2002c1c7046a00340e3800900060484017805d041600140038efb1cfa00641fb8017038e001473e80a907f63e9c6d8842906c1005e02e80090006001c0e38005002e39f200cc0051ea5001e004820b00ba00340018015000a071c00391f91c5a337c25980d3019a0712003c20b005e00340048003038e048467a81cf105e20243ff805d000a071c00c83fb000e300200cccf5039e20bc40487ff0031005e006820b00ba0024001802f038e048467a81cf105e20243ff801707f6006600c80078152001a00cc0051ee5005e004820b00ba00340018015038e04840178005288e30047e6840f015212f425984d921550026006805d001200140e3803d0b3a0fec561400d80ba002400680030032005c00e4019800a425a00bc05d001200340018017037a00fc0e3822f00720064276834308c24664395401980ba002400b802f0416071c0029091005a017c41388a31f9e) (q (ReplayFast.packedGroup 3 0x4aa5870f000a0a240048001000608cc00a949719c2015c30c801125f202dc95980cd2a3a0062002c0090002000caa5800b0e1d000600080050f2a0034007870f085a001a007c001011e22fc0048015051a075c2af83f3001e00c422481150f95003600080050f2a0174004828d03ae157c0094005800222fc0048015001a1c3c00280070142559c2168a3d00c50036000838b06da017445f808f0012008c0058331001a075c1408071006601e4043803720ba14ac01e800f037a157c9ce833d26ae0542007c8bf07e6010428b400d801e08ba005c001071608cca4b800f05620a0495340018002003414481d70012) (ReplayFast.packedGroup 0 0xe80290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35717 : (runProg 6 (evenMask 217) (s35717,get4 s35717 0) p35717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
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
  intro h24 h32 h36 h68 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7115 u116 116),(R u1 Z4 1)⟩,⟨Z964,Z4781,(R (R Z7760 u108 108) u116 116),Z964⟩,⟨(R u36 Z1836 36),Z5824,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z6680 u108 108) u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R Z272 u38 38),Z3635,(R Z7235 u116 116),(R Z272 u38 38)⟩,⟨Z1107,Z5134,(R Z7850 u116 116),Z1107⟩,⟨(R u102 Z2072 102),(R (R Z6022 u68 68) u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u24 Z2872 24),(R Z6764 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3827,(R Z7392 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1308,(R (R Z5316 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2193,Z6232,Z2193,Z2193⟩,⟨(R u127 Z3050 127),(R Z6859 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4325 u32 32) u96 96),(R Z7655 u108 108),(R u15 Z737 15)⟩,⟨Z1520,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1520,Z1520⟩,⟨Z2390,(R Z6560 u116 116),Z2390,Z2390⟩,⟨Z3210,(R (R Z6979 u70 70) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,Z7136,(R u65 Z31 65)⟩,⟨Z986,Z4834,(R Z7780 u118 118),Z986⟩,⟨(R u102 Z1906 102),Z5848,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u36 Z2661 36),(R Z6706 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z349,Z3688,Z7256,Z349⟩,⟨Z1181,Z5181,Z1181,Z1181⟩,⟨Z2113,(R (R Z6092 u70 70) u116 116),Z2113,Z2113⟩,⟨(R u113 Z2943 113),(R (R Z6788 u68 68) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3863,(R Z7472 u118 118),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1376,(R (R Z5372 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2248,Z6323,Z2248,Z2248⟩,⟨Z3091,(R (R (R Z6876 u68 68) u108 108) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4472 u32 32) u96 96),(R Z7687 u118 118),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5607 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2465,(R Z6592 u116 116),Z2465,Z2465⟩,⟨(R u63 Z3237 63),(R Z7000 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R (R Z7164 u108 108) u116 116),(R u65 Z71 65)⟩,⟨Z1051,Z4885,(R (R Z7815 u116 116) u118 118),Z1051⟩,⟨Z2002,Z5870,Z2002,Z2002⟩,⟨(R u113 Z2744 113),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3738,(R (R Z7285 u108 108) u118 118),(R u1 Z414 1)⟩,⟨Z1242,Z5205,Z1242,Z1242⟩,⟨Z2143,Z6147,Z2143,Z2143⟩,⟨Z2978,(R Z6822 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z660 79),Z3886,(R Z7594 u116 116),(R u79 Z660 79)⟩,⟨(R u76 Z1430 76),Z5414,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2343,(R Z6430 u108 108),Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R Z6900 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4546 u32 32) u96 96),Z7714,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1762 u100 100),(R (R Z5726 u32 32) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2518 49),(R Z6623 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3574,Z7191,(R Z162 u12 12)⟩,⟨(R u24 Z1079 24),Z5069,(R Z7832 u118 118),(R u24 Z1079 24)⟩,⟨(R u36 Z2036 36),(R Z5994 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2824 63),(R (R Z6745 u68 68) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z480 u12 12),Z3765,(R Z7351 u118 118),(R Z480 u12 12)⟩,⟨Z1292,(R (R Z5267 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2168,Z6198,Z2168,Z2168⟩,⟨Z3008,(R Z6838 u68 68),Z3008,Z3008⟩⟩,⟨⟨Z716,Z4173,(R Z7627 u116 116),Z716⟩,⟨Z1490,Z5484,Z1490,Z1490⟩,⟨(R Z2370 u38 38),Z6534,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3166 127),(R Z6935 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4701,(R Z7736 u108 108),(R Z914 u90 90)⟩,⟨(R u36 Z1820 36),(R (R Z5743 u32 32) u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2540 113),Z6652,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z7063 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z7120,(R u1 Z12 1)⟩,⟨Z969,Z4793,(R Z7764 u118 118),Z969⟩,⟨(R u36 Z1843 36),Z5831,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2597 49),(R Z6686 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3654,Z7239,(R u15 Z309 15)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5143 u32 32) u96 96),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2084,(R Z6062 u70 70),Z2084,Z2084⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6769 u68 68),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z3837,(R Z7431 u116 116),(R u79 Z550 79)⟩,⟨Z1313,(R Z5336 u90 90),Z1313,Z1313⟩,⟨Z2212,(R Z6276 u108 108),Z2212,Z2212⟩,⟨(R u127 Z3061 127),(R (R Z6864 u68 68) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4357,Z7667,(R u79 Z744 79)⟩,⟨Z1534,(R Z5573 u90 90),Z1534,Z1534⟩,⟨(R u102 Z2394 102),Z6566,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3219,(R Z6983 u70 70),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7144,(R u1 Z36 1)⟩,⟨Z994,(R (R Z4851 u32 32) u96 96),(R (R Z7789 u108 108) u118 118),Z994⟩,⟨(R u102 Z1952 102),Z5855,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u36 Z2667 36),(R Z6712 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u24 Z365 24),Z3704,(R Z7263 u118 118),(R u24 Z365 24)⟩,⟨(R u24 Z1188 24),Z5185,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2130,Z6103,Z2130,Z2130⟩,⟨(R u113 Z2953 113),(R Z6808 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3874,(R Z7483 u116 116),(R u15 Z621 15)⟩,⟨Z1389,Z5399,Z1389,Z1389⟩,⟨(R u36 Z2256 36),Z6335,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3095,(R Z6880 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4528 u32 32) u96 96),Z7693,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5657 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,Z6603,Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R (R Z7013 u70 70) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,Z7169,(R u1 Z92 1)⟩,⟨Z1058,Z4891,Z7819,Z1058⟩,⟨Z2010,(R Z5942 u116 116),Z2010,Z2010⟩,⟨Z2762,(R Z6732 u68 68),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z437 65),Z3745,Z7289,(R u65 Z437 65)⟩,⟨Z1261,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1261,Z1261⟩,⟨Z2147,(R Z6152 u108 108),Z2147,Z2147⟩,⟨Z2984,(R (R Z6826 u68 68) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z689,Z3991,(R Z7602 u116 116),Z689⟩,⟨Z1452,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1452,Z1452⟩,⟨Z2348,(R Z6440 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3136 63),(R Z6907 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z875,(R (R Z4550 u32 32) u96 96),(R Z7720 u116 116),Z875⟩,⟨(R u36 Z1772 36),(R (R Z5730 u32 32) u96 96),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2527 113),Z6631,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R Z7035 u70 70) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3587,(R Z7197 u108 108),(R u1 Z213 1)⟩,⟨Z1085,Z5083,(R Z7837 u116 116),Z1085⟩,⟨Z2040,(R Z6000 u68 68),Z2040,Z2040⟩,⟨(R u127 Z2840 127),(R Z6749 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z486 76),Z3774,(R Z7374 u116 116),(R u76 Z486 76)⟩,⟨Z1296,Z5294,Z1296,Z1296⟩,⟨Z2172,Z6208,Z2172,Z2172⟩,⟨(R Z3016 u90 90),(R (R Z6843 u68 68) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4211 u32 32) u96 96),Z7633,(R Z721 u70 70)⟩,⟨Z1497,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1497,Z1497⟩,⟨Z2377,Z6540,Z2377,Z2377⟩,⟨Z3183,(R (R Z6943 u70 70) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z934,Z4755,Z7740,Z934⟩,⟨(R u36 Z1824 36),(R (R Z5747 u32 32) u96 96),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2544 49),Z6659,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R Z7080 u118 118),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R Z7126 u118 118),(R u65 Z20 65)⟩,⟨Z974,Z4798,(R Z7768 u118 118),Z974⟩,⟨(R Z1892 u38 38),Z5835,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6691 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3666,Z7244,(R u79 Z331 79)⟩,⟨(R u24 Z1130 24),(R (R Z5147 u32 32) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2096,(R Z6071 u70 70),Z2096,Z2096⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6775 u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z3848,Z7444,(R u79 Z557 79)⟩,⟨Z1363,(R (R Z5352 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2237 u108 108),Z6310,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,(R Z6868 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4379 u32 32) u90 90) u96 96),Z7672,(R u79 Z748 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5587 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6572,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,(R (R Z6989 u70 70) u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7155 u116 116),(R u1 Z40 1)⟩,⟨(R (R Z1020 u68 68) u116 116),(R (R Z4855 u32 32) u96 96),(R Z7795 u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5859,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u49 Z2705 49),(R (R Z6718 u68 68) u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z375,Z3713,(R Z7273 u108 108),Z375⟩,⟨(R u24 Z1195 24),Z5191,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨Z2961,(R (R Z6813 u68 68) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z645 79),Z3878,Z7571,(R u79 Z645 79)⟩,⟨Z1394,Z5404,Z1394,Z1394⟩,⟨Z2312,(R Z6342 u118 118),Z2312,Z2312⟩,⟨Z3110,(R Z6884 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4536 u32 32) u96 96),Z7701,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5661 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2501 u108 108),(R Z6610 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7019 u70 70) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z7177,(R u65 Z127 65)⟩,⟨Z1070,Z4898,(R (R Z7824 u108 108) u116 116),Z1070⟩,⟨Z2022,(R Z5959 u68 68),Z2022,Z2022⟩,⟨(R Z2776 u38 38),(R Z6737 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z449 65),Z3756,Z7296,(R u65 Z449 65)⟩,⟨Z1280,Z5255,Z1280,Z1280⟩,⟨Z2151,(R Z6159 u116 116),Z2151,Z2151⟩,⟨Z2990,(R Z6830 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z695,Z4018,Z7612,Z695⟩,⟨Z1470,(R (R Z5456 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2354,Z6495,Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z888,Z4638,(R Z7726 u108 108),Z888⟩,⟨Z1808,(R (R Z5735 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u113 Z2531 113),Z6640,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z7044,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3595,Z7220,(R u65 Z238 65)⟩,⟨(R u24 Z1089 24),Z5099,(R Z7842 u118 118),(R u24 Z1089 24)⟩,⟨Z2050,(R Z6008 u68 68),Z2050,Z2050⟩,⟨(R u127 Z2849 127),(R Z6754 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z498 76),Z3795,Z7379,(R u76 Z498 76)⟩,⟨Z1300,Z5301,Z1300,Z1300⟩,⟨Z2182,(R Z6216 u108 108),Z2182,Z2182⟩,⟨(R u63 Z3023 63),(R Z6847 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4269 u32 32) u96 96),(R Z7641 u118 118),(R u15 Z727 15)⟩,⟨Z1506,(R Z5531 u90 90),Z1506,Z1506⟩,⟨Z2381,Z6547,Z2381,Z2381⟩,⟨Z3196,(R Z6960 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z943,Z4764,(R Z7751 u116 116),Z943⟩,⟨(R u36 Z1828 36),(R (R Z5751 u32 32) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2548 49),(R Z6667 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3322,(R Z7102 u108 108),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R Z7132 u108 108),(R u65 Z25 65)⟩,⟨Z980,Z4810,Z7775,Z980⟩,⟨Z1897,Z5843,Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6700,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3682,Z7248,(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),Z5169,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2108,(R (R Z6084 u70 70) u108 108),Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z6781 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3859,(R Z7459 u118 118),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1369,(R (R Z5368 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2243,Z6316,Z2243,Z2243⟩,⟨Z3085,(R (R Z6872 u68 68) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4428 u32 32) u96 96),(R Z7681 u108 108),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5603 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6584 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6995 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7159,(R u1 Z44 1)⟩,⟨Z1025,Z4879,(R Z7808 u108 108),Z1025⟩,⟨Z1978,Z5865,Z1978,Z1978⟩,⟨(R u49 Z2719 49),(R (R Z6722 u68 68) u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3722,Z7279,(R (R Z403 u70 70) u88 88)⟩,⟨(R u24 Z1205 24),Z5201,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2139,Z6139,Z2139,Z2139⟩,⟨Z2969,(R Z6818 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z656 79),Z3882,(R Z7583 u108 108),(R u79 Z656 79)⟩,⟨Z1409,Z5409,Z1409,Z1409⟩,⟨Z2327,Z6410,Z2327,Z2327⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6896 u70 70) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4540 u32 32) u96 96),Z7708,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1726 36),Z5689,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2505 u108 108),(R Z6618 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7026 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3566,Z7184,(R Z139 u68 68)⟩,⟨Z1075,Z4902,(R Z7828 u118 118),Z1075⟩,⟨Z2028,(R Z5966 u68 68),Z2028,Z2028⟩,⟨Z2806,(R Z6741 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z459,Z3761,(R Z7329 u116 116),Z459⟩,⟨(R Z1286 u90 90),(R (R Z5263 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2155,Z6176,Z2155,Z2155⟩,⟨Z2997,(R (R Z6834 u68 68) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z707,Z4038,(R Z7623 u108 108),Z707⟩,⟨Z1479,(R (R Z5460 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2361,(R Z6514 u108 108),Z2361,Z2361⟩,⟨(R u127 Z3162 127),(R (R Z6927 u70 70) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z906,Z4678,(R Z7731 u116 116),Z906⟩,⟨(R Z1814 u100 100),(R (R Z5739 u32 32) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2535 113),(R Z6646 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z7049,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z258,Z3613,Z7227,Z258⟩,⟨Z1093,(R Z5111 u90 90),(R (R (R Z7846 u108 108) u116 116) u118 118),Z1093⟩,⟨Z2064,(R Z6016 u68 68),Z2064,Z2064⟩,⟨Z2859,(R Z6760 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z512,Z3814,(R Z7385 u116 116),Z512⟩,⟨Z1304,Z5309,Z1304,Z1304⟩,⟨(R Z2186 u108 108),(R Z6223 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z6853 u68 68) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4286,(R Z7649 u116 116),(R u15 Z732 15)⟩,⟨Z1510,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1510,Z1510⟩,⟨(R u102 Z2385 102),Z6555,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3200,(R (R Z6969 u70 70) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z951,Z4768,(R Z7756 u116 116),Z951⟩,⟨(R u36 Z1832 36),Z5819,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2567,(R Z6675 u108 108),Z2567,Z2567⟩,⟨Z3327,Z7108,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R Z7116 u118 118),(R u1 Z6 1)⟩,⟨Z965,(R Z4785 u90 90),(R (R Z7761 u108 108) u118 118),Z965⟩,⟨(R u36 Z1837 36),Z5825,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2594,(R (R Z6682 u108 108) u118 118),Z2594,Z2594⟩⟩,⟨⟨(R Z273 u38 38),Z3637,(R Z7236 u118 118),(R Z273 u38 38)⟩,⟨(R (R Z1123 u70 70) u88 88),(R (R Z5140 u32 32) u96 96),(R (R Z7852 u116 116) u118 118),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2076,(R (R Z6024 u68 68) u118 118),Z2076,Z2076⟩,⟨(R u24 Z2875 24),(R Z6766 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3828,(R (R Z7395 u116 116) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1310,Z5323,Z1310,Z1310⟩,⟨Z2203,Z6256,Z2203,Z2203⟩,⟨(R u127 Z3051 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4326 u32 32) u96 96),(R Z7657 u116 116),(R u15 Z741 15)⟩,⟨(R Z1521 u32 32),(R Z5561 u90 90),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u102 Z2391 102),(R Z6562 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3213,(R (R Z6980 u70 70) u118 118),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7137,(R u65 Z32 65)⟩,⟨(R u24 Z987 24),Z4837,Z7781,(R u24 Z987 24)⟩,⟨(R u102 Z1907 102),Z5849,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u36 Z2664 36),(R Z6707 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z353,Z3697,Z7258,Z353⟩,⟨(R u24 Z1183 24),Z5182,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2119,(R (R Z6094 u70 70) u118 118),Z2119,Z2119⟩,⟨(R u113 Z2946 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z618,Z3866,(R Z7479 u108 108),Z618⟩,⟨Z1382,Z5393,Z1382,Z1382⟩,⟨(R u36 Z2250 36),Z6324,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3092,(R (R Z6877 u68 68) u108 108),Z3092,Z3092⟩⟩,⟨⟨Z758,(R (R Z4524 u32 32) u96 96),Z7688,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5628,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2475,(R Z6594 u118 118),Z2475,Z2475⟩,⟨(R u63 Z3238 63),(R (R Z7004 u70 70) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3525,(R (R Z7165 u108 108) u118 118),(R (R Z87 u68 68) u70 70)⟩,⟨Z1052,Z4886,(R Z7816 u116 116),Z1052⟩,⟨Z2004,Z5871,Z2004,Z2004⟩,⟨(R u113 Z2745 113),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,(R Z7286 u108 108),(R u1 Z415 1)⟩,⟨Z1247,Z5207,Z1247,Z1247⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨Z2979,(R Z6823 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z669,(R (R Z3930 u32 32) u96 96),(R Z7595 u118 118),Z669⟩,⟨(R u76 Z1440 76),Z5415,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2344,(R Z6431 u108 108),Z2344,Z2344⟩,⟨(R u63 Z3126 63),(R Z6902 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4547 u32 32) u96 96),(R Z7715 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R (R Z5727 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z6624 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R (R Z7031 u70 70) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z194,Z3575,Z7192,Z194⟩,⟨(R u24 Z1080 24),Z5072,(R Z7833 u108 108),(R u24 Z1080 24)⟩,⟨(R u36 Z2037 36),(R Z5996 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2826 63),(R (R Z6746 u68 68) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z481 u12 12),Z3769,Z7352,(R Z481 u12 12)⟩,⟨Z1293,Z5288,Z1293,Z1293⟩,⟨Z2169,Z6203,Z2169,Z2169⟩,⟨(R Z3013 u90 90),(R Z6839 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4198 u90 90),(R (R Z7630 u116 116) u118 118),(R Z718 u70 70)⟩,⟨Z1494,Z5486,Z1494,Z1494⟩,⟨(R Z2374 u38 38),Z6536,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3175,(R Z6936 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R Z915 u90 90),Z4710,Z7737,(R Z915 u90 90)⟩,⟨(R u36 Z1821 36),(R (R Z5744 u32 32) u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2541,(R Z6654 u108 108),Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z7065 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7121,(R u1 Z15 1)⟩,⟨Z970,Z4795,Z7765,Z970⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨(R u49 Z2598 49),(R Z6687 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3656,Z7240,(R u15 Z314 15)⟩,⟨(R (R Z1127 u70 70) u118 118),(R (R Z5144 u32 32) u96 96),(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2089,(R Z6063 u70 70),Z2089,Z2089⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6771 u68 68),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z3843,(R Z7432 u118 118),(R u79 Z551 79)⟩,⟨Z1314,(R Z5337 u90 90),Z1314,Z1314⟩,⟨Z2214,Z6280,Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z6865 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4359,(R Z7668 u108 108),(R u79 Z745 79)⟩,⟨Z1535,(R Z5577 u90 90),Z1535,Z1535⟩,⟨Z2397,Z6567,Z2397,Z2397⟩,⟨Z3222,(R Z6984 u70 70),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7149 u116 116),(R u1 Z37 1)⟩,⟨Z998,(R (R Z4852 u32 32) u96 96),(R Z7790 u108 108),Z998⟩,⟨(R u102 Z1955 102),Z5856,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2669,(R (R Z6713 u68 68) u70 70),Z2669,Z2669⟩⟩,⟨⟨Z366,Z3706,Z7264,Z366⟩,⟨(R u24 Z1189 24),Z5187,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2131,Z6104,Z2131,Z2131⟩,⟨(R u113 Z2955 113),(R Z6809 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3875,(R (R Z7486 u116 116) u118 118),(R u15 Z622 15)⟩,⟨Z1390,Z5400,Z1390,Z1390⟩,⟨(R u36 Z2259 36),Z6336,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3096,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4529 u32 32) u96 96),(R Z7694 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5658 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2479,Z6604,Z2479,Z2479⟩,⟨(R u63 Z3244 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3543,(R (R Z7170 u116 116) u118 118),(R u1 Z103 1)⟩,⟨Z1063,Z4894,(R Z7820 u116 116),Z1063⟩,⟨Z2013,(R (R Z5954 u68 68) u70 70),Z2013,Z2013⟩,⟨Z2764,(R Z6733 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3746,(R (R Z7290 u116 116) u118 118),(R u65 Z440 65)⟩,⟨Z1273,(R Z5231 u90 90),Z1273,Z1273⟩,⟨Z2148,Z6155,Z2148,Z2148⟩,⟨Z2986,(R (R Z6827 u68 68) u118 118),Z2986,Z2986⟩⟩,⟨⟨Z690,(R Z3996 u90 90),Z7604,Z690⟩,⟨Z1466,(R Z5430 u90 90),Z1466,Z1466⟩,⟨Z2349,(R Z6476 u108 108),Z2349,Z2349⟩,⟨(R u63 Z3137 63),(R Z6908 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z885,(R (R Z4551 u32 32) u96 96),(R Z7723 u108 108),Z885⟩,⟨Z1782,(R (R Z5731 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2528 113),Z6632,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3589,(R Z7199 u116 116),(R u65 Z232 65)⟩,⟨Z1086,Z5084,Z7839,Z1086⟩,⟨(R u36 Z2047 36),(R Z6002 u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2841 127),(R Z6751 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z489 76),Z3778,(R Z7375 u118 118),(R u76 Z489 76)⟩,⟨Z1297,Z5296,Z1297,Z1297⟩,⟨Z2179,Z6212,Z2179,Z2179⟩,⟨(R Z3017 u90 90),(R Z6844 u68 68),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z722 u70 70),Z4241,Z7636,(R Z722 u70 70)⟩,⟨Z1499,(R Z5520 u90 90),Z1499,Z1499⟩,⟨Z2378,Z6543,Z2378,Z2378⟩,⟨Z3189,(R (R Z6944 u70 70) u118 118),Z3189,Z3189⟩⟩,⟨⟨Z935,(R (R Z4757 u32 32) u96 96),(R Z7745 u116 116),Z935⟩,⟨(R u36 Z1825 36),(R (R Z5748 u32 32) u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2545 49),Z6660,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7127,(R u65 Z21 65)⟩,⟨(R u24 Z975 24),(R Z4799 u90 90),(R Z7771 u108 108),(R u24 Z975 24)⟩,⟨(R Z1893 u38 38),Z5838,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6692 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3668,(R Z7245 u116 116),(R u79 Z334 79)⟩,⟨Z1155,Z5166,Z1155,Z1155⟩,⟨Z2104,(R Z6075 u70 70),Z2104,Z2104⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z6776 u68 68) u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z594 76),Z3849,(R Z7450 u116 116),(R u76 Z594 76)⟩,⟨Z1364,(R (R Z5365 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2238 u108 108),Z6311,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3079,(R (R Z6869 u68 68) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z7678 u108 108),(R u79 Z749 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6576,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u118 118),(R (R Z6990 u70 70) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7156 u118 118),(R u1 Z41 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4856 u32 32) u96 96),(R Z7798 u108 108),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5862,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u49 Z2706 49),(R (R Z6719 u68 68) u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z3716,(R Z7275 u116 116),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R u24 Z1198 24),Z5192,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2136,Z6131,Z2136,Z2136⟩,⟨Z2965,(R (R Z6815 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z646 79),Z3879,(R Z7576 u118 118),(R u79 Z646 79)⟩,⟨Z1396,Z5405,Z1396,Z1396⟩,⟨Z2318,(R Z6344 u118 118),Z2318,Z2318⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6889 u70 70),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4537 u32 32) u96 96),(R Z7702 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5662 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2502 u108 108),(R Z6611 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3250 127),(R (R Z7020 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7178,(R u65 Z128 65)⟩,⟨Z1071,Z4899,(R (R Z7825 u108 108) u118 118),Z1071⟩,⟨Z2024,(R Z5960 u68 68),Z2024,Z2024⟩,⟨(R Z2777 u38 38),(R Z6738 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3758,Z7300,(R u65 Z450 65)⟩,⟨(R Z1282 u90 90),(R (R Z5260 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2152,(R Z6160 u116 116),Z2152,Z2152⟩,⟨Z2991,(R Z6831 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z697,Z4032,(R Z7613 u108 108),Z697⟩,⟨Z1471,(R (R Z5457 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2355,Z6503,Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R (R Z6915 u70 70) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z889,Z4652,(R Z7727 u116 116),Z889⟩,⟨Z1811,(R (R Z5736 u32 32) u96 96),Z1811,Z1811⟩,⟨(R u113 Z2532 113),(R Z6642 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z7046,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3596,(R Z7222 u108 108),(R u65 Z239 65)⟩,⟨(R u24 Z1090 24),(R (R (R Z5104 u32 32) u90 90) u96 96),(R (R Z7843 u108 108) u116 116),(R u24 Z1090 24)⟩,⟨(R u102 Z2058 102),(R (R Z6010 u68 68) u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2850 127),(R Z6755 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z500 76),Z3810,(R Z7380 u116 116),(R u76 Z500 76)⟩,⟨Z1301,Z5304,Z1301,Z1301⟩,⟨(R Z2183 u108 108),Z6219,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6849 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4270 u32 32) u96 96),Z7642,(R u15 Z728 15)⟩,⟨Z1507,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1507,Z1507⟩,⟨(R u102 Z2382 102),Z6548,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,(R Z6961 u70 70),Z3197,Z3197⟩⟩,⟨⟨Z948,Z4765,(R Z7752 u118 118),Z948⟩,⟨(R u36 Z1829 36),(R (R Z5752 u32 32) u96 96),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2549 49),(R Z6668 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R Z7104 u116 116),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,Z7133,(R u65 Z26 65)⟩,⟨(R u24 Z981 24),Z4812,(R Z7777 u108 108),(R u24 Z981 24)⟩,⟨(R u102 Z1899 102),Z5844,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2645 u116 116),(R (R Z6702 u116 116) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3683,(R Z7252 u108 108),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5174,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,(R Z6087 u70 70),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R Z6783 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3860,(R Z7465 u116 116),(R (R u76 Z614 76) u108 108)⟩,⟨Z1370,(R (R Z5369 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u36 Z2244 36),Z6319,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3086,(R Z6873 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4469 u32 32) u96 96),(R Z7683 u118 118),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5604 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6587,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z6996 u70 70) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R Z7161 u118 118),(R u1 Z45 1)⟩,⟨Z1044,Z4880,(R (R Z7809 u108 108) u116 116),Z1044⟩,⟨Z1989,Z5867,Z1989,Z1989⟩,⟨(R u113 Z2738 113),(R (R Z6724 u68 68) u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3724,Z7282,(R (R Z404 u68 68) u88 88)⟩,⟨(R (R u24 Z1208 24) u32 32),Z5202,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2140,Z6140,Z2140,Z2140⟩,⟨Z2972,(R Z6819 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z657 79),Z3883,Z7584,(R u79 Z657 79)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5411,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2328,Z6412,Z2328,Z2328⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6897 u70 70),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4542 u32 32) u96 96),(R Z7709 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),Z5699,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2510 49),(R Z6619 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R (R Z7027 u70 70) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3569,(R Z7185 u116 116),(R u36 Z148 36)⟩,⟨Z1076,Z5057,Z7829,Z1076⟩,⟨Z2029,(R Z5982 u68 68),Z2029,Z2029⟩,⟨(R u63 Z2811 63),(R Z6742 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z465,Z3762,Z7343,Z465⟩,⟨Z1287,(R (R Z5264 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2156,Z6194,Z2156,Z2156⟩,⟨Z3002,(R Z6835 u68 68),Z3002,Z3002⟩⟩,⟨⟨Z709,Z4048,(R (R Z7624 u108 108) u116 116),Z709⟩,⟨Z1480,(R (R Z5461 u32 32) u96 96),Z1480,Z1480⟩,⟨Z2364,(R Z6515 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4680,(R Z7732 u118 118),(R Z911 u90 90)⟩,⟨(R Z1815 u100 100),(R (R Z5740 u32 32) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2536 113),(R Z6647 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R Z7050 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z261,Z3620,Z7228,Z261⟩,⟨Z1094,(R Z5114 u90 90),(R (R Z7847 u108 108) u116 116),Z1094⟩,⟨Z2065,(R (R Z6018 u68 68) u116 116),Z2065,Z2065⟩,⟨Z2860,(R (R Z6761 u68 68) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z524 15),Z3816,(R Z7388 u108 108),(R u15 Z524 15)⟩,⟨Z1305,Z5310,Z1305,Z1305⟩,⟨(R Z2188 u108 108),(R Z6224 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6854 u68 68) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4290,(R Z7650 u118 118),(R u15 Z733 15)⟩,⟨Z1517,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1517,Z1517⟩,⟨Z2386,Z6556,Z2386,Z2386⟩,⟨Z3201,(R Z6972 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z952,(R (R Z4773 u32 32) u96 96),(R Z7757 u118 118),Z952⟩,⟨(R u36 Z1833 36),Z5820,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2575 113),(R Z6676 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,Z7110,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z7117,(R u1 Z7 1)⟩,⟨Z966,(R (R Z4788 u32 32) u96 96),(R Z7762 u108 108),Z966⟩,⟨(R u36 Z1838 36),Z5827,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2595 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z300,Z3639,Z7237,Z300⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5141 u32 32) u96 96),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2081 u100 100),(R Z6028 u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u24 Z2878 24),(R Z6767 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3829,(R Z7396 u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1311,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1311,Z1311⟩,⟨Z2204,Z6264,Z2204,Z2204⟩,⟨(R u127 Z3056 127),(R (R Z6861 u68 68) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4327 u32 32) u96 96),Z7659,(R u79 Z742 79)⟩,⟨(R Z1524 u32 32),(R Z5562 u90 90),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u102 Z2392 102),(R Z6563 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3215,(R Z6981 u70 70),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7140 u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z988 24),(R (R Z4838 u32 32) u96 96),(R Z7787 u108 108),(R u24 Z988 24)⟩,⟨Z1923,Z5850,Z1923,Z1923⟩,⟨Z2665,(R Z6708 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u24 Z359 24),Z3701,(R Z7260 u108 108),(R u24 Z359 24)⟩,⟨(R u24 Z1185 24),Z5183,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2121,(R (R Z6095 u70 70) u118 118),Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R (R Z6791 u68 68) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3868,(R (R Z7480 u108 108) u116 116),(R u15 Z619 15)⟩,⟨Z1383,Z5397,Z1383,Z1383⟩,⟨(R u36 Z2253 36),(R Z6330 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3093,(R (R Z6878 u68 68) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4525 u32 32) u96 96),Z7690,(R u15 Z760 15)⟩,⟨Z1659,(R (R Z5655 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2476,(R Z6596 u118 118),Z2476,Z2476⟩,⟨(R u63 Z3239 63),(R (R Z7006 u70 70) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R Z7166 u108 108),Z88⟩,⟨Z1053,Z4888,(R Z7817 u118 118),Z1053⟩,⟨Z2006,Z5872,Z2006,Z2006⟩,⟨(R Z2750 u118 118),(R (R Z6730 u68 68) u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3741,(R Z7287 u116 116),(R u1 Z426 1)⟩,⟨Z1259,(R (R Z5211 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2145,(R Z6150 u108 108),Z2145,Z2145⟩,⟨Z2980,(R (R Z6824 u68 68) u108 108),Z2980,Z2980⟩⟩,⟨⟨Z671,Z3980,Z7598,Z671⟩,⟨(R (R Z1442 u90 90) u96 96),Z5416,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2345,(R Z6432 u108 108),Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6905 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4548 u32 32) u96 96),(R Z7716 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),(R (R Z5728 u32 32) u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2525 113),Z6627,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3578,Z7193,(R u1 Z200 1)⟩,⟨Z1082,(R Z5074 u90 90),(R (R Z7835 u108 108) u118 118),Z1082⟩,⟨Z2038,(R Z5998 u68 68),Z2038,Z2038⟩,⟨(R u127 Z2834 127),(R Z6747 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z483 u12 12),Z3771,(R Z7359 u116 116),(R Z483 u12 12)⟩,⟨Z1294,Z5289,Z1294,Z1294⟩,⟨Z2170,Z6204,Z2170,Z2170⟩,⟨(R Z3014 u90 90),(R Z6841 u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4209 u32 32) u96 96),(R Z7631 u116 116),(R Z719 u70 70)⟩,⟨Z1495,Z5490,Z1495,Z1495⟩,⟨Z2375,Z6538,Z2375,Z2375⟩,⟨Z3177,(R Z6937 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z917,Z4721,(R Z7738 u116 116),Z917⟩,⟨(R u36 Z1822 36),(R (R Z5745 u32 32) u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2542 49),(R Z6655 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),(R Z7066 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R Z7123 u108 108),(R u1 Z18 1)⟩,⟨(R u24 Z971 24),Z4796,(R (R Z7766 u116 116) u118 118),(R u24 Z971 24)⟩,⟨Z1885,Z5833,Z1885,Z1885⟩,⟨(R u49 Z2610 49),(R Z6688 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3661,Z7241,(R u15 Z320 15)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R Z5145 u32 32) u96 96),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2090,(R Z6066 u70 70),Z2090,Z2090⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6772 u68 68),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z3845,(R Z7442 u118 118),(R u79 Z555 79)⟩,⟨Z1341,(R Z5339 u90 90),Z1341,Z1341⟩,⟨Z2229,(R Z6282 u116 116),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R (R Z6866 u68 68) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4377 u32 32) u90 90) u96 96),(R Z7670 u116 116),(R u79 Z746 79)⟩,⟨Z1536,(R Z5580 u90 90),Z1536,Z1536⟩,⟨Z2401,Z6568,Z2401,Z2401⟩,⟨(R Z3224 u118 118),(R Z6985 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,Z7151,(R u1 Z38 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4853 u32 32) u96 96),(R Z7791 u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u102 Z1961 102),Z5857,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2700,(R (R Z6714 u68 68) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u24 Z369 24),Z3708,(R Z7269 u116 116),(R u24 Z369 24)⟩,⟨(R u24 Z1192 24),Z5188,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2133,Z6112,Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R Z6811 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3876,(R Z7488 u118 118),(R u15 Z630 15)⟩,⟨Z1392,Z5401,Z1392,Z1392⟩,⟨Z2295,(R Z6338 u116 116),Z2295,Z2295⟩,⟨Z3097,(R (R Z6882 u68 68) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4531 u32 32) u96 96),(R Z7695 u118 118),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5659 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2494,Z6607,Z2494,Z2494⟩,⟨(R u63 Z3247 63),(R (R Z7017 u70 70) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,(R Z7171 u116 116),(R u1 Z104 1)⟩,⟨Z1064,Z4895,Z7822,Z1064⟩,⟨Z2015,(R (R Z5955 u68 68) u70 70),Z2015,Z2015⟩,⟨Z2768,(R Z6735 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z3747,(R Z7291 u116 116),(R u65 Z441 65)⟩,⟨Z1274,(R (R Z5236 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2149,Z6156,Z2149,Z2149⟩,⟨Z2988,(R Z6828 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z691,(R (R Z4006 u32 32) u96 96),(R Z7609 u116 116),Z691⟩,⟨Z1468,(R (R Z5432 u32 32) u96 96),Z1468,Z1468⟩,⟨Z2351,Z6492,Z2351,Z2351⟩,⟨(R u63 Z3139 63),(R Z6910 u70 70),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z886,(R (R Z4552 u32 32) u96 96),(R (R Z7724 u108 108) u116 116),Z886⟩,⟨Z1783,(R (R Z5732 u32 32) u96 96),Z1783,Z1783⟩,⟨(R u113 Z2529 113),(R Z6635 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z7041,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3591,(R Z7200 u118 118),(R u65 Z233 65)⟩,⟨(R u24 Z1087 24),Z5087,(R (R Z7840 u116 116) u118 118),(R u24 Z1087 24)⟩,⟨(R u36 Z2048 36),(R Z6003 u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2846 127),(R Z6752 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z492,Z3789,Z7377,Z492⟩,⟨Z1298,Z5297,Z1298,Z1298⟩,⟨Z2180,(R Z6214 u108 108),Z2180,Z2180⟩,⟨Z3018,(R (R Z6845 u68 68) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z723 u70 70),Z4243,(R Z7638 u108 108),(R Z723 u70 70)⟩,⟨Z1500,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1500,Z1500⟩,⟨(R u102 Z2379 102),Z6544,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3194,(R Z6945 u70 70),Z3194,Z3194⟩⟩,⟨⟨Z939,Z4760,(R Z7746 u118 118),Z939⟩,⟨(R u36 Z1826 36),(R (R Z5749 u32 32) u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2546 49),(R Z6662 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z7098,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7128,(R u65 Z22 65)⟩,⟨(R u24 Z976 24),(R (R Z4802 u32 32) u96 96),Z7772,(R u24 Z976 24)⟩,⟨(R Z1894 u38 38),Z5839,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6695 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3670,(R Z7246 u118 118),(R u79 Z335 79)⟩,⟨Z1167,Z5167,Z1167,Z1167⟩,⟨Z2105,(R (R Z6082 u70 70) u108 108),Z2105,Z2105⟩,⟨Z2912,(R (R Z6777 u68 68) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z603 76),Z3854,(R Z7451 u118 118),(R u76 Z603 76)⟩,⟨Z1366,(R (R Z5366 u32 32) u96 96),Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z6312,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3080,(R Z6870 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z750 79),(R Z4419 u90 90),(R (R Z7679 u108 108) u116 116),(R u79 Z750 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5601 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6581 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u118 118),(R Z6991 u70 70),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7157,(R u1 Z42 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R Z4857 u32 32) u96 96),(R Z7800 u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5863,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u49 Z2707 49),(R (R Z6720 u68 68) u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z3719,(R Z7276 u118 118),(R (R Z401 u68 68) u70 70)⟩,⟨(R u24 Z1201 24),(R (R Z5197 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2137,Z6132,Z2137,Z2137⟩,⟨Z2966,(R (R Z6816 u68 68) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z647 79),Z3880,Z7578,(R u79 Z647 79)⟩,⟨Z1398,Z5406,Z1398,Z1398⟩,⟨Z2319,Z6348,Z2319,Z2319⟩,⟨(R Z3119 u116 116),(R Z6890 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4538 u32 32) u96 96),(R Z7703 u118 118),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5681,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2503 u108 108),(R Z6612 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),(R Z7021 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,Z7181,(R u65 Z129 65)⟩,⟨Z1072,Z4900,(R Z7826 u108 108),Z1072⟩,⟨Z2025,(R Z5962 u68 68),Z2025,Z2025⟩,⟨(R Z2778 u38 38),(R Z6739 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,(R Z7304 u116 116),(R u65 Z452 65)⟩,⟨(R Z1283 u90 90),(R (R Z5261 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2153,(R Z6163 u118 118),Z2153,Z2153⟩,⟨Z2992,(R Z6832 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z703,Z4034,(R Z7615 u116 116),Z703⟩,⟨Z1473,(R (R Z5458 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2358,Z6504,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z6921 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z902,Z4661,(R Z7728 u118 118),Z902⟩,⟨(R Z1812 u100 100),(R (R Z5737 u32 32) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2533 113),(R Z6643 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z7047,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3598,(R Z7224 u116 116),(R Z244 u70 70)⟩,⟨(R u24 Z1091 24),(R Z5108 u90 90),(R (R Z7844 u108 108) u118 118),(R u24 Z1091 24)⟩,⟨(R u102 Z2059 102),(R (R Z6011 u68 68) u108 108),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2852 127),(R Z6757 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z503,Z3811,(R Z7381 u118 118),Z503⟩,⟨Z1302,Z5307,Z1302,Z1302⟩,⟨(R Z2184 u108 108),Z6220,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4272 u32 32) u96 96),Z7643,(R u15 Z730 15)⟩,⟨Z1508,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1508,Z1508⟩,⟨(R u102 Z2383 102),(R Z6551 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3198,(R (R Z6966 u70 70) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z949,Z4766,(R Z7754 u108 108),Z949⟩,⟨(R u36 Z1830 36),Z5817,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2550 49),Z6672,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R Z7105 u118 118),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7134 u116 116),(R u65 Z27 65)⟩,⟨(R u24 Z982 24),(R (R (R Z4815 u32 32) u90 90) u96 96),Z7778,(R u24 Z982 24)⟩,⟨(R u102 Z1900 102),Z5846,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2653 36),(R (R Z6703 u116 116) u118 118),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3684,(R Z7254 u116 116),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),Z5178,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2110,(R (R Z6090 u70 70) u116 116),Z2110,Z2110⟩,⟨Z2935,(R Z6784 u68 68),Z2935,Z2935⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3861,(R Z7469 u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1371,(R (R Z5370 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2245,Z6320,Z2245,Z2245⟩,⟨Z3087,(R (R Z6874 u68 68) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4470 u32 32) u96 96),(R (R Z7685 u116 116) u118 118),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5605 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6588,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z6998 u70 70) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,Z7162,(R u65 Z69 65)⟩,⟨Z1046,Z4881,(R Z7811 u108 108),Z1046⟩,⟨Z1990,Z5868,Z1990,Z1990⟩,⟨(R u113 Z2739 113),(R (R (R Z6726 u68 68) u70 70) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),Z3733,(R Z7283 u108 108),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨Z1235,Z5203,Z1235,Z1235⟩,⟨Z2141,Z6143,Z2141,Z2141⟩,⟨Z2976,(R Z6820 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z658 79),Z3884,(R Z7586 u118 118),(R u79 Z658 79)⟩,⟨(R u76 Z1428 76),Z5412,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2339,Z6419,Z2339,Z2339⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6898 u70 70) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4544 u32 32) u96 96),Z7712,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1755 102),Z5704,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2511 49),(R Z6620 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7028 u70 70) u108 108) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3570,(R Z7186 u118 118),(R u36 Z154 36)⟩,⟨(R u24 Z1077 24),(R (R Z5062 u32 32) u96 96),(R (R Z7830 u116 116) u118 118),(R u24 Z1077 24)⟩,⟨Z2030,(R Z5990 u68 68),Z2030,Z2030⟩,⟨(R u63 Z2814 63),(R (R Z6743 u68 68) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z476,Z3763,Z7349,Z476⟩,⟨Z1290,(R (R Z5265 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2159,Z6195,Z2159,Z2159⟩,⟨Z3003,(R (R Z6836 u68 68) u116 116),Z3003,Z3003⟩⟩,⟨⟨Z710,(R (R Z4146 u32 32) u96 96),(R (R Z7625 u108 108) u118 118),Z710⟩,⟨Z1481,(R (R Z5462 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2367,Z6519,Z2367,Z2367⟩,⟨(R u127 Z3164 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4681,Z7734,(R Z912 u90 90)⟩,⟨Z1817,(R (R Z5741 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2537 113),(R Z6648 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z7051 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3632,Z7231,(R Z270 u38 38)⟩,⟨Z1095,(R (R Z5116 u32 32) u96 96),(R (R Z7848 u108 108) u118 118),Z1095⟩,⟨(R u102 Z2070 102),(R (R Z6019 u68 68) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u24 Z2863 24),(R (R Z6762 u68 68) u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z525 15),Z3817,(R (R Z7389 u108 108) u116 116),(R u15 Z525 15)⟩,⟨Z1306,Z5311,Z1306,Z1306⟩,⟨Z2189,(R Z6227 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z6855 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4298,Z7651,(R u15 Z734 15)⟩,⟨Z1518,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1518,Z1518⟩,⟨(R u102 Z2388 102),(R Z6558 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3203,(R Z6975 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z960,Z4776,Z7758,Z960⟩,⟨(R u36 Z1834 36),Z5822,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2576 113),(R (R Z6678 u108 108) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3352,Z7111,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3376,Z7118,(R u1 Z8 1)⟩,⟨Z967,Z4791,(R Z7763 u116 116),Z967⟩,⟨(R u36 Z1839 36),Z5828,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u49 Z2596 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3641,Z7238,(R u15 Z308 15)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R Z5142 u32 32) u96 96),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2083,(R Z6042 u70 70),Z2083,Z2083⟩,⟨Z2880,(R Z6768 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3830,(R Z7429 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1312,(R Z5333 u90 90),Z1312,Z1312⟩,⟨Z2205,(R Z6274 u108 108),Z2205,Z2205⟩,⟨(R u127 Z3057 127),(R Z6862 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4328 u32 32) u96 96),(R Z7662 u108 108),(R u79 Z743 79)⟩,⟨(R Z1526 u32 32),(R Z5571 u90 90),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2393,(R Z6564 u118 118),Z2393,Z2393⟩,⟨Z3216,(R Z6982 u70 70),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7142 u116 116),Z35⟩,⟨(R u24 Z989 24),Z4847,(R (R Z7788 u108 108) u116 116),(R u24 Z989 24)⟩,⟨(R u102 Z1951 102),Z5853,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u36 Z2666 36),(R Z6711 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u24 Z363 24),Z3703,(R Z7262 u116 116),(R u24 Z363 24)⟩,⟨(R u24 Z1186 24),Z5184,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2128,(R Z6099 u70 70),Z2128,Z2128⟩,⟨(R u113 Z2952 113),(R Z6806 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z620 15),Z3873,(R (R Z7481 u108 108) u118 118),(R u15 Z620 15)⟩,⟨Z1388,Z5398,Z1388,Z1388⟩,⟨Z2254,(R Z6332 u108 108),Z2254,Z2254⟩,⟨Z3094,(R (R Z6879 u68 68) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4527 u32 32) u96 96),(R Z7692 u108 108),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5656 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2477,Z6602,Z2477,Z2477⟩,⟨(R u63 Z3240 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R Z7168 u118 118),(R u1 Z91 1)⟩,⟨Z1057,Z4890,(R Z7818 u108 108),Z1057⟩,⟨Z2009,(R Z5934 u108 108),Z2009,Z2009⟩,⟨Z2755,(R Z6731 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z434 65),Z3742,(R Z7288 u118 118),(R u65 Z434 65)⟩,⟨Z1260,Z5219,Z1260,Z1260⟩,⟨Z2146,(R Z6151 u108 108),Z2146,Z2146⟩,⟨Z2981,(R Z6825 u68 68),Z2981,Z2981⟩⟩,⟨⟨Z688,Z3986,(R Z7600 u108 108),Z688⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨Z2347,(R Z6438 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z6906 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z864,(R (R Z4549 u32 32) u96 96),Z7717,Z864⟩,⟨(R u36 Z1771 36),(R (R Z5729 u32 32) u96 96),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2526 113),Z6628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3579,Z7195,(R u1 Z201 1)⟩,⟨Z1083,(R (R Z5077 u32 32) u96 96),(R Z7836 u108 108),Z1083⟩,⟨Z2039,(R Z5999 u68 68),Z2039,Z2039⟩,⟨(R u127 Z2837 127),(R Z6748 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z484,Z3773,(R Z7360 u118 118),Z484⟩,⟨Z1295,Z5292,Z1295,Z1295⟩,⟨Z2171,Z6207,Z2171,Z2171⟩,⟨(R Z3015 u90 90),(R Z6842 u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z720,(R (R Z4210 u32 32) u96 96),(R Z7632 u118 118),Z720⟩,⟨Z1496,Z5499,Z1496,Z1496⟩,⟨(R u102 Z2376 102),Z6539,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3182,(R (R Z6941 u70 70) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z922,Z4753,(R Z7739 u118 118),Z922⟩,⟨(R u36 Z1823 36),(R (R Z5746 u32 32) u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2543 49),(R Z6656 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u96 96),(R Z7077 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R Z7125 u116 116),(R u65 Z19 65)⟩,⟨Z973,Z4797,(R Z7767 u116 116),Z973⟩,⟨Z1886,Z5834,Z1886,Z1886⟩,⟨Z2619,(R Z6690 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u79 Z328 79),Z3665,(R Z7243 u108 108),(R u79 Z328 79)⟩,⟨Z1129,(R (R Z5146 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2095,(R Z6070 u70 70),Z2095,Z2095⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6774 u68 68) u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z3847,Z7443,(R u79 Z556 79)⟩,⟨Z1344,(R (R Z5341 u32 32) u96 96),Z1344,Z1344⟩,⟨(R Z2236 u108 108),Z6292,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,(R (R Z6867 u68 68) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7671 u118 118),(R u79 Z747 79)⟩,⟨Z1546,(R Z5583 u90 90),Z1546,Z1546⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6570,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u118 118),(R (R Z6987 u70 70) u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,Z7154,(R u1 Z39 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R Z4854 u32 32) u96 96),(R (R Z7794 u116 116) u118 118),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5858,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u49 Z2701 49),(R (R Z6715 u68 68) u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3710,(R Z7270 u118 118),(R u24 Z372 24)⟩,⟨(R u24 Z1194 24),Z5189,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2134,Z6119,Z2134,Z2134⟩,⟨(R u113 Z2958 113),(R Z6812 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3877,Z7568,(R u15 Z634 15)⟩,⟨Z1393,Z5402,Z1393,Z1393⟩,⟨Z2300,(R Z6340 u116 116),Z2300,Z2300⟩,⟨Z3101,(R (R Z6883 u68 68) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4532 u32 32) u96 96),Z7696,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5660 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2500,Z6608,Z2500,Z2500⟩,⟨(R u127 Z3248 127),(R Z7018 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,(R Z7172 u118 118),(R u65 Z126 65)⟩,⟨Z1069,Z4897,(R Z7823 u108 108),Z1069⟩,⟨Z2016,(R (R Z5956 u68 68) u70 70),Z2016,Z2016⟩,⟨Z2775,(R Z6736 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z446 65),Z3749,(R Z7292 u118 118),(R u65 Z446 65)⟩,⟨Z1277,(R (R Z5247 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2150,(R Z6158 u116 116),Z2150,Z2150⟩,⟨Z2989,(R Z6829 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z694,(R (R Z4008 u32 32) u96 96),(R Z7610 u118 118),Z694⟩,⟨Z1469,(R (R Z5443 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2352,Z6494,Z2352,Z2352⟩,⟨(R u63 Z3140 63),(R (R Z6912 u70 70) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z887,Z4634,(R (R Z7725 u108 108) u118 118),Z887⟩,⟨Z1785,(R (R Z5734 u32 32) u96 96),Z1785,Z1785⟩,⟨(R u113 Z2530 113),Z6639,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z7042,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3593,Z7218,(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),(R (R Z5091 u32 32) u96 96),(R Z7841 u116 116),(R u24 Z1088 24)⟩,⟨(R u36 Z2049 36),(R Z6004 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2847 127),(R Z6753 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3794,(R Z7378 u108 108),(R u76 Z496 76)⟩,⟨Z1299,Z5299,Z1299,Z1299⟩,⟨Z2181,(R Z6215 u108 108),Z2181,Z2181⟩,⟨(R u63 Z3019 63),(R (R Z6846 u68 68) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4262,(R Z7640 u116 116),(R u15 Z726 15)⟩,⟨Z1505,(R Z5528 u90 90),Z1505,Z1505⟩,⟨Z2380,Z6546,Z2380,Z2380⟩,⟨Z3195,(R Z6959 u70 70),Z3195,Z3195⟩⟩,⟨⟨Z940,Z4763,(R Z7749 u108 108),Z940⟩,⟨(R u36 Z1827 36),(R (R Z5750 u32 32) u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2547 49),(R Z6664 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z7131,(R u65 Z24 65)⟩,⟨(R u24 Z977 24),Z4807,(R Z7773 u116 116),(R u24 Z977 24)⟩,⟨(R Z1896 u38 38),Z5840,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6696 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3680,Z7247,(R u79 Z340 79)⟩,⟨Z1168,Z5168,Z1168,Z1168⟩,⟨Z2107,(R (R Z6083 u70 70) u108 108),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z6778 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3858,(R Z7458 u116 116),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1367,(R (R Z5367 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2241,Z6314,Z2241,Z2241⟩,⟨Z3081,(R (R Z6871 u68 68) u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4426 u32 32) u96 96),(R (R Z7680 u108 108) u118 118),(R u79 Z751 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6583 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u118 118),(R Z6992 u70 70),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7158 u108 108),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4858 u32 32) u96 96),Z7802,Z1023⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R u49 Z2717 49),(R (R Z6721 u68 68) u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),Z3721,Z7277,(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨(R (R u24 Z1203 24) u32 32),Z5200,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2138,Z6135,Z2138,Z2138⟩,⟨Z2968,(R Z6817 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z648 79),Z3881,Z7581,(R u79 Z648 79)⟩,⟨Z1403,Z5408,Z1403,Z1403⟩,⟨Z2321,Z6407,Z2321,Z2321⟩,⟨(R Z3120 u108 108),(R Z6894 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4539 u32 32) u96 96),(R Z7707 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨Z2504,Z6615,Z2504,Z2504⟩,⟨(R u127 Z3252 127),(R (R Z7024 u70 70) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R Z7183 u108 108),(R u65 Z130 65)⟩,⟨Z1074,Z4901,(R Z7827 u116 116),Z1074⟩,⟨Z2027,(R Z5964 u68 68),Z2027,Z2027⟩,⟨(R Z2779 u38 38),(R Z6740 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z455,Z3760,(R Z7305 u118 118),Z455⟩,⟨(R Z1285 u90 90),(R (R Z5262 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2154,(R Z6164 u118 118),Z2154,Z2154⟩,⟨Z2994,(R Z6833 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z704,Z4036,Z7617,Z704⟩,⟨Z1478,(R (R Z5459 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2360,Z6507,Z2360,Z2360⟩,⟨(R u127 Z3154 127),(R Z6925 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z903,Z4668,(R (R Z7730 u116 116) u118 118),Z903⟩,⟨(R Z1813 u100 100),(R (R Z5738 u32 32) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2534 113),(R Z6644 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z7048 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z249,Z3604,(R Z7225 u118 118),Z249⟩,⟨(R u24 Z1092 24),(R Z5110 u90 90),(R Z7845 u108 108),(R u24 Z1092 24)⟩,⟨(R u102 Z2060 102),(R Z6015 u68 68),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2855,(R (R Z6759 u68 68) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z510 u90 90),Z3813,Z7382,(R Z510 u90 90)⟩,⟨Z1303,Z5308,Z1303,Z1303⟩,⟨(R Z2185 u108 108),(R Z6222 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3035 63),(R Z6852 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4282,(R Z7647 u108 108),(R u15 Z731 15)⟩,⟨Z1509,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1509,Z1509⟩,⟨Z2384,(R Z6552 u108 108),Z2384,Z2384⟩,⟨Z3199,(R (R Z6968 u70 70) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z950,Z4767,Z7755,Z950⟩,⟨(R u36 Z1831 36),Z5818,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2551 49),(R Z6674 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z7107,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7135 u118 118),(R u65 Z28 65)⟩,⟨(R u24 Z983 24),(R (R Z4827 u32 32) u96 96),(R Z7779 u116 116),(R u24 Z983 24)⟩,⟨(R u102 Z1905 102),Z5847,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u36 Z2655 36),(R (R Z6704 u116 116) u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R Z7255 u118 118),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5179,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2112,(R (R Z6091 u70 70) u116 116),Z2112,Z2112⟩,⟨(R u113 Z2940 113),(R Z6786 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3862,(R Z7471 u116 116),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1375,(R (R Z5371 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u36 Z2247 36),Z6322,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3088,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4471 u32 32) u96 96),(R Z7686 u116 116),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5606 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R Z6590 u116 116),Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7163 u108 108),(R u65 Z70 65)⟩,⟨Z1048,Z4882,(R Z7812 u116 116),Z1048⟩,⟨Z2001,Z5869,Z2001,Z2001⟩,⟨(R u113 Z2743 113),(R (R Z6727 u68 68) u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z406,Z3735,(R (R Z7284 u108 108) u116 116),Z406⟩,⟨Z1236,Z5204,Z1236,Z1236⟩,⟨Z2142,Z6144,Z2142,Z2142⟩,⟨Z2977,(R Z6821 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z659 79),Z3885,(R Z7592 u108 108),(R u79 Z659 79)⟩,⟨Z1429,Z5413,Z1429,Z1429⟩,⟨Z2342,Z6423,Z2342,Z2342⟩,⟨Z3124,(R (R Z6899 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4545 u32 32) u96 96),(R Z7713 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1756 102),(R (R Z5725 u32 32) u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2514 49),(R Z6622 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3572,Z7187,(R u36 Z160 36)⟩,⟨(R u24 Z1078 24),Z5066,(R Z7831 u116 116),(R u24 Z1078 24)⟩,⟨(R u36 Z2035 36),(R Z5991 u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2815 63),(R Z6744 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z478,Z3764,(R Z7350 u116 116),Z478⟩,⟨Z1291,(R (R Z5266 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2167,Z6196,Z2167,Z2167⟩,⟨Z3005,(R (R Z6837 u68 68) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z713,(R (R Z4148 u32 32) u96 96),(R Z7626 u108 108),Z713⟩,⟨Z1482,(R (R Z5463 u32 32) u96 96),Z1482,Z1482⟩,⟨(R Z2369 u38 38),(R Z6527 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3165 127),(R Z6934 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z913,Z4688,Z7735,Z913⟩,⟨(R u36 Z1819 36),(R (R Z5742 u32 32) u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2538 113),Z6651,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),Z7052,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3633,(R Z7233 u108 108),(R Z271 u38 38)⟩,⟨Z1096,(R (R Z5127 u32 32) u96 96),(R (R Z7849 u116 116) u118 118),Z1096⟩,⟨(R u102 Z2071 102),(R (R Z6020 u68 68) u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2871,(R Z6763 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z531 15),Z3823,(R (R Z7390 u108 108) u118 118),(R u15 Z531 15)⟩,⟨Z1307,Z5312,Z1307,Z1307⟩,⟨Z2191,(R Z6228 u118 118),Z2191,Z2191⟩,⟨(R u127 Z3049 127),(R (R Z6858 u68 68) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4300,Z7653,(R u15 Z735 15)⟩,⟨Z1519,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1519,Z1519⟩,⟨(R u102 Z2389 102),(R Z6559 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3209,(R (R Z6977 u70 70) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z961,Z4780,(R Z7759 u108 108),Z961⟩,⟨(R u36 Z1835 36),Z5823,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2577 113),(R (R Z6679 u108 108) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3357,(R Z7113 u108 108),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35717 ok35717)
