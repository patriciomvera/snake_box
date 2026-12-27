import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s27698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 108858899759174) (lf 57349)) (node (lf 7046766629) (lf 8265042157312772997160) (lf 7046766629) (lf 7046766629)) (node (lf 6510223433) (lf 122604942589964) (lf 6510223433) (lf 6510223433)) (node (lf 140753663541456) (lf 846753702739410956) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7453250302387237781643) (lf 981894683016511560) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154452497) (lf 116559910174766) (lf 3154452497) (lf 3154452497)) (node (lf 134154714497172) (lf 1004403883113906214) (lf 134154714497172) (lf 134154714497172)) (node (lf 141303956283577) (lf 7305757411287486660628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 12214255632) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 117661971955796) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369941) (lf 105015977639996) (lf 8389369941) (lf 8389369941)) (node (lf 1958079) (lf 936838888352776228) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 131951865233436) (lf 1826971) (lf 1826971)) (node (lf 57730333745223) (lf 8855401035659521736776) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 120952655151192) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 846774593460338738) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3539325) (lf 945870278205522000) (lf 1204363)) (node (lf 129205167038635) (lf 95669054717996) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429430990) (lf 891817739512496148) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880275) (lf 936825694213242892) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 1080981569252753494) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 1080959575597252654) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 936842187357421610) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846250203) (lf 936830092259754004) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 1116992771199516688) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 138554572243056) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135028616763703452) (lf 122608834773062) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018097) (lf 828753596807315494) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 8265123215508996046876) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 9150548947436481200212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 7248609375) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 7674755362948341383224) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 13087506460) (lf 115455969525842) (lf 10000375941)) (node (lf 59926403964941) (lf 136350985551916) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 105013293416468) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 76973062553612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 783718697226534928) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 936846585403932722) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067049149) (lf 81371109064724) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230805) (lf 1080977167783411728) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 1080973869248479296) (lf 1564855) (lf 1564855)) (node (lf 106390194929471083827036192) (lf 1004423676739420234) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293461) (lf 9002947947960004640806) (lf 3293461) (lf 3293461))) (node (node (lf 774711505958748292) (lf 7379481348182792060968) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 761869) (lf 860268902083624972) (lf 761869) (lf 761869)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 101162318364728) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384581) (lf 13423370312) (lf 1384581) (lf 1384581)) (node (lf 103365704188044) (lf 8855337969871575646252) (lf 103365704188044) (lf 103365704188044)) (node (lf 64327672078421) (lf 1004413778584485924) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130743) (lf 747678908983590932) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 900814488306286608) (lf 10537312403) (lf 10537312403)) (node (lf 12416639145) (lf 14630469696) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1004406083345154104) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 7453313358275015016484) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939724) (lf 1135039055815114768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504854519879) (lf 1135030259721961536) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1990885) (lf 114356457824336) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 846770195682263082) (lf 3162411) (lf 3162411))) (node (node (lf 127005875314855) (lf 138549740404776) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297862) (lf 846753702135431180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 9002758782482003574796) (lf 16175194347) (lf 16175194347)) (node (lf 3514795) (lf 990895278289256508) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3309941) (lf 936859780415881290) (lf 90119)) (node (lf 11342766245) (lf 7896134297435675148328) (lf 11342766245) (lf 11342766245)) (node (lf 6510223377) (lf 1098983321835044876) (lf 6510223377) (lf 6510223377)) (node (lf 140753663541456) (lf 891789697939456012) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1946296333) (lf 954876383787122766) (lf 1946296333) (lf 1946296333)) (node (lf 7583686673) (lf 131953073193006) (lf 7583686673) (lf 7583686673)) (node (lf 48934106587207) (lf 1004417077253636134) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708437688) (lf 846758100785922068) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1515669) (lf 13825064976) (lf 1515669) (lf 1515669)) (node (lf 9224227824150619963546) (lf 138552693194836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890977949) (lf 105015977803836) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 945846088681275428) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 7379517370382741323804) (lf 1564815) (lf 1564815)) (node (lf 12101532535098593321030) (lf 8855419050058031251528) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 958565) (lf 7248535640) (lf 958565) (lf 958565)) (node (lf 3473729) (lf 97863514914866) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1098992666073038928) (lf 1597587)) (node (lf 6862972516324592599178) (lf 7822203208151649861676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618231379) (lf 909808494965243924) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 9002947933666353479692) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 1135024766928781398) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 8265105211006091182126) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882121) (lf 105014769844266) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 945837291514511380) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 117653516058640) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1080963973643763766) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 108864469827654) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 7674692302657953431590) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 94569274638376) (lf 1351843) (lf 1351843)) (node (lf 6241787979) (lf 9150593983432754987092) (lf 6241787979) (lf 6241787979)) (node (lf 66528037642313) (lf 134153237332076) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359055) (lf 909828287046959160) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 11274616867) (lf 120953527566424) (lf 4765048839)) (node (lf 4094009357) (lf 900814488306450476) (lf 4094009357) (lf 4094009357)) (node (lf 8929188018558074372242) (lf 122605479493652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 6789140490831622602772) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 900812289282998288) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 138550679928886) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 105015306551346) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 7305658340891777351716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223348365) (lf 1080980466318344208) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 1080977167783411776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1013431976714698912) (lf 111057922941002) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522845) (lf 91266713583654) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 8855220874082240544808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100948774286038799349235726) (lf 738667311078342668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 6936714439023520940044) (lf 15772246187) (lf 15772246187)) (node (lf 3178841) (lf 891816086218522684) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 8855392013067104190508) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 945860936114782244) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 7674611227969055965204) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 981879282806915088) (lf 14295408773) (lf 14295408773)) (node (lf 136351858475176) (lf 16912449600) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555816989) (lf 1004417078461595704) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 828752498637864996) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 756690503600504860) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 7822347338732888768584) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 115461539430482) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 909820590465564714) (lf 3162419) (lf 3162419))) (node (node (lf 8486322024707362447522) (lf 837761893963087912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 909804096918732812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 801717706734059532) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 990895279094595644) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 990902974870650954) (lf 1106053)) (node (lf 1400875) (lf 9150539916047970631720) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 738671709124853780) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679219) (lf 7674755338759085572108) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907278172292) (lf 1135020368882270286) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362444817) (lf 8043618181331607306286) (lf 4362444817) (lf 4362444817)) (node (lf 118211661586583) (lf 105014501376038) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 891794095985967124) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 15033171984) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 123159932829786) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 1099000917242314812) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 1098968476817227812) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 1008892084880932892) (lf 4362346525) (lf 4362346525)) (node (lf 6107553867) (lf 9298276015816687157320) (lf 6107553867) (lf 6107553867)) (node (lf 16376438948) (lf 134155384815704) (lf 16376438948) (lf 16376438948)) (node (lf 3178821) (lf 846777890921480248) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 1597456) (lf 114356457898064) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 9150368781461153497132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469814947858) (lf 945860935041040404) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 68727597867093) (lf 945832894810177548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837190347636870) (lf 1135026965952036954) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 133603213598867) (lf 8855446057362144362542) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769417) (lf 860288695843356722) (lf 66526963769417) (lf 66526963769417)) (node (lf 68726792364093) (lf 9002956945263654748180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 954873077803057168) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198940) (lf 900822184887844922) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 1098987168514957382) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 7674755353052736733222) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 7379472340983537303592) (lf 1351717) (lf 1351717)) (node (lf 614413) (lf 8265123247394833252438) (lf 614413) (lf 614413)) (node (lf 108807751488355205487820872) (lf 6124985642184786214924) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490127) (lf 9002947957855609290808) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1630343) (lf 783720904101576748) (lf 134148204101720) (lf 1630343)) (node (lf 103915460059301) (lf 981879282807078956) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973385299) (lf 860280998322323492) (lf 5973385299) (lf 5973385299)) (node (lf 1135043461982748884) (lf 738671709728833556) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7748434236364146507923) (lf 1008898681950502928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 123157785346106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1004423675128807474) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 747687704002871332) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 1008923970718318608) (lf 121508719763613) (lf 121508719763613)) (node (lf 696393) (lf 1080980466318344256) (lf 696393) (lf 696393)) (node (lf 843877) (lf 1004418179583852624) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 1098969576328986662) (lf 3178789) (lf 3178789))) (node (node (lf 56628540203047) (lf 11274813480) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967755) (lf 765688908842614796) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389533805) (lf 738667311682322444) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 909830484728037436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10403029131) (lf 16913031292) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 9150593961442522431532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433429) (lf 990896932388569124) (lf 7852433429) (lf 7852433429)) (node (lf 66528306077785) (lf 801722104512135188) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237139) (lf 1135001672419213328) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 131954818023496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 1004423675531460664) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 846766897147379748) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 6420241642551826022428) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 7896161336625625464904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925283) (lf 115461539561554) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 936842188229836842) (lf 3424567) (lf 3424567))) (node (node (lf 1384489) (lf 954855485616947240) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 1004418175020449804) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 828739303156154380) (lf 16040714415) (lf 16040714415)) (node (lf 3260777) (lf 909835982286176326) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 990902975944425546) (lf 1597573)) (node (lf 102816082665643) (lf 9150548923247225389096) (lf 102816082665643) (lf 102816082665643)) (node (lf 132506252353743) (lf 860285395295158292) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577896691) (lf 909804097522712588) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907278172292) (lf 1080980471888609364) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834153) (lf 954858784151830574) (lf 7583834153) (lf 7583834153)) (node (lf 1108007568553951382) (lf 860285396771553322) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 8117477200926966628372) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 100059853537296) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 131956428636256) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520916) (lf 945864786217418822) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8657838145) (lf 765703202024013862) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 8265042150715703230492) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 8265123242996786741326) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986798631) (lf 122610311331932) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 7453376419664914595896) (lf 3293509) (lf 3293509)))) (node (node (node (lf 303109) (lf 123156241842192) (lf 115455700959314) (lf 303109)) (node (lf 3020251149) (lf 109962706092076) (lf 3020251149) (lf 3020251149)) (node (lf 133605092925651) (lf 122605479329812) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250566740) (lf 76973062422540) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 1135039060579942512) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376418857106) (lf 102266795671606) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12691900407449987498056) (lf 891817741525762098) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 114852565098911132447113276) (lf 1098959680724205588) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280076) (lf 1080973869248479248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 8265123232001670463546) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537232) (lf 111063492919370) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178773) (lf 936839987864404006) (lf 3178773) (lf 3178773))) (node (node (lf 10773348921001831055364) (lf 9150359772062875484200) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 893009) (lf 9298167939321234718810) (lf 893009) (lf 893009)) (node (lf 1925227) (lf 7674512144379207122956) (lf 1925227) (lf 1925227)) (node (lf 3293523) (lf 101162049798200) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 846771849111306380) (lf 1135001672419377196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7852433491) (lf 860290893927120932) (lf 7852433491) (lf 7852433491)) (node (lf 7986667575) (lf 6936723450620822208532) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039678521843730) (lf 783720896249823248) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 66524816023607) (lf 13422362688) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 122607492759602) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 7674611236765148987428) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 1135026961187029008) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 1117010363385823296) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 990906273606893648) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 828755795830571050) (lf 3309861) (lf 3309861))) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967695) (lf 1004400582834143244) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 7674593209172499939340) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408225) (lf 936852083566051388) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624270987) (lf 131952334995520) (lf 13624270987) (lf 13624270987)) (node (lf 4362461229) (lf 102266258800686) (lf 4362461229) (lf 4362461229)) (node (lf 134704470319253) (lf 122606553235492) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950943320) (lf 8117396136133673811988) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159251) (lf 954858784151683088) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 119860592590926) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 1004411581171810364) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 909817290588504100) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 122609640243282) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 990885383758381098) (lf 3506491) (lf 3506491))) (node (node (lf 3825541159) (lf 1116985074618204200) (lf 3825541159) (lf 3825541159)) (node (lf 44535523123217) (lf 990868890211549196) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194665) (lf 9002839847275296391180) (lf 7584194665) (lf 7584194665)) (node (lf 3195245) (lf 936857581124190278) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 936859779073704010) (lf 90117)) (node (lf 57728185999397) (lf 8855337967672552390696) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965257) (lf 105012756578316) (lf 7583965257) (lf 7583965257)) (node (lf 17181843694) (lf 846753703007846412) (lf 17181843694) (lf 17181843694))) (node (node (lf 1155085) (lf 1008916280780783688) (lf 1155085) (lf 1155085)) (node (lf 7583686697) (lf 117659421818926) (lf 7583686697) (lf 7583686697)) (node (lf 1098999269653364884) (lf 1004406082137194534) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200477940) (lf 7453331363877431509012) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1237141) (lf 12482723856) (lf 1237141) (lf 1237141)) (node (lf 7010609527555859234970) (lf 123159530176596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369885) (lf 122608163684412) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 936838889426518052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 136349911810076) (lf 1237135) (lf 1237135)) (node (lf 5973352521) (lf 9150548940839411433544) (lf 5973352521) (lf 5973352521)) (node (lf 7852630117) (lf 122610311200856) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 891810588660383794) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3359103) (lf 990906273405534288) (lf 1335435)) (node (lf 102816082649227) (lf 783720897457799212) (lf 102816082649227) (lf 102816082649227)) (node (lf 1080987069898670280) (lf 891794096455729172) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577880243) (lf 8117504218126684389388) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 1080981571400237142) (lf 5301739535) (lf 5301739535)) (node (lf 63225878470707) (lf 1116988373153087534) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882133) (lf 945860936517435434) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250171) (lf 936830093333495828) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 109955995140112) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227884572) (lf 138555109113976) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1135030266232471708) (lf 990900776048754758) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018081) (lf 828753597881057318) (lf 17249018081) (lf 17249018081))) (node (node (lf 319523) (lf 9298140883638609985564) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 9298122900026426048596) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 14966161512) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 909828285704781880) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 900827138327379996) (lf 1098993765584797778) (lf 11074117765)) (node (lf 4094009381) (lf 138550008840236) (lf 4094009381) (lf 4094009381)) (node (lf 133605092909203) (lf 81370840555540) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 1098955282677825548) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013707411) (lf 11274616848) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 119858981978166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072629275) (lf 1004417078058942514) (lf 67626072629275) (lf 67626072629275)) (node (lf 141304224719069) (lf 1098959680724336660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186381) (lf 963886874261880848) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 1117002666804314176) (lf 1564847) (lf 1564847)) (node (lf 141302345474257) (lf 111063493050442) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326229) (lf 945847188192903206) (lf 3326229) (lf 3326229))) (node (node (lf 1026915284316102818) (lf 7822203205952626606120) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 892941) (lf 666609717040283660) (lf 892941) (lf 892941)) (node (lf 16040943787) (lf 6125057699778824273932) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 1098979471933636664) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646725) (lf 13826023502) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 9150485875051465343020) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 936853736860024868) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880279) (lf 747678909252026388) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 927836086473162768) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297257) (lf 15033172032) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 1004411580903374904) (lf 53332555817045) (lf 53332555817045)) (node (lf 909407) (lf 7674674287159932289060) (lf 909407) (lf 909407))) (node (node (lf 8117414155484147122316) (lf 6346436651858344083484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027664488512367419398) (lf 1117024657037197376) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1876163) (lf 122609506025552) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 9002857878166480322602) (lf 3195179) (lf 3195179))) (node (node (lf 100617059360903) (lf 7379517376979811090472) (lf 100617059360903) (lf 100617059360903)) (node (lf 8191291231262545068174) (lf 1004406080392364044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 7674611223571009454092) (lf 16175194343) (lf 16175194343)) (node (lf 3539297) (lf 103361073053756) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 945866979402203210) (lf 155655)) (node (lf 12416524455) (lf 7896161319033439420456) (lf 12416524455) (lf 12416524455)) (node (lf 7583965201) (lf 1098955282677751820) (lf 7583965201) (lf 7583965201)) (node (lf 17181843664) (lf 8117459182130410602508) (lf 17181843664) (lf 17181843664))) (node (node (lf 3020038157) (lf 1008919577168183374) (lf 3020038157) (lf 3020038157)) (node (lf 4362444841) (lf 136351119769646) (lf 4362444841) (lf 4362444841)) (node (lf 103367511432038939215151126) (lf 1004418176765280294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477880) (lf 846758101054357524) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1515681) (lf 14227767312) (lf 1515681) (lf 1515681)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 103361341546556) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 945846088949710884) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 9150404801462079504412) (lf 1826959) (lf 1826959)) (node (lf 14027399367) (lf 8855446071655795523656) (lf 14027399367) (lf 14027399367)) (node (lf 7852564517) (lf 14966161496) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 97863783350322) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 94568939094032) (lf 990906274210873424) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 7895990184446622285868) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 63228026216531) (lf 1004413777510744084) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 945832893468000268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 1080983768276009050) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 9150548926545760272430) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287332425) (lf 93465736896554) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329366109) (lf 8117513229723985657876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 123151745286160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 9150485880549023481910) (lf 139100905906333) (lf 139100905906333)) (node (lf 778327) (lf 108858899685446) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 846767995316830246) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 6715389554328785485864) (lf 1368227) (lf 1368227)) (node (lf 7315529803) (lf 9298167936022699835476) (lf 7315529803) (lf 7315529803)) (node (lf 66528037642281) (lf 134148204101727) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408207) (lf 936849883469054008) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1171591) (lf 954870334661230632) (lf 1098999263142838360) (lf 1171591)) (node (lf 7315365933) (lf 927836086473326636) (lf 7315365933) (lf 7315365933)) (node (lf 8929206032956583854226) (lf 1098983322371915796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 6936714443421567451156) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013756563) (lf 927833887449874448) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 12482773050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 97862910935090) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 7453232293481722200100) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 1117009263874179088) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 963886874261880896) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 122609103372362) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 1098969576328855590) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 9150368779262130241576) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 1004392886252634124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 7453223273088327909388) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211609) (lf 891816087292264508) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2885787659) (lf 15033983072) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 9150539918246993887276) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852499029) (lf 1004418176631062564) (lf 7852499029) (lf 7852499029)) (node (lf 16577650871) (lf 765693307493105684) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 1008900880973791248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 1004418177973239864) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 9002839860469435924516) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 7379454319987958022172) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 7896134315027861192776) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 115455096979538) (lf 1892547) (lf 1892547)) (node (lf 3326259) (lf 936842186887659562) (lf 3326259) (lf 3326259))) (node (node (lf 8486285992611741450374) (lf 7379535391378320605224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 1004413776973873164) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 6936804511016068513804) (lf 16040943791) (lf 16040943791)) (node (lf 3342691) (lf 103361341620284) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 111057654448202) (lf 1138821)) (node (lf 32438747488267) (lf 8043744278822639026216) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192721) (lf 747678908379611156) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896979) (lf 7748542315054057996300) (lf 7986896979) (lf 7986896979))) (node (node (lf 85771370446980) (lf 963886881576763476) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834157) (lf 8264979110216524578862) (lf 7583834157) (lf 7583834157)) (node (lf 135804116066455) (lf 105014501408806) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 891794097059708948) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 16107044880) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 131956025983066) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890928797) (lf 909835989198389318) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034753) (lf 990882085223497764) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 1080949679992602652) (lf 6509830173) (lf 6509830173)) (node (lf 7181295691) (lf 8265096221399022469198) (lf 7181295691) (lf 7181295691)) (node (lf 1892455) (lf 120959097700444) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 846777891995222072) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 10939269136) (lf 1098992666073170000) (lf 106501)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 12470512453668838203410) (lf 945837291984273428) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 112434676557187077582389332) (lf 9002956940865608237068) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5435957261) (lf 1080987066810892384) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 9150593962542034059310) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103972048137830297584173128) (lf 1004403883919212594) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 114852675792889672658419804) (lf 990873288056700948) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 963880277192015888) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135011022429847708) (lf 954865381221597242) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827031) (lf 1099000917913403462) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 909818391173873702) (lf 3375377) (lf 3375377))) (node (node (lf 10773096719422698307588) (lf 7600833269868454576168) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7315628107) (lf 8855419057754612645974) (lf 7315628107) (lf 7315628107)) (node (lf 108807456308923179341512744) (lf 6789068428839538032652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162451) (lf 945857082723811384) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 94568939257900) (lf 120953527664732) (lf 11208351879)) (node (lf 95119232770189) (lf 1008900880973955116) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327403610195) (lf 860285396368900132) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 9002749779680795328532) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1080956277062172688) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 131953878499386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 105015306682418) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054572732) (lf 747687705076613156) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 1117010363385823248) (lf 103914386137229) (lf 103914386137229)) (node (lf 827465) (lf 1117009263874179136) (lf 827465) (lf 827465)) (node (lf 942181) (lf 114362027802704) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 1098969576329019430) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952419553314) (lf 109962437656616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912858300559) (lf 1004396184787566604) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 738667311950757900) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 909830485801779260) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476770955) (lf 1080963977066709046) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 9150666019036560490540) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 1004423674189283364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 7453313349478921994260) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237127) (lf 11677319184) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 136352864600136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 105015709368376) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 891802892078989348) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 94568469331996) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 8043735289215570313288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 115455701016658) (lf 1990851) (lf 1990851)) (node (lf 3211577) (lf 9002947950159027896362) (lf 3211577) (lf 3211577))) (node (node (lf 2751782949) (lf 963862685005905960) (lf 2751782949) (lf 2751782949)) (node (lf 5436465169) (lf 105012756414476) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 8117396131735627300876) (lf 1974385) (lf 1974385)) (node (lf 3309929) (lf 909835983359918150) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 111057923014730) (lf 1138823)) (node (lf 96218878664843) (lf 8855446054063609479208) (lf 96218878664843) (lf 96218878664843)) (node (lf 132506252353737) (lf 860288693830090772) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846332147) (lf 909804097791148044) (lf 16846332147) (lf 16846332147))) (node (node (lf 94568470126724) (lf 1117009268907638868) (lf 94568470126724) (lf 94568470126724)) (node (lf 7583637521) (lf 963865983540789294) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568553853078) (lf 860290894329774122) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 909808495569223700) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 900819985864507408) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 136354475212896) (lf 35738221912093) (lf 35738221912093)) (node (lf 1008927827197329564) (lf 1004418178912763974) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050873) (lf 765703203366191142) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319069) (lf 9150485866255372320796) (lf 1319069) (lf 1319069)) (node (lf 129206509461643) (lf 8855446074954330406990) (lf 129206509461643) (lf 129206509461643)) (node (lf 6912794663) (lf 1098999263142862940) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 7674737348549831868472) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 123158389325840) (lf 115455969394770) (lf 1155205)) (node (lf 7315234859) (lf 116559775957036) (lf 7315234859) (lf 7315234859)) (node (lf 118211795902611) (lf 990896931314827284) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028083) (lf 1098955282677694476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 1135043458626453624) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 12214337590) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 1004411580500721714) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 990873288862040084) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736230924) (lf 1117002666804314128) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 954873077803057216) (lf 516151) (lf 516151)) (node (lf 106389051217826615441096736) (lf 111057050468426) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195157) (lf 8117504232420335550502) (lf 3195157) (lf 3195157))) (node (node (lf 10773348923200854310916) (lf 9297933724652820332584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 663565) (lf 9298239996915272777818) (lf 663565) (lf 663565)) (node (lf 7315742795) (lf 666609716570521612) (lf 7315742795) (lf 7315742795)) (node (lf 3342675) (lf 101162318233656) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (node (lf 103365704237220) (lf 7822320301741961707564) (lf 103365704237220) (lf 103365704237220)) (node (lf 5704933397) (lf 891817740586237988) (lf 5704933397) (lf 5704933397)) (node (lf 16712130803) (lf 7305658332095684329492) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243039678052057092) (lf 11543085072) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279136297) (lf 13825065024) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 1098983324385181746) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 765702102512386084) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 1080987063388209168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 1135026961187029056) (lf 47834058006599) (lf 47834058006599)) (node (lf 13060808272824844976162) (lf 1004423677142073424) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3326245) (lf 828755797172748330) (lf 3326245) (lf 3326245))) (node (node (lf 96218610196615) (lf 123156577386536) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 860288693293219852) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 747674509863337996) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 936852083834486844) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11476885643) (lf 927851487487967304) (lf 11476885643) (lf 11476885643)) (node (lf 3154485265) (lf 11677466670) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206549) (lf 1098983323445657636) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950812216) (lf 828743702276407316) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642899) (lf 1008901980485435408) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 123159127523406) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389402717) (lf 909832140706365500) (lf 8389402717) (lf 8389402717)) (node (lf 2023647) (lf 8117477209723059650596) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 10469507100) (lf 1269911) (lf 1269911)) (node (lf 5436416071) (lf 9298113886230101524552) (lf 5436416071) (lf 5436416071)) (node (lf 7315726437) (lf 1098993765584724050) (lf 7315726437) (lf 7315726437)) (node (lf 3522875) (lf 93465736970282) (lf 3522875) (lf 3522875))) (node (node (lf 7046766631) (lf 1134999473396121640) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 1004423672578670604) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194641) (lf 7305757406889440149516) (lf 7584194641) (lf 7584194641)) (node (lf 3244397) (lf 945864779305205830) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 8117504252211544850506) (lf 155653)) (node (lf 7046897705) (lf 9150485872852442087464) (lf 7046897705) (lf 7046897705)) (node (lf 5436416017) (lf 76973062479884) (lf 5436416017) (lf 5436416017)) (node (lf 16175186128) (lf 7453376395475658784780) (lf 16175186128) (lf 16175186128))) (node (node (lf 1140957195) (lf 1080973874818842696) (lf 1140957195) (lf 1140957195)) (node (lf 4362461201) (lf 119858445107246) (lf 4362461201) (lf 4362461201)) (node (lf 134155184283796) (lf 1004411579695415334) (lf 134155184283796) (lf 134155184283796)) (node (lf 1153058410315284664) (lf 7674692292762348781588) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1515671) (lf 524304) (lf 1515671) (lf 1515671)) (node (lf 9224227824150620029098) (lf 131955623329876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890978005) (lf 1004423675799896124) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105473) (lf 936838889694953508) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 138548935098396) (lf 1564823) (lf 1564823)) (node (lf 7047094345) (lf 9298122893429356281928) (lf 7047094345) (lf 7047094345)) (node (lf 893029) (lf 6980100184) (lf 893029) (lf 893029)) (node (lf 3408193) (lf 909824988243640370) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3383707) (lf 114356189331536) (lf 1597579)) (node (lf 129205167055019) (lf 7379481350381815316524) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429430984) (lf 1004411578487455764) (lf 131956429430984) (lf 131956429430984)) (node (lf 16846315731) (lf 936825695286984716) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 1117010363385823267) (lf 5301985295) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 1135002771931004974) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287348809) (lf 105014769680426) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 936830093601931284) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 113254932676624) (lf 12550627467) (lf 12550627467)) (node (lf 103916399599773) (lf 900819985864589366) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 1004423676470984774) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 828753598149492774) (lf 17248952545) (lf 17248952545))) (node (node (lf 352291) (lf 9298167905236374257692) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 8265123246295321624660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 134153237332072) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 8117477220718175928376) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 927848736091652124) (lf 1098993765584830546) (lf 11074183301)) (node (lf 3020201997) (lf 819749694476828716) (lf 3020201997) (lf 3020201997)) (node (lf 8929206034056162730178) (lf 105013293449236) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 1098955282677858316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161191059) (lf 819747494782369808) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 945860937054306354) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 1098959680724369428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230797) (lf 981901273039798288) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575929) (lf 1135017065582231616) (lf 4362575929) (lf 4362575929)) (node (lf 123709890896033) (lf 111057654505546) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 945847188461338662) (lf 3391773) (lf 3391773))) (node (node (lf 8412490009117514285188) (lf 7895990182247599030312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285802479628) (lf 1004384090159480844) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16846250187) (lf 6272631652368769122316) (lf 16846250187) (lf 16846250187)) (node (lf 3473751) (lf 1098979471933669432) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646761) (lf 14228676692) (lf 1646761) (lf 1646761)) (node (lf 3154468903) (lf 8855364991469339918380) (lf 3154468903) (lf 3154468903)) (node (lf 7852466261) (lf 936838888822538276) (lf 7852466261) (lf 7852466261)) (node (lf 16577880247) (lf 9002758786880050085908) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 954857684640038928) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 16107044928) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 1004413779926663224) (lf 6510321755) (lf 6510321755)) (node (lf 115457138689183988937637950) (lf 828752497295687716) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 92369446043676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736546106405347334) (lf 1135039055815114816) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876131) (lf 1098992666073096272) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 7674755355251759988778) (lf 3326251) (lf 3326251))) (node (node (lf 127005875364007) (lf 8264961092519480180776) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297806) (lf 891789698409218060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 765688909715030028) (lf 16175194319) (lf 16175194319)) (node (lf 3162467) (lf 103361341489212) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 945866979670638666) (lf 155659)) (node (lf 12416524453) (lf 8265096200508301541416) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192777) (lf 1099000914021089292) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 891789699013197836) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049483) (lf 1080977171206242382) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020234769) (lf 138550143057966) (lf 3020234769) (lf 3020234769)) (node (lf 103367511432038939215052822) (lf 122606687289382) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754200461496) (lf 9002857866071852417044) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101165808402580) (lf 14362001424) (lf 101165808402580) (lf 101165808402580)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 122608163848252) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067521) (lf 90166933520420) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 900805692213428252) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13960290502) (lf 9150593976835685220424) (lf 13960290502) (lf 13960290502)) (node (lf 827429) (lf 134153237332056) (lf 827429) (lf 827429)) (node (lf 3522881) (lf 97863783481394) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 107213926793232) (lf 990906274479308880) (lf 1089541)) (node (lf 8633859947400709554314) (lf 8264925065921484406828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12470512453668972429395) (lf 936853735786283028) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 2007157) (lf 8117513225325939146764) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 1080983770423492698) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 8855419035764380090414) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769429) (lf 122606955888682) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329366077) (lf 945837292588253204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 131948912050192) (lf 1286173) (lf 1286173)) (node (lf 103916332482716) (lf 9150593966940080570422) (lf 103916332482716) (lf 103916332482716)) (node (lf 778319) (lf 122608834936902) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 891803991590617126) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 6862963506918730334248) (lf 1400995) (lf 1400995)) (node (lf 761931) (lf 9150666041026793046100) (lf 761931) (lf 761931)) (node (lf 62129453998121) (lf 134155384815724) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440975) (lf 936849884542795832) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1237127) (lf 1008913530189774888) (lf 7248609368) (lf 1237127)) (node (lf 7315234829) (lf 954857684640202796) (lf 7315234829) (lf 7315234829)) (node (lf 8929206034056095482002) (lf 1099000914557960212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 7748371182666264117268) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161240211) (lf 954855485616750608) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 122607492595762) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975676) (lf 7674593222366639472676) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638221) (lf 1135023662652096528) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 981901273039798336) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 1098989367538212938) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490079) (lf 990883184735125542) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 1004393985764278284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194667) (lf 7674584201973245181964) (lf 7584194667) (lf 7584194667)) (node (lf 3277145) (lf 891816087560699964) (lf 3277145) (lf 3277145)))) (node (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 8265105209906579554348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820693) (lf 105014367027236) (lf 6241820693) (lf 6241820693)) (node (lf 9150697582724241866934) (lf 765693307761541140) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659591) (lf 1080958476085461008) (lf 5838659591) (lf 5838659591)) (node (lf 33539064487979) (lf 117661166649416) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 105015709204536) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 846766895805202468) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 8264898035527627112476) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 8265069196502723313736) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 122609640079442) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 8117504234619358806058) (lf 3359031) (lf 3359031))) (node (node (lf 8486322021408760414342) (lf 7896044225443127574568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465225) (lf 936825694683004940) (lf 5436465225) (lf 5436465225)) (node (lf 16040911055) (lf 7453313345080875483148) (lf 16040911055) (lf 16040911055)) (node (lf 3178857) (lf 1098981670956892220) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 111057922883658) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 8265105207707556298792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573321) (lf 1004393986301149204) (lf 123709085573321) (lf 123709085573321)) (node (lf 8255332435) (lf 909804096448970764) (lf 8255332435) (lf 8255332435))) (node (node (lf 94567463469188) (lf 981901280086278228) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583670289) (lf 8855274920576303972398) (lf 7583670289) (lf 7583670289)) (node (lf 1108007568553951430) (lf 122606687453222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 7748542319452104507412) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127819) (lf 16643981328) (lf 6107127819) (lf 6107127819)) (node (lf 33539064438813) (lf 136354072559706) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 1004413780866187334) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969249) (lf 90167202086948) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 1116978477548437532) (lf 4362346513) (lf 4362346513)) (node (lf 7181393995) (lf 8043744299713359953998) (lf 7181393995) (lf 7181393995)) (node (lf 7047274567) (lf 120953259155548) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 846777892263657528) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 113260637044752) (lf 1098992666073202768) (lf 2483200005)) (node (lf 3020251173) (lf 102266124582956) (lf 3020251173) (lf 3020251173)) (node (lf 12470512453668972421138) (lf 105013293285396) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 13724918087124272316500) (lf 990868890010189836) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035389081661512728588) (lf 1117015865977405536) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1089973376620322978) (lf 9150666020136072118318) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12691792317210438565960) (lf 860290894866645042) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 114852675792889672658288700) (lf 81370840498196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 981894675969933328) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150084252) (lf 981886979388473402) (lf 138551150084252) (lf 138551150084252)) (node (lf 1827023) (lf 936859779543466058) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 909818391442309158) (lf 3457297) (lf 3457297))) (node (node (lf 10773348923201055662114) (lf 7895981175048344272936) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7315480589) (lf 8855446079352376918102) (lf 7315480589) (lf 7315480589)) (node (lf 108807751456828358694338600) (lf 6936642381429482881036) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195219) (lf 9002956965054864048184) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 107213926957100) (lf 134148204101736) (lf 13355835527)) (node (lf 103915460059277) (lf 1080958476085624876) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369429) (lf 1004400584444756004) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 6272640663966070390804) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243008891726479364) (lf 1116985074618007568) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 105015306715186) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 747687705345048612) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506572181645) (lf 1008926169741606928) (lf 121506572181645) (lf 121506572181645)) (node (lf 598021) (lf 1008923970718318656) (lf 598021) (lf 598021)) (node (lf 876647) (lf 114355585351760) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 6936804527508742930474) (lf 3227941) (lf 3227941))) (node (node (lf 88859811084653856798556166) (lf 116559507521576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405666967751) (lf 860285394758287372) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 6789149493632830849036) (lf 7584194605) (lf 7584194605)) (node (lf 3318163) (lf 909830486070214716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 1080966176089964602) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9298276000423524368428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206611) (lf 105014367158308) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305946681) (lf 7748461254658811691028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1499287) (lf 95661806960656) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 138551887888456) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 122607895412792) (lf 6510321749) (lf 6510321749)) (node (lf 2056415) (lf 891802893152731172) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 8264925057125391384604) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 8265096218100487585864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 115461539594322) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 93465468403754) (lf 3359035) (lf 3359035))) (node (node (lf 31338833174565) (lf 1008898681950699560) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412361) (lf 76972190007308) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211025) (lf 828739304229896204) (lf 7584211025) (lf 7584211025)) (node (lf 3342697) (lf 909835983628353606) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1098989367538319434) (lf 1204359)) (node (lf 129204361732267) (lf 9150593959243499175976) (lf 129204361732267) (lf 129204361732267)) (node (lf 123159329751240) (lf 828743701672427540) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443662547) (lf 9002920912068589207564) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 1135023667417153620) (lf 1171471) (lf 1171471)) (node (lf 7583834129) (lf 981880382318706734) (lf 7583834129) (lf 7583834129)) (node (lf 9076798001593970114710) (lf 1004406082405629994) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 909808495837659156) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 954863182198259728) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 138553498501216) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344028) (lf 108864469663814) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050865) (lf 7453313359374526644262) (lf 17249050865) (lf 17249050865))) (node (node (lf 15100813469) (lf 8265069172313467502620) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212802) (lf 9150666037728258162766) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 1099000919389798492) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 891813887195267128) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 131952334995472) (lf 1098993765584666706) (lf 1220741)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410819158163) (lf 990873288258060308) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641320661) (lf 990868890815528972) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570453523) (lf 10469212176) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 909832140035276850) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 990873289130475540) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 1135017065582231568) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 963880277192015936) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537184) (lf 122609103208522) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227925) (lf 936839988938145830) (lf 3227925) (lf 3227925))) (node (node (lf 95119098552453) (lf 95668786282536) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315628113) (lf 9298240000213807661152) (lf 7315628113) (lf 7315628113)) (node (lf 7315742763) (lf 666609717644263436) (lf 7315742763) (lf 7315742763)) (node (lf 3424597) (lf 1098979471933505592) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384583) (lf 1335360) (lf 1384583) (lf 1384583)) (node (lf 95119165653132) (lf 7896107278036934131756) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327135158293) (lf 1004411579561197604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 7674593213570546450452) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 819749693805658128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023593) (lf 14227767360) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 1099000916571226162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 765702103586127908) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 1117015860944044048) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687899719) (lf 1080987063388209216) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 114362027933776) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 7674692304856976687146) (lf 3162407) (lf 3162407))) (node (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 1004403881369075724) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 747674510937079820) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 9002947960054632546364) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13624369291) (lf 954873085252239432) (lf 13624369291) (lf 13624369291)) (node (lf 7583686701) (lf 109962840309806) (lf 7583686701) (lf 7583686701)) (node (lf 134155184283858) (lf 1099000915631702052) (lf 134155184283858) (lf 134155184283858)) (node (lf 113643749955258445145505848) (lf 828743702544842772) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159239) (lf 1080959575597105168) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 131955220676686) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 936852082962071612) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 909817291662245924) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 109961632350236) (lf 1269903) (lf 1269903)) (node (lf 5973286983) (lf 8043744296414825070664) (lf 5973286983) (lf 5973286983)) (node (lf 7852597349) (lf 1099000918718709842) (lf 7852597349) (lf 7852597349)) (node (lf 3244349) (lf 1098971775352274986) (lf 3244349) (lf 3244349))) (node (node (lf 57728185999399) (lf 7822320299542938452008) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 105012756545548) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584161873) (lf 7453331359479384997900) (lf 7584161873) (lf 7584161873)) (node (lf 3285391) (lf 990900775847395398) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 936859780147445834) (lf 286725)) (node (lf 101716168335525) (lf 9298059825442386935848) (lf 101716168335525) (lf 101716168335525)) (node (lf 7584096337) (lf 122604942622732) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541456) (lf 7674737324360576057356) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 24740957921293) (lf 1135017070347386952) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583834159) (lf 123156980039726) (lf 7583834159) (lf 7583834159)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 846758099712180244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319061) (lf 13422362640) (lf 1319061) (lf 1319061)) (node (lf 9224227824150620029082) (lf 136353669906516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 105015977771068) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 945846087607533604) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 819740898383806492) (lf 1826967) (lf 1826967)) (node (lf 7047159881) (lf 8265123239698251857992) (lf 7047159881) (lf 7047159881)) (node (lf 7315693605) (lf 12818677848) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 936846586007912498) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3408255) (lf 114356457766992) (lf 1335443)) (node (lf 129204361715851) (lf 7600842279266732589100) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 909832138022010900) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 936825695555420172) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 1117010368419266646) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 8855392014166615818286) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769431) (lf 1004423674591936554) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 9002947938064399990804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 116553870213136) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021037) (lf 1008906378532094006) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 108858631249990) (lf 794719) (lf 794719)) (node (lf 1157563659344281824) (lf 9002839861568947552294) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 417827) (lf 6420241649148895789096) (lf 417827) (lf 417827)) (node (lf 663627) (lf 8855446078252865290324) (lf 663627) (lf 663627)) (node (lf 1108016365720617126) (lf 134148204068959) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391821) (lf 909828286778523704) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 981891931620196380) (lf 120953259130968) (lf 1105927)) (node (lf 7315234853) (lf 7379517379178834346028) (lf 7315234853) (lf 7315234853)) (node (lf 8043744303020015894674) (lf 81371108990996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 6125057704176870785044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013723795) (lf 92363272028176) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 131953610063926) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 1004418177570586674) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224522429) (lf 6789149506826970382372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730843) (lf 1008922871206674448) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362575905) (lf 954876376337989696) (lf 4362575905) (lf 4362575905)) (node (lf 1153045214564942032) (lf 122609103339594) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490077) (lf 91266445148198) (lf 3490077) (lf 3490077))) (node (node (lf 1026913085091496068) (lf 8264925063722461151272) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 860277698176778252) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 6789140486433576091660) (lf 16846250155) (lf 16846250155)) (node (lf 3539287) (lf 7674737350748855124028) (lf 3539287) (lf 3539287)))) (node (node (node (lf 109962438164612) (lf 14362894422) (lf 109962438164612) (lf 109962438164612)) (node (lf 96218744414351) (lf 8265096202707324796972) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385237) (lf 1004417077119418404) (lf 5973385237) (lf 5973385237)) (node (lf 16577781975) (lf 6936741465019331723284) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 963864884028997648) (lf 14295474325) (lf 14295474325)) (node (lf 16711622825) (lf 16643981376) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 936849883938816056) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 828752498369429540) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 6715371533333206204444) (lf 270351) (lf 270351)) (node (lf 12027736550504451858438) (lf 1135043453861691456) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925351) (lf 1099000918584492112) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 909820590197129258) (lf 3244337) (lf 3244337))) (node (node (lf 6715398561535624495238) (lf 8855256902879259574312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125265038) (lf 1004411577950584844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 801717706465624076) (lf 16175194287) (lf 16175194287)) (node (lf 3260771) (lf 1098981670956761148) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 9518673074317735018500) (lf 3449251) (lf 9002956974950468698186) (lf 9518673074317735018500)) (node (lf 101166412513444) (lf 8855392010868080934952) (lf 101166412513444) (lf 101166412513444)) (node (lf 53331750363153) (lf 860277698713649172) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679251) (lf 891789699281633292) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293049477) (lf 1080977173353726030) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583670313) (lf 8855256906177794457646) (lf 7583670313) (lf 7583670313)) (node (lf 135804116164807) (lf 1004423674323501094) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 7453376399873705295892) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 14630469648) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 131955757547606) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 1098983325056270396) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 90167201955876) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 963856087936139292) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 9150666034429723279432) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 134148203995224) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 7453331383668640809016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 1335312) (lf 9003002014245277368400) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 8855220876281263800364) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12470404365078758055954) (lf 936830092729516052) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 66528306159701) (lf 945832894541742092) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892968591) (lf 1117012567442522202) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 9298140893534214635566) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426865737) (lf 1098983323848310826) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329235005) (lf 945837292856688660) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 136347495432208) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198956) (lf 9150666024534118629430) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843423) (lf 1098987173548294214) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 891803992664358950) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 774711499179786280) (lf 1466531) (lf 1466531)) (node (lf 893003) (lf 9298276022413756923988) (lf 893003) (lf 893003)) (node (lf 66527500509225) (lf 6051198665889813790732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457359) (lf 936849884811231288) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1368199) (lf 1080956280485314600) (lf 134148204068952) (lf 1368199)) (node (lf 59927477723173) (lf 963864884029161516) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 738671708655091732) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161436819) (lf 963862685005709328) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 116560715481146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 990896933328093234) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 7748380198661611896868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 981902372551442448) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 1008922871206674496) (lf 1728707) (lf 1728707)) (node (lf 1153045214564843680) (lf 945870277333106768) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522847) (lf 91266713714726) (lf 3522847) (lf 3522847))) (node (node (lf 30239724199943) (lf 102265856147496) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 860280996711710732) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501035) (lf 738667310608580620) (lf 8389501035) (lf 8389501035)) (node (lf 3359067) (lf 9002902924058358759484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 9150548925446248644652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 122606553071652) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 9002776801278559600660) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1116987273641295888) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 123158724870216) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369947) (lf 122607895248952) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 846766896878944292) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 9150341751067296202780) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 8855365006862502707272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 1004423677276291154) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 936842187961401386) (lf 3408183) (lf 3408183))) (node (node (lf 8486322024707295297670) (lf 900812289283194920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 945832893937762316) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 7674674273965792755724) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 1098981670956924988) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 990902975675990090) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 8855401018067335692328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132505178595529) (lf 860280997248581652) (lf 132505178595529) (lf 132505178595529)) (node (lf 7718199347) (lf 8117477196528920117260) (lf 7718199347) (lf 7718199347))) (node (node (lf 94568470126730) (lf 1008922877850550356) (lf 94568470126730) (lf 94568470126730)) (node (lf 4362412049) (lf 900815587818078254) (lf 4362412049) (lf 4362412049)) (node (lf 999917328870719638) (lf 1099000915765919782) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 909808494495481876) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 16912449552) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053717661) (lf 1004417079401119814) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969217) (lf 1098968476817358884) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 7896107269240841109532) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 8265105228598277226574) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274535) (lf 120953527591004) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 9002857885863061717048) (lf 3260741) (lf 3260741)))) (node (node (node (lf 172037) (lf 116561319460880) (lf 990907372917162066) (lf 172037)) (node (lf 4094009387) (lf 11543248940) (lf 4094009387) (lf 4094009387)) (node (lf 120410953392339) (lf 81370236518420) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781798484) (lf 76972793987084) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 1135030264486920288) (lf 1204243) (lf 1204243)) (node (lf 1089971177395601554) (lf 9298239972726016966702) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12691900403601495457864) (lf 1004406082942500914) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 114852675792889672121417788) (lf 81371108933652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1008916274136809488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1116994970222854202) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1004417079669555274) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 7748569350945473429542) (lf 3490065) (lf 3490065))) (node (node (lf 88255274378863047984037892) (lf 8264916056523206393896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 761937) (lf 9150593984532266614870) (lf 761937) (lf 761937)) (node (lf 108807751488355205353373736) (lf 7453151215494289850380) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277139) (lf 990893079266000952) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 1080958479508570156) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 1116987273641459756) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241820755) (lf 860288694903832612) (lf 6241820755) (lf 6241820755)) (node (lf 8121147447) (lf 6789149498030877360148) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 1134999473395925008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 138550948364346) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 97863783407666) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 6936741473815424745508) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 1080983764853276688) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221260487163908) (lf 1080981565829988416) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 942183) (lf 122609505861712) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 7674674290458467172394) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120682653817520134) (lf 117659019165736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858267791) (lf 801717705861644300) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 7305658327697637818380) (lf 8389500973) (lf 8389500973)) (node (lf 3375457) (lf 936852082492309564) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11476787339) (lf 123156241842240) (lf 11476787339) (lf 11476787339)) (node (lf 3154485289) (lf 100067235512366) (lf 3154485289) (lf 3154485289)) (node (lf 121510330785941) (lf 105014367191076) (lf 121510330785941) (lf 121510330785941)) (node (lf 66527500640313) (lf 828743701202665492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1761431) (lf 900815587817930768) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 117661569302606) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 1098983324787834936) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 7674755351953225105444) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 100066027552796) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 8855392028460266979400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 115455969452114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 93465736839210) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241189) (lf 1080956277062369320) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434569) (lf 122604942458892) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 828739304498331660) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178861) (lf 936857580050448454) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 945870277937086544) (lf 1597575)) (node (lf 102815948431499) (lf 9150666016837537234984) (lf 102815948431499) (lf 102815948431499)) (node (lf 131955422773448) (lf 860290892853379092) (lf 131955422773448) (lf 131955422773448)) (node (lf 16443662515) (lf 7748569336651822268428) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973579) (lf 1008923977362178134) (lf 1140973579) (lf 1140973579)) (node (lf 11216124825265393434640) (lf 1008901980485582894) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 53332287348821) (lf 891817740988891178) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315707) (lf 9002920916466635718676) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 1080963973643681808) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 136355548954736) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 108858027212870) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 7674674288259443916838) (lf 17249050849) (lf 17249050849))) (node (node (lf 1843361) (lf 8265105201110486532124) (lf 1843361) (lf 1843361)) (node (lf 981897982089117834) (lf 8265105231896812109908) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 12818677864) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 891813888269008952) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 138551552344080) (lf 9003002015344788996178) (lf 1351813)) (node (lf 59927477723179) (lf 131952938975276) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361377491) (lf 1004423673115541524) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 990868891083964428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 774711497837576208) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 116560447045686) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 936853737799548978) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245757) (lf 9003001981259928535060) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 1008919572671741968) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 1008916274136809536) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 990902975072010314) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 936839989206581286) (lf 3277077) (lf 3277077))) (node (node (lf 125905692598437) (lf 783718698434543656) (lf 125905692598437) (lf 125905692598437)) (node (lf 893021) (lf 9298276037806919712880) (lf 893021) (lf 893021)) (node (lf 7181262891) (lf 666609717912698892) (lf 7181262891) (lf 7181262891)) (node (lf 3359063) (lf 990893080339775544) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646727) (lf 1597504) (lf 1646727) (lf 1646727)) (node (lf 103365704237196) (lf 8265042159511796252716) (lf 103365704237196) (lf 103365704237196)) (node (lf 6241853525) (lf 909832139095752740) (lf 6241853525) (lf 6241853525)) (node (lf 16712130775) (lf 747678907909849108) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243039678521843716) (lf 94562295316496) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1405158271937331240) (lf 14362001472) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9224371956382669815962) (lf 860290895269298232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 765702103854563364) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939732) (lf 1117024657037197328) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47833655336967) (lf 1117015860944044096) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925349) (lf 114356189388880) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 846770195413827626) (lf 3211559) (lf 3211559))) (node (node (lf 100616656707719) (lf 136350717116456) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532684431) (lf 860290892316508172) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 747674511205515276) (lf 7449731119) (lf 7449731119)) (node (lf 3490145) (lf 945859282820808764) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624500363) (lf 963880284506996808) (lf 13624500363) (lf 13624500363)) (node (lf 4362461225) (lf 113261375242286) (lf 4362461225) (lf 4362461225)) (node (lf 120960574963860) (lf 1004400584578973734) (lf 120960574963860) (lf 120960574963860)) (node (lf 136905775554745) (lf 9002839851673342902292) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 1116988373152940048) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 136353267253326) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 945860937725395004) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 909817291930681380) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 7047028807) (lf 8265105225299742343240) (lf 7047028807) (lf 7047028807)) (node (lf 860261) (lf 120959097602136) (lf 860261) (lf 860261)) (node (lf 3277117) (lf 828760193877082162) (lf 3277117) (lf 3277117))) (node (node (lf 3825541157) (lf 7896107275837910876200) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434513) (lf 76972794044428) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 846753701665669132) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3408241) (lf 108858631192646) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p27698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa87cc1c50e361c0a87bc34b0a6a14cc1bb50f580da0852879c21b043a0e8a3b4c8150ed1071e0d48045038d0a0e141829911e943c6067844c85830cec16050ef869601540578376a1db0b1483e50eb8056420c15782cea1d30f0c71050e78086026a872c075073d438e08f811b073d438629980ff005604640c650df8fb21d1640e8744838b1a6434b8576813706a40e24097812e004c04d41eb835607aa86ec075074141f60d5907ca1b7436c1d883af1c4d436e80483c31c21436634d850f0da1427629a80af2139435e03a83a287cb0d2c13983e500b60dda86ac50f06561b4a868c3bf0782389a866cf3f07863762863ce23078640b285fc78b0fbf1f843ef50b38bc21c0a847c52f0a26152a845c629019e0ada0b2c6190aee1974326416382c605c40b24fbd88e202e406e4f7f8b0206e27acc59b00920d9a677c5e70c0d000e0018fb899db00ec04947b783421d440dc468d8d3a1c0a344c68d0dd21a223b0c15901311d7638e86ca8e7f42543c8400380063eea398c201046a06da001d0c7000511be355846f0c6d1cbe22780da8e5708047724003a17e3ef42b1855f0f6e1d4439587b3000600ec01e8df11cee0ec41e084711f463edc85983a280071edc3ab872f0e7e1d747728039000642fc7de85650ac600ac05b87311cee11c406d4731816e1d6439887990ea21cac3d990bf1f7a15e406180c51efe3ecc308845908620d5c24387608f6f1d747728039034215e410081b88ebb000c85f8fbd0aca158c01f8fbb00561d742fc8233016e3eec2bc85630abe0f0c6f8825704a63e447ac86ad0b7a17643fb872b0f660ebc1df8fa31f6e0e8c25d84c91f6611643cec60f08651d763ae8763a1ae37c23b0c5630aba0de41bf83751f391d7601f809483af066c086400380221e747dd80031f22075c01980371be239dc12b81530121075e3ce8fbb00063e442b2855f19da33bc77280311be2075c7ac825521a208ba0ebc79d1dca013c79081f71f76068c0288f9d0b2a011c1328763211d000e2bc90bf1f7a011c0278f2100a23e742ca801d0f3a1edc7ac80031dca00cc6f890d921b5000e11f85bd0006068c85f8fbd0af215942b081f7036a1d44395875d0ec21da40eb821721160af417582bb1efd1ede0278f21034615e48668ee503ee3eec3db824f036943363ce804d009600446768cef006600dc6f88e7704a6024409e814903191e763ce90cd1dca43547ac90d71be2094c86dc01101294346026804b0022434417c818ca1af0f0c7dd50d58f3a013c79090cd1dca3eec0288f9d0b2a011c85f8fbd0af2435c86a90d9846616f40d182571f221ab42fc81fb04ca17640ea90890fed435e7dd8011078602546f847fb90161fea86ac3c31be1434e0a18090a1a3053404850cd809e3c840d1857903ee06e23cec0511f3a011c00e87590e621e643a8872b0f3a165485f8fbd0af2158c2b0837f06ce0d5c243844f08b211247d947b78abe15940288f9d0b2a013c79087510e561d7402381a303ee0754131823103ae0af43ab872f0fca013402590bf1f7a15e42b18ced19de43342ad85bb1f460e8c094818d020e1edc73b50cf8d5a18da866c01d1f7a15942b08611056e3dfa865c5f90b6542fe7dd90cb217e163c77280390af243242c78ee5048e3eea865d0c71f75432610081b6a18f0ebc1e18fa300ea37c285fd0bf1cee0efc1e18fb71be243160aa80410125430e08380bea17f1d643988799217e43061d78fa2a17f158c2af90c1217e0e8a860c58f1dca00e47dc85790ac615741ab83b906f20dfc7d58f9d079e01441b950bf88b611b485f47b78f6e11bc22e90bf9f6e13247d947b78f6e201c85986370d563eda85ec66b02020b3a85dc0bb01b542e60838103031942de2c581baa16b19ac0808498a16712ec2648fb32163183c857c0bb086542b63ab90ab8ffa1cfa854c7570e5e1cfc06d50a78bca181a852c17502e609cc37c82d0a147179c13950a18d36136a84fc52f0a9d182e1a6909e8c0b1814375860aa13f172403f83a0817f030405f818ca11f08ec847509d8be20f9284dc3430be209ca138c34304e1418629a85f107d11b5609e8149011a063405f90608da71b4c37386d4a0c306ac049802b027a05248305073835e41ca84cc53507c9425e840818c8f471f543d150958e561e72849c1a9038d001e00380010b2e0752845c007000a422a848c8150ec1423e00380030b7a0852846c0f703191fbe39787b686cb16541b2472d8e5a1fba845c2ed0c220aa23cfc72d0f3d1d8e3af81d484db0d0c136475f8ebe205c3b15089902a1d72843c1a9039142163ee873590061cd207fc0fb01fe00aa841c0fd01f200aa840c0f301e200aa83fc69b023e136a83ec05b03d941ee06182b68ca31bbc375821b04e1192e32885610c9541e61238245046a379283bc1ab04ce08a26e7cf0f049a373a4a1c94b128e129c4a150758bfa17ec7e050738186187c15b50718236047c1d1506f87620f0c7d4506d8dde1bb40a0814b031915ae0d5801f0ad607ba835c17502fa05820dbc1a1036d419e37786e7023a0c1a832d06520ce41a65c584091271419e200840507da24fa832c403080e0fc45b650638dde1bb4029906180ae063282fc287053a23fa82ec04101d5416e228845f1d55416682c8e390782412282cc3c3077e38d282bc1990691) (ReplayFast.packedGroup 6 0x465628a9188a32742fc29f519181ea04328c7c0a30795463603a8098a31704e486f853ea31306742a55187809a019a8c2c1130d2210a426247338f521cca8c1c5e704e145f62f88270a2e70144033516784ae441a8aec7ef0f2d456e34884c4a27b1adc893c7fd0fb1446e3cc874c8ecb1d943a7510181c604323f4c40912290136025804d031905be0b787e8a1ff16248b750fb86d2126a87ac03f038143ce2f3826e8ef71dec3f150eb819e18a415c50d1807e424a863c011003a03aa85bc34322f942ce02090fa87cb0d0c1f250a58b121eda82bc34f22793ef61a090ea9eff0d0489348298686446a413c1ab22cd2096388910088df160c23748238b16433a40ed0d1218d206e19f9172902f14bc8ae48158516456a407c69921650a0e14d828290170cdc87f48078b7e43d2401c34d21e505de0bb90a48fc300d485b47d583423dfa3e9c0371f791cc62c08730854b069c15241b3834206ca10bc1a5042d08560d282148a7f149c29f42c386760b0a0e9c1a303a507560d181d485e30ce417841b9834206e20dac1a1036906ee0d081ba8553069c154478f866e415a1a4c3370691131e29484c6879714b41e5474b8f1e1d2a3c6c78f0f191dee3c7877a82df1f840b747478fc21d1a3d8c7e10f611e063f087d28e6f1f8439b475b8f021d6a3b5c7810ed51ee63ea87b89003200c40047af90061eba3d2c8030f491ef640787bc8f87203c3e147fd903a206a3e8c81d0fa11e9e40e87a68eef20743bb47e7904a1f9a394c8250e511f3e41287ce8f7f20943df47a9904a1ea23bac8250ee91db6412876c8fd71ff440347cd8ffa1f323bfc7fd0efd1df6405877c8ecf202c3b347cb902e1f2a3b9c8170ee51f9640a87e4801f205400747b3902a1eca372c8270dc91fa641486e48fcf208c372455b8fce156a3f2c7e50ab51d3e3f5855a8e9b1fa42ad416f8e9a05ba3a5c74f02dd1ca63a5816e801f1ca400742f386720bca262c5290989122e295848a891b14ac24643c98a5a0f221e6c52d079914f6293853c8a73149c29c453b8a4e14ea82dc46720b5457e0cc915e8137082404d5157867e455a850c5312141153e297854ea27714bc89d5135835644d2889c533222545060d69140a2570cfc8955137869e44da876c5a521d944160d49104a20f06a488350fd832e43f2036c5bf00d9438e1a690e2a1cb0d3487250f18c5243c286bc34d21ad423e0ce908ea1bb0d3486e50a38686428a83fc50f20fd09be1a1826e84eb0d0c13a41c1835207020e1c1a903850fa629a83e8845306b4114422d835a08b2115c1ad0455135e29884d6874b0d341d2439f869a0e7a1cec34d073941ee0d7907a87c714d41f143e18a6a0f821f3c53507cd0b361a082cc85a30d0416842d386820b4a222c34f08890c2e19f830a860b0cfc1824303867e0c0a0f6c1ab03d907a60d581e883df06ac0f7422f835a08ba83bc07720ed0ace0d782b2856f06bc15b444d869e1132223c34f088d079e0d581e686eb0d2c1ba449d8a66127224dc53309351266299849885970d0416542cf86820b3a328c0a70ca10aee0d782ba856b06bc15a42b9835e0ae2118c1ad04610dde1a5837686e70d2c1b9436f86960dba1b8c34b06e10e861a683a087470d341d1444b869e112a24ac5330929125e29984968a9714bc2a544df8a62137a26dc53109b5136629884d889bb14c426e5071869a41c22a4c52f0a91151e29785468a9b14bc2a65165869645928b0c2e522c144ce1a79132a24306b489051818b1e071a85ac5332169422e0d7908aa17b0d0485e517f80a607aa8bec0c5017e444c877517b806e0d5a8bcd14901b91d063ea874101b545de2b486488ee3203c3b851758bce180a8b9c219060545ae573916b13bd45c608e815aa2df18d41ab8799101145b605c914aa2d70a5c48a5169a21220228b3c05322c607aa8b2c05b0b4a0dda8b1c0ab014e00aa8b0c3410cc203d4167515f8a4e1c6429e515d8a22152a8adc28d051e24b2754c46508b211c47544449869e11228acc46508e2397a04dc1a9007e44d42ae809a8e931e3c3a451578d3a0c122a0c5270a81455625684a31429454e2f185e10aed45461a080f50595453e3ed880d901e203270ec3af078638728a6cebf08b640fa8a5c03701b645268818356889318a42245147823602340ad51458e3a1b328a1c19f021911260678448a2830d342e48576a27f14bc0cf871f0a950c1e19f8306a27b112c22280fb093544ee0cf854a8ecb1e043b25139833605ec0af5137818a112a89ac04f03d944ce2988533088944c62d1859f0e050a9e0d382a6a25f0a24551512d869e0314224512b8d3a0c1a859c71d216544a61a78448a24f03d41684309867e0c22892c33f0d3a0c22891c11d02c144862e4807f045d447e28a842484e70d0c13941c98352163c0e4511d8afe16d288dc26f223317bc2f58576896f122425b454f88361c942a75117a22e44641d78e3ea2330eb488bce1b077e385a88ac6f10dce1a2a889c0f70931444619f861b0c3e0c2a036c1a500da085a887c1a904ae4412886d10b0c96187423f47998faa1e62885c58f0c9144263ea8740a20f010c0e0510580860722881c79b0e871e043a146a78ace15a4353507d8b4a41f2880c4ad0a791ffe40d881d0ffd43fe3868348a1fb149c38a84130a7d43ee04686d500a6)) (q (ReplayFast.packedGroup 6 0x67c07b854b0dd2126a33cc655095219e22adc7ef0ab5483637486f90c051f161a1818c8f7f00fc01547af832e028c90685408db3028c3e287bf0f5e1f5c1e686d92485494e1c3911ca4a304a435284daa4071c2c901524f8e461a1a926c51324971c8c8c45249864e4492923c723083e427a922c7192485418e375906304e5490e0cb840f0a810b0e32c80ef058520862818820a48316341ab5127a24e1aea410c3191041488e0c99222a47f09341238dd09f8b3c541228e40826b04d47e0867520a904d633886771f8904ce09981351b75373e6e78247048a38e291ec101093948ee348913ca473195433d52378232056a80cd11707620f0c80c5235819a03240c65233887a147a918d015076238e24d1c4fb09fa13944d1522f886e1252916c19d0a261522915c33f023a0632914c11d06110b0607782c090db0ca44364b9d8d2a46aa1f7c40707de2e72913c11d2255489630f864ca447044434a84e905e61de409c4a8b823a2a2a910c5f1122a02bc139880303b607741ba83e883c702ac0f18272a43f038c074802a812300ec048521d886e126290dc07521b1486620f91fd8be247f290bc26d03060b4a90ac5c7045d484e073815ea423064c20391daa41f1a4435b520d8796482e3d787dca4130b2c33282b8a40f030c15952058202126a901c53d224e1ad289ec70b227948068b18272a3ff0d3c1a684d8a3fb02bc13942c18cb20b028ead09d22422452880c05d00c24204880802a8f5b47543d651f98246063258fc6e90dd62c7a8e9c74902711de63a38778904304443498821027146be10d8270a2fb0764137826d0df22c6a58fc1d904e62c6e0c182d095ff086448ac0af22f9194648a91d3163e19441f591f915fe17948d78b1b23f71c9430351f987e619428fbc11901c2057a8f3c03d009a00aa8f1cfe708e23a1a8ebc5a106e946be2048650a32b157c2b7864c95e7087c579516b80e6436601d809495cf46e41ab465195ce2454328829d0c0a2c7a84bc725213d2c8e0cd815a962b1c746774af3855600aa56ac71f23292a2e10c9124930704444c14a418232046c01549df81ee126a4c1c31915e521be3e887aa90db04748924651922a478c48a91af15ce0a1454585e70ca22c8c36ac71d0c05194658d8651130646bc5738719122a479c1488a41052e277c1428a8b162a14fc3eb877510de21b486c808f212e1b5456a916b02ea47da36ac983235e24543288ae7052e277c1488a41050a2a2c58d871923ce2c5429f87d70eea436484b808f0bce0d0c4378693062634148eb80af214609c436a82110336057c08782f2a3af2c6c4c191af15ce1c6448a91e70522290414b89df050a2a2c58a853f0fae1dd486c80830fba1cd457f80a30169425e046808f10de21b40a2814f0686019420e8535015e425a86cc65115ce21bc43690d923ae2b5286cd16b02ea43628ebc3430d260c4c12f826122ea084410d81bd0dda0bcc087819b2102475c0c651f7823a206c8b5815f0186458a86cc11d103608648b5815b018609640229162962b194427d84e516462c5438e90d8a3eb198c38151f38722177c1e551f18c461c0a8f7c19b02bd47b63968752a3d741c41f451e98f161f7c2a0516b823a45aa8f3c19515cd47963518308930724544c191e3a3a62c7c5738285151647863929174a3bb08648d9817d224946f60c791db063246f24c1c983163613f448a8089031e46bc57387190a7e0a14545829123ba2c8c8efc71d22e9477652087d90e8a063c328831f237a04e456a810f0226086458a86a50611476e27f91b78e1614fa8d6c2190dce1bac184817d236545ae10c91b3211b1bcc1844af38d260bca3f4c533211919468d789150ca20fac3f48b1b0e4a46b23f4c7e90ca346bc8db86510e4a0674579909e960f1adc3fe878495e746dc8d7819d0e4a152c8d7841b15e646dc2898351160d19468db819b0ca245aa3d2c7a50fb945ae30291ae8ca319448db891516362b9c1488a4106562c8c1928ad50d2646bc1428a8b0e32065c8b5886f10da13ec29f87d70eea179c18691d7214609c40ed821104360954179810f02ba476607280e10055475e0578065083919468db891516362b9c1488a41050a2a2c38c8197235e45ac186886f10da13840ab853f0fc61e343c782d500ca4764677865123ae04328ecc41d236e051c8d785e7068645ac437886d0a6a02bc0c682710436475e0309080a3ab1f0c24651d3853a2b9a8e8c43722251fe639687f8a3731d6c3cd51b7922a46e48d7871d236e2b9a8e7c5070a95131e34a8391098d172e10e85caa39b420c16851cb8d4a137a8e4c4df09ba10dc29151b993062c8c8dc8b1b09fe1c2c0c9830d122a1024044853f0fb21f743a28735027205ac05a51c7a36212728e2c4a523870d6c8e0c659237f03bc24651bd822213fc0c987d90e8a022409c51bb81ea0b3a8c7c5dd231d46e68d7872515ce24548dbc28522ea2a2a8dac69f02420ac418551b3843209c28d7d1af163d46c6845830aa35f2b9c14e8914a33b1744384850302261a441c886b7233a131a410c6b70e931d2441051ad87e6429c57f51ab822e131a8d4c04f03d544f689e853ea34f067484f51a5823e13728d1c5a506e9468608984f3233f1a44263519d8f02207a8cdc19b01ce05728ccc1290d4a13728cbc2f3042209c239bc7370f15) (ReplayFast.packedGroup 6 0x15842b78343004208c430680b718064a946ba8d7102fe2adc6208c31221e337c5e74c319aea4a946018341067e0ad42b0856f06860acc0108231156e310430680b71ae24a2c37b86ef0d9a33cc6518c31193533ce0bf8cdf84ca11c401b8341068629dc9418a7a988305fc37b86ef06862f0460b910f0d9a36a460f4ab7867e0d0415982b50ac215bc1a180210462300c9528d7502fe1bdc38086ef19be2f0460b910f0d9a307c62086030d5a09942fc8ab699bf0cfc1a082b3056a15842b78343004208c405b926918064a946b8928b02fe1bdc377834319e6443c3668cdf19fe328c6d4c2650d5a2a32679c20d17b5337e37b86ef0d9a30c41068cde986311c401b833f0d5a364c56b8ae910120c449564c039806446c679817f067e0d041a182b50ade1584618910f195236a4684511b841a49a26d4c2651b4b0d1453d4d718b120cfc1a0858524fe36a23eac58d1aea1f54945817f188235c46d281f30072446a6d2d2a51b494ac600d8094a54f07cc0bf526b86ae4574218526188ce116c6b4511ba19606e2867c0b72295432e22e80bb215142ee0fa926a9b27117430790ce9aeb0cfc1a092069a2707cc0dc4c31867e0d0c95c47d5867e0d04903928b0faa30c468984511869344e01c833f06820d0c15982b5004215bc1188c171a260d5c3cd875b0e61344e1c38c348fab00e40bf81f725161f543ac91090f32344c2388357070e42ec6b44d13867e0d04689927f1811344e01c817f03ee1f543ac91091a2635d419f8341068601cc118856f056935d6945833f0682328c65780bb08b6187c06e82bb025a34a600a80210125344e01c817f03ee1f540bf8597067e0d0415a860d0c3e05fc0d187510fca16f46d44d078bfa16ca64fc27b05222a82648c5950b651e8e30e91288ecb0554049417f9922327c0bf45bf8f461d32036c5bf0eca01b2510c8db14420a1451b4c9f841249820bfc17f0afe163463a417f82fe32424d3c9a7050a26ba5fec45f18d9208e14e8289153118be238916c8b9b1a14115c6730ca107a62b7864882ff08ac94f81e90c2205fc2e68c5b253e34a41d792bd1a2616f495b8c9e8b9b05fc2e68c770072498410581f119e606e433987530e5a44722e6c17f0b9a18b438086ef0dfa0d0c930820b0c06315c34285f90ce62ad45b1828512bd173696085cc82ff0a840bf41e9845618bc63a8d9f19a600e494581e91ae207c4307845903721d5c3f583c310460efc1d78bfd1a0e364c6a18d2f807601d468cc159012518be94f862f18b632e469481a100724a2c0f48d1903e2183c22c81b90ea21d5c3f586372576173e2e787e48c5f0dfc697928b03d207c43178c771aea00e422c90a595ce06e2317c1e903e24a2c1bf8595067e0d041a185cd18d2183c22c804f03de159c2b482bb0042030c1188c0f18a200dc0d285bd22360d5a0f4c33f06820d0c0f381e9003a4a9a2e6c03903420dfc2ca81b9214a1d643a987990e5a0d5c88e85b30c5e17343f2422ba5664b0c962822a9a5f4a7c1a083431972314c66a8039009e079c0f890cb0fa908ae94f833f06820d0c69792c918a6335401c92b10ace013c0f381f1219606dc119823d0455432e0f8859521954ac61a0834325614b2619f834106860ad41598569258f00740f74d2f867e0d0469752c5a53e0cfc1a0837f1a5f32e493f8d2ea5870cfc1a08da524fe334a959c2a1256605fa95fc0eb0656193a95cc073046115ae0ac825a82ff367c1a083430ad606ac0c2817f009e07bc2b383bf07860ebc6c98bfd1a8600ec03a90d70056024c264815501a14ace95c929f00724afc6949261041607c467987d50ea61cb488e86771b0d344e01c92bb253e344c123926106fe07c495952bfa57e4b060f89260a57f00e495d929f048e06dc3a9872d0bf216cc1bf83871a394af601c92bb034e1d3c3ad926103e2091c0db52bb86820d0c2c992b0a5734a7c1a0834318b631ec63b837f24c2013c2ca81f103de17e42b485b30fda4ae41d78c5ea573069c95b8c510b7a1f9430b8c6906820d0c1df83c318e22f1c23a84c900ea112c1d1801d0ace07ba95bc33f06864ad62e4807f04614ace0db90cb8ea61cb486552b1809e07ba957c5bd0fc94ab688480dca557081c0e347b7801e1eda954c56707414a9e2b482baa54b0cfc1a0927ea54715f4951422b84563262649c0b919254a8e308928ea543185c3f2529f86820d0c2d2805b03dd4a7600d8092a537096c04c5299879e182a94bc59506c14a5626490d6a52701441ba5291a15206ea947c67108d218d2946c12d0d520cca945c33f06824a26067862905754a1e3fd85d8a50b13242904229867e0d0c114528385b2036c8b48634a5032b941428a88a4ff187c15a527d930a0c4456b527b85ce1a2a93cc075012549de0aa905ca4eb25ec4bc8313130949ce3388650845301cc1144c9381b642b43ea4c9199221c0437783431926180c2fc8ae515120a144895271806a49aa88ec37f0b2a4472937c6750ca149b630b80bd086149ae85481b8a4d30cfc1a082b50566158400a9092a4cf187489b5265807e498e2c79092a4c30d041a1925f809e079a84bc419212d0ce619c86930fcd2b3656c8313159946e68dc81b6a4bb06b40d5826ea4b71c8430151f18c4e47c292cc6930d6d46be0159163235d06ce01a81b2a4af02240c78138a4ab))) (q (q (ReplayFast.packedGroup 6 0x3002557c287155d32be1858330995314c429a807f0b920e92651c61f0571326e1e18da29933163c8824c7b8a6614c46164c77a2d218da63ac045039131c625a8c698f961e4a631c6ff0dda180a62fc32b0da1316e14a829d149d3166106918098af113c2288c4117e1314629985310c1a183c5f88c45818a1132620c5330a6230c261dc61d226530c60628446985b0d3c8784c2797ce45945e64c218a6614d41bc837f17ce307e028837098371a940948308983315441ab4c17835606a41074c0f80b6468a604c41707cd209629384f70c6220948a7867a98071c84345468d8e3a1a325efc2e105a12f6e1c3857f17ab19dc0fe85b4886701240ea40dd81ba10cc3d98738979f10c40058366978f1a6c26b4bc18c6617442d84ab98ce216c24bbc56703d5204e2e483a28fab47b40db47b78a32047c291476b8a32148c08f84de8e9f0b140f646398ba22dda2c9c0f7092d162e335923c8a23006c1d0446f807206ea114c1f3036d073619f815717bd06162649136801b11bc15981cd001a0612109c0b901b5061622781850f6e334a0c2c44f0309073e38c853e830b05fc19f8343030a307c3ea876b182d06162c68039017242a4409400d839a113c23782b3030a00341098bd51782073c6044213801a0c3401c844f067e1d3c3ac91090452056419886a90a22142c2c5817f0b260afc1098c1a8b2705fc19f834106862ae44bb8a77158a2b0c13292228b1716343a787570fd6336c65886390cea3322114c6f7067e1bbc5e386cb066204b45e780dc801b163401c8593001a303c5e3400d80721d3c3ac91090ea2424419f858b17b604b419682291932113c0bf823319aa16f41328215001a036a5edc44f01bd1d3e2c680391025162e05c80390b15164e227817f17aa2f045ed80b921750616237858d0072073422782b3030a2f545e080b9039e302439790ad0e9d073e30880b90b1a00e40e7823318a1073e0e7817e830b11bc0e682b30452163401c844f02fe068c0c286fd180630c460c8c17188a312c11e85bd0c2206ec3a887590fca1e642c9859b06ae30841dc83af06f230b46138075079e0e7c90e836e9863300c114844f1862163401c8c3b1882314610981ba988308a411a8ca89877163401c8213048e06ea618c58d0072113c0bf81a31932335466d823d0fc2432c3ac8cc50f320d5c1df83b9075e333c65f8cbd0992439466483cf06fa32e2601cc0f0b1a00e43a7875922122f1c3978bcf817230c466a4bc798760efc622474f867e0d040dd81b9046607c4197864305d1073e0f981ce8b17113c85442a3804202520e8c58b0c2206e415387690ea1073e01a858b18b206e20e6c74f08de0acc5e38bc118060acc5ea81cf179e02e42c6803902fe0cfc1a08343157e2b3c54082a3039a06e43a8875b03a1073e05c8c0302fe0cfc1a08343157e2b3c0e78a80978f31045e3846d18a12f1e6208c5708ce35fc2388467178e163401c92a703721d448488d8d02b205fc0d1833f0d920ccc1198265100e119c93092851a71315e61d8c0f1896119461a4c5188be30d25e3c229178e305a620c2291882305c6288c5698b30cfc3ac875722121fac06e928d0c6d315e1a18c5395ba2a0413c8a3a98a308a464c80b90b1a00e41199290845309541144c4182fe0d0c1328a808f6f163401c817f03ee06e43ac879906ae0e1c6644213817242a20e7c2130b1a00e40d181cd039e1eda404c0bd101130c61df8cce981f0cfc0ac8bdf8d920cc2404c61708651d3e23782b3101232d460f8bdf0072163405c88130eb24424684874f01ba0ebc0968cfb256e01d401d929a8e9f307c2338d0083a305fc0d1833f068607440e7874f001e16e403482309807119c5f9480988de0acc4044bfd801a0aa25e3c4671949204e689817e90130cfc4098bc718322b3c1768808978f163401c833f159e2b74187831103761d6488480de9027204c60c84671991204e3dc880908ce204c1d78d86956f0c4c51b4813994a4adc69c4809982e1f5695b8c27075e31123dcc17f067e0d0c3b547418f1a204a237c2b318a611bc62c817f067e0d0c3a08c510ed70bb41328a788e9b0aa43b5874e8e834adc62f83af18ed11be1598c530e9a315c2378c690c2e2f1c3dc833f18ee0424607874118060cc23a0cbc718ee16143548bfd18f61d0431b446f978e1bdc19f86ef08de303c0208153018a0cc4075847908ee1b2a237cbc70f722adc4048bfd18f618443ea846e97fb0cfc5fe4c0382b20efc6384ab7978e0cfc8848ab718f62ff6601833102b22ff2601c6c917fb31c41df8c76956f0cfc3e987d5025a0cb2237c589067e18dc354833302b231c42378c768fab18442c48037178e05fc0d1825518ee31442de874108de31c43ea874f0b360ee41d78c5b18c6317c1e7807509920e7a3eac0b90e86036a3a0c03701721d0440447b98f7231a4227833f17fa31c40ac83310d9231ec2388c0f018a41723dcc45118d91d36629817f057e0d041a18abb14ee0a1448042b38faa35c455b8bc7251631a419f834106860acc90382b5016e0084607860d0ade08c46288c770b7a1ee40bf81a30e9a165c63a47b988b61ee421984bb075e435c62f4ab782fe0cfc1a08343254a0acc15a9269004215bc2b08231156e3024657910f1a1e0994601820d19ed300e1a18da4956f0cfc1a082b3056a) (ReplayFast.packedGroup 6 0x325c0da80b9006a06e43a8875922121cbc561861707261f920dacc85041231742c081f1034e114c66d84bf155a1abc0398ac30c2e06d40a98255012106d66548d1519f2090c0da87510fca16ec6964a8f95821bb437d862d0b9907466588c85152a2a4c0e88c5d190a2be464b857d190a18445478769100a4a3c64641d1952602e415e8c850b0200d410081b903a21d443ac8c970ed24424547861715861cbe3978c3a898332c42604af984124992557c5330a6a2be2229c5950b2e114c6464a8f857a0b1465d80b9054d1306642820b009e1d3a229c5970b2a114c5578c9688a7114c2ca85970aa214cc2988a8f15861abc30e84c1089a0e1c8674a8f870e114c5478a930aa22cbe05d914a88c3055428d44538b2a165c2278453192e30ec2288ac288a716542cb845308c211a45618d09189e12fa547c5950b2e323459b8ac308a2165c2ca8ac1165e0afc5478203191a15445adc039070e429259bcb2f057e2a3c25f85970b2a2b0464686770aa2155c3578c41192e113c01c8c14965f061c0bc80d302192be665d916518fd2b0e29985351916459468d4aaf8c5a16542cb86ed0df62aba560c5330a6a338c8b28c80955f1a0c9398c8c955b14cc29a8c26952b082c89a4a93821212fa548c03921492a3e2998535184929d60d2823704ca201a452c07304591fde2998535183d1abe23c8c408d57080460044bf897e31221cac2c505690e4e2988535072a0e4c57c46338b020804683451d8a6214d403a83a4897f336c5e285310a6a12fa15fc06d189201b429a82bf0a6212fe87283af185501b603682bf02aa1bd4376852f0a62146c28f847b0d9a095c04b42bf80da336c60086ed0df62f14603857b0a3a2f9c15f8c0d18a218cc3418bf70ce217e425f4633857e3034600851d17ce313c5f886ed0a661bec3418bf70ce212242298ba0857f316415f451d857e301c600851d18b2303228ec5350a6645945e687f70af6313c5f88c510d5e1aac402851d0c6619c45fb451d8a5e14c435486ad0a3a055c5f147f78b2e15ec227847b17ee3034610867118a21aac3f6880517811aae2cb81a30af61fda15fcc01030e1bb437d8bdd0d560b445e682bf0d0a08ac60647f78fca18342dd8bd319522faa357c45317ed0afe6278bf10a6614c423d907317b20afc5618ac108522afa25fc595189e2fc4299844f17ee308424485b1114a1fb484a87b3097e1f92355cbdd180e300437f86ed0df6081430185f9041246043428c0d0ce6287a306c1a50af64aba036ccdb18021bd43768181187e01b435486cb0da2163c8c08c7504a2443c0f8823324922f4c6038cf30b7a15ec2fc8bd90bb21fdc844820d17ba074c1048bcc83a7165c13282bf03a501b661f8cdb18021bfc37a818b0dda14bc0c0853100da18343558a75155a094c301827106121abc5ad858f19e64aac5478d99192a34346568cd904ca0bb454884e715252a3e0c086f50612062c37f8271151e33446828ca7191e17e4176826515292a3e0c586ff04e214bc29886b119062a3c64e4aad808a07245dd46ab98021bfc0c586ed0a5e14c45fd8c070d561ac46068be30b1e31d412892ab04e22f4c3018bcd151f09942fc8aad09ce2ac2306cc010dfe062c0c386ed0df62abc168860d17f6301c5ee8bcd0d561ac46068be318ea41cc1288bd904e22f4c30182bf04ca17e4547460d8df61bb4306868b165d183602281c90c1a2eea597c1870df62abc1688c010dfe1bd4376818104ae094c30183090d5e2d6c8398b2f19ea33646c58d0d195a0d141768677166d2cbe59786b119e2360c1a285f90cee2d8a597c1870df60b446708cb71906340c15f85f90cee2cba5ddc6af16b736b46ce86b11a212abe557820923012abe3578c0d1b5a36743588a751a211abe55786ab0d5e301c53a8d0c955f2fec6cc86ad1a0a29d612b860d82a60cd225ec2b7061501b661f8cdb18021bfc376860314ea12f40368d990bf22c8225ec6ff031614c45dd85f9180e094c1388aaf16b501b611985330a622ef42fc8c071a1e095c1298cbf1a1a32b46a584bd034a0d3c8788c4519b21834176857f00d92ef62978bbc94eb1bfc3768603008a300437d81c91af21a145df85f91b5a33d43398a7505262d9a5dfcbbf0a5e14c45dd8bbd89ca2ef25dfcd991b3a33c42fc8673177d35e6022820d038112f66a584bd1af130fe61f8c4919b62f14298853521ca0ecc6154da388ea30ea687c5330a6a165c2ca8d0e99b7336c37f86ed0c0614bc2988535073e0e7400d856721ee108437f86ed0c0614bc29a838d20ca0f0c6b14d758f3635c63ad8d478062160412290c899ef33dc3c94d218a5e14d42104d138b0206da627c477188130962cb8595189e459462e4c15870e45ba5e7c52f0a6a10722acc6c90c9d130629985350b2e165460a9165184912fe2ac8555179d05be26084bf02dd32362998535191a45946904d0f992a45946964c978a6614d464b91651a65311629985311889342629985350b2e165464791651a4933fe02385330a6a0e2c1b84cfb897a202267bc72d0b6133ce30f8cdf81860ae266dc3c30762352a66ac3871b05334e10690d088df16342374ccf8b1e331601f9086997f14c429a90e4997b453c33e4c019802351c1d78da2997308245ef4cb584ae3262658c05121ed326e2b7844c980314c429a8c9b21ca)) (q (ReplayFast.packedGroup 6 0x43be01a81b6a1a70fac84f413b89fe201c86f813aa19f0dcc055826c9a2b2bf448983fd163132ee68a8cb3996632ea865c293052a249a864c293052a24ba4f3c9f705b2279a769c20503f23b4a147c295051e233285fcc9f052642ee14a827d11e941d683a8faf0bf23eb2859c05703d93716082818c8473371411c50a98bae31027becf7d05260a5449150a580ea025266ccdd307623bfa642cd15102b336440a8c84a0ff3c141268dcca0c704a41854ce199c23bfc1d68f12a0af016c0f54edb9e1e08ec76d42399dbe08e46e94d8b814e362a6e2c24d0476371280ecf0504763b627e2c2f705713df649c82911681327e64f892d04f223f266cccd9102a234a7aecf7d1eb93ef681285f9204d2e065c08ec29efb17f42fd8ec09ebb3a942fc8ea29df71bac37c868a9da33c340fd8ed08ebf192c2c841d58ebe075262dcc5b11cd372677d85fb1b913bee78a85fd1e0934360cc8d0c9d7701c48694dfd883e372e0cf909e9b9317e478147a58f4a15026d6c2f9045d36a63c683489b4b0f0c6fa4d8b80e609b26bcc159090934f61ad848c9a5b06642588d0c9a2b28fc46d829d146d3446472829d1499343e8af90bf0f1d343638c91e90f1d34262f884209a0f19cc8284d0394ae33ee14e88ee99f3083487a4cf599ea0a2414388de99eb288c14e88d899e3056404b4ce98dd61be43414cbd997a15025efc1d917bd23c62e888f099c30ebc1df8efa94b31b34478ca59053a23c266cc291051a27da532c3fd14c9331e8a7854099772b9465bc2911225258657282910bae2582659c29319630a544824cad84563df264ec3af1bf9325e1e183af1b9532561e18dcc99270ec47014c8fa03a0ec47224c8d80e60252645c0c7056d2ade5218ab7146932261bf8dfa990f0f4486e4c8585262742641c05106e53206640824b0492374a640cdc9049a3bc263fc9fb064225a23a7c04503810aee2b0855d058a1d3c00e82ba98f304640684c6198c2092c11b8f7098c33f6c11d8f5c98af06ac85943e5a1de0f92628d25d235d31268999056988b15cc7de41d383f6074a5adc57f16b5209638388249883139c91d46d987f21b6261fc03519251ebe1fe87ae985748fc7e245cd89d217321f7c57f07dd1a3619f868c97b7165c5ed44ed8156418a263c0a523e5090608b84c683bf13b48c2406b848201aa07ec0fd03bd2f7e07a8bde981317946044a8b864e2a2a403c19323b51f8638f8816834b069440341a183421f823c7c7190f1d01b6069806c984f11e49334c258a6241fa610cf6f04ca3cf260ac32f066a0474185406b80d616f410a4beb89920e8a5f3c04517c7055c0754bd3817e03aa5e6c66b240920962568824979701cc0378270978b14fc90583cc97831c542e8912724212e6e0108015029e024a208c05906e110360bd817302b90fde20683f707f210445cd43f7881a24fc1fb895a881b103c20683f512812efe2ce8372977b01540c6440188021014201895a83bf077c1684bbb852a0a745244b8188d611c475d4b378b2e0752597d1f105711186253846095f3172403f850f074517a62f4857695871bcc84c4aaf80fa13441d14a9380e608ba506c6eb0de61b2a397c71b0d051abe29891f88c03139487e45f7821e05f48cb45cd8226156a2ddc193026d156e0c9813889830a4c14e88ea88c31c4491c43ef86fe45ea0c3c5310a6a336c0c38bf71b160ebc8728d3c830f0fbc0c384bf0d5e0afc66d857f036a0dfc2308bd917e22f2c62b8617017a122401c926a88c30fbc0c384bf0d5e06d41bf82bf0afe114c65f84c1034200e423087910f361e4c3d9875b0e5a04242ad85cd040633ac6728cb319ea16ec95045cd8d5e114c297853324a64554506867708f633ac6728cb319f633c22adc1f10371130662a8c6b18f231840d384890c2e02f422885bb0ab51186297853106ae113c230845108be35ba1f7c1b506b2061c25f86af0e5e41cc16283ef071a1bfc37684b78a5e14d4301842087df1bec376868b06fe0fbc6c58bcf0772355a1f7cbcf0dfe1bb429785330a6a180425b867717062e341f784891aa112de37f86ed0c0214cc6758cf519d212242fb8b80830f06d41bf872f15262abc57c8c7b098215fc01b83570f261cb43cb87cd01a61cbc0da84b7030e05e42e64aaf836a13041bf857f229602dc5578ac2952713042bf81b506fe2a4c8b68ccc952713040da837f0afe31ec5978d6c8b9b19bc2e6810c896f447425b8a92958702ec05c8cc695831e4484a83670016452a506c4530a5e14cc9298a0b9416129c5064aaf8a6614c4556c61d08992a4e1008c6a951f0824033400180020d5a397c72f190e0ebc64a455b8ab610c2397cc95197e0f0c5e645cd84160b1417444c1898211c42338d908983116c2278c3b08ce35b222ac3290d9d0e4e06180ea836b0e4c0da856719b62ab428e8d15075e34b21c9c5350a6645943fb838b19120ee464a41b58dda1bec6588c85036a2abc2608ac10726317457c85cd192d0e4e0da8aaf09822b041018581196200e40dc87530e5a0e4c55683c31a590e4e0da8aaf09822b0410185811962114c29785310a6a439468a83a71a2e108420e85f306f216ca0e8c03b00e6024a06dc0bb08aa036a0daccb1190a013c22986ff0316061c37d81a70542074416781ed03de07c41048c5d04e216046548d15151e) (ReplayFast.packedGroup 6 0x294261512fa25e23ca93dd281053a0a2453d512f92260a1c4824ab1882a372a4adc7e1066123ee47d8ab1053a4a1247dc8fb12b52ace559828516bd2ac65ae82851561417e93d905f16c60a1455a505fa0be44ba93dd27b12bd4a161448a9e91f723ec143892aa4f7417c4975003a04e0ebc8014f5b802e008c04946b18d620c8a622c6f9188a0b3c7ad9152a42f004494e51d39a520ae28cbc37f19212d863838b60a27b3e741bf8fb8a2171c0437f80c7232d317e37986eb0a2a317a80ec21f010136966d28fc08f4b01ec65b43898f4a0e227eac71306913ef66ff83b11fa13d6e01482b89eab16741bb4ed78ba23102688cd1109bd32c62e8913c95e72bcc6588cb69d5f187c15b4da996ae2b9269ec7110e262d72688c4dd087a148a681cfbd0bfa17ec8264cb78b8608c2658c0210571324e2ce836e988b03f46224c5b84ba0984192823094b306b40d4825c94a3294452c84a909462cea59ec4b1094e2cf25abc98106222b4a525c7010de61bfc3758a4a969717041d04a6f8c3e442a21fc2c1087e29bc2f3881494df10fc46c4a358e021bfc48fc07100de06323e3c05506e51eb650e84a5143110fe51a82c1087e0a4c65b443f858232c41608a35217e1be45ef8b63123e019449690bf0be22d2405185db1efa29bc1fc8a2316ad059e25487ad087e059c6d487c694df1be452789de94b32d0c2508b5294a32d6459e84af1695293e2ce8c82949744c40f74a35858228d42f39285052223ca51ac2c104f609e44824a2585720b4a47fc34f08f923a60be830a91cf239c47f82911545239e13d8279125d237612382451b7d215632590509017202c12582371eb5202e7aa823b1f291ebe11d8ed68e5706b40d581af242d178e0cf854f0bc617943954741944a2922160c2c114411ca60c8831f10161d0439446958a5a090434a87ae905b25cc1888a34903323a452b42cd835606bc166433986721a4c18c88190d691f9e29581df0d221ebe3e886e48bd317b42f442c18bce0b0451f47298e0e18c433d44c387f21eb2260cc931fa910e62288eae85830b04375819f213e17c42f38439083d10fe0778d3c8873019453742c18582130452942c194de269c21c8a6f0bd617bc2f882770df2340c525882d17be237416084a718b50b0632b83fb0e2a10fc14e819905b2239c8e987db101a0b04316867a887f0cec1fd87150a4e1bcc2ed88df149e065c05187af01de474c1c787db0fae1f0c3f387290916043c261842709be294221cc43f0bd617bc13b86f91a0620b425684391a2110fe38a8a6f0bd617bc2f882770bb61be46818a4b105a0fec5ef843913be444c46e8d1106b210fc30e865710aa0b640cc85f114960fec37986eb1a1a20941868a5890ab237c52881970146138c5e2482d905a0a7442988550aed05de0ec817694df179c642472b8df24922160c65901de1bcc37c87c30ee20b02262c72b1f71045e34a8117098929b65368a71094a29ba536c4b1095229b2768ce6103e63942518c3f901461eb2515ced1040228aa160c48b0582109c150862a945707cc7a344398872444a514ceb7078636ea513c6c90c9520b6416882b0aed25c60cf854e91c72a5c13d892284ef4a1c13b8279052232ec2f388f284ef32ec2f392870df2236413b8a2d24f623a40cf854f0bca157c2ae86eb1906277c47148e991de0a1451848e3833e152c5128a29211e141404b839d12e2238c47388e909520d6c1c88ff092e30a145138a2b12e212a41ad80891c1128a65128a2906a22392514c28506a228a2512ca25050a2382516ca2d11d53dde7bb901ca51712bc5a75287920a28dc65d827b250b179c53d523ba47609ec54f527b85ce300a511c4a90f59269e37586f924f509de65d85e7144607c44d38276a5070194908526b81620632511c537197617945119210a4d312c491f4a239976179c0328a22a4cf181403285e50a6e1072924c0f71906126a2adc55b0a75476e24d91db092908b603b822c9fef40941bf8ff690df090443784c69eef091c9244edb9eee3b6a930c0a50f5b03bc3d647498d22044c35a81378e9204da924cf71046a3c1291fc31d1a190bc634982f08f5b0d6c32c87ac9eef08d41238f76a47b19cc8125079a0f23c0c0f98f3ca0f308040fd8ecc847341e411c523b925648e613c88faa447143c8d24a2d94a60a1451642f38dae0bca908c41d0c094816842853e8e671ccc05a51f98042007405848d9934e288c13bc8d9051609dc47a48d991be09fc46c4a23934e22fc4608279118d269e4d3828d052e0a0451149a7934e0a4413d89bea3e704041694a6581de122a476ca6511d9156e86f855aa3d305c426d4dfd8dd637f23d6c7ad0799343e27f831f1a1d476e07d844a96533a441bf8eb4923f247c1488b28a3271c648c9878ea3a71c542a04a2fa17e33d451751af89620fd468651a385fa06328cbc0cb031941be61085fb1e9e09947bd4deda0de37dc1d78dec94ab04a4090844a88671fb48448432945f23b4517828514a9461608082d0a2df39042fe8e26a2db39041bf8e0e9497292c14e88e2a29f103c388914ea2d34a1c3aa514f832e12c42a09085a10a02d2219c59b086529160ac8a0c91bb291414e88dca26b406c1d88e409f8b032c7e2513383220c7c4055127a09a0f0c71b511da46a112a88dc11323a6483a878c0730121)))) (q (q (q (ReplayFast.packedGroup 6 0x2baa96cc87125ae219275ecebd075a3a7296bc6310ca14b5630592d10741188631286210e054b4e407822ea5a3029c13852cf814e08ba966c5e717964362965c15919d9186630d86190e054b262c7864ea58b197432d8576a587179c92d52c1821a4af616891510cca337a95dc2e51efd4ae632f8682a1f70da487d818307cd4ade173820ea56719845ef51fb883217948fd52af8d361a5c378872f0c8619048ed836b03894ab6321872e8f8b14d405787c4a54f0e641f45291871645ca946c63b0e5d499e32f849a98ef16243e9861118ed27de46089c911a60a144fb482390464ab288dd11b13f949661b78c93137f168438148c1937e0a7414388c0937f26fc14488c6a44f1c8c2a5522381ca03841a19163031a046c8ec4b81a4ba00ac8b1804f04e52cb65968471170146964fc88d5053a287a81fc5a913b93df60f981ff1e452eee0d58274955b1214556847e959f01541b844eb89d610a481f4a69806a06e406ad0ad01a9293630e844485270a4c526829d052229a2149c293124d29ce7be88e11776298251dc95f052229ca472cadd14760c3c567429392920a4c47250cb8b5219f2526ca4d21962d428c5ca5721922d8a8c2c4a111351cde0ca80b50e6e0d223e3c5690f8d446e50885a9141d021e0c78321010e446a88bc5c50739442e28b86d2a1ff1b9c3788682a0ff1bcc3738602a0af03d41694187830e3002822c19f1b271c8c84f40df8b1a116c05d927081b3037c00280d89a7b11c45734c878b06364a5adc58d16b52d863888b60971b1c3c69e4817833e205a5c1c69b24452dc633591849657169482b4a858b82321a3a6c329244d05be294816e834f069c3a649ff96e22a145c6849f1705278e4f18b2b05b60b7459247ad8f5a27fa595cb2b05ae2d0a1eac3d5177d386e86d83b91c35410e7d68f1f03ee3b8a80cd01907720f0c6f750199f5e0eec6fb4f8f8be20d347c78b4a9ff307e41028f46950b2dc42568a8496e32dd45bc84a716e13ed62e0839c9c370eec1d38e1a9f1f008c88c4ef786fa0e1c1c18ff89d573aa423384511d61167e027859e9a2305ec26d4b2da086116c7614b27964e0b5c16e8b2c940b07ec79049e393de281416c89e2935726bc4dc82d913552c9e5af82db164d2eb64fa89e505b228722d6c5af0b5a2eb2573c46f0b1a00e45734cc78b123c5a62fce7f08b239d2622c0bb08b6452a5adc5850afe3c522cfc59f03d52bce78283af1ded2a9e238845b1f692a3625484af11252a162518b7e93cf279c50f49ff940a280425389fe8f5b1eb425484b114292a0e541845108ca4112541d05108b240ea53fc1af221529de01b847121fd18a63148a7694fb41fc1238e27048a41fa53cc7010dfe28d691a844694471164755492588ca2d6a3d2c219023a0c94184477b84320c9c12d4137826e1ada315c0c50c551c4e403877b1305178e90e851e8987048c68842f795b20a1453e4167850a2d4a07ec3b11f4102960b3843f0df22a340cf80fd0f4a029207eca8d033e44bc2f28167087e1c0437f86f9014a0b8407a91bb01fa249401280b1031a0bf417b825e814b44bc54689710bc617942ed8651014a130c2ed82850e2502963288a8d225e067c37590d312e2178c2f285db12122404479890d120e02945114925855a296451a892522a5118638884a7198e1182528c17b030602048404a4b8b820f441ce4925837e09723d2c0f5124a1c0437f85c304621e9403b818c946b0ab452c82f515e606f41304a318a161b2a492ccb904b9153e0cb854e91eb18c425684f724051a5688b83c12031153e04484fd23150cf62e8925882cf10fc37f86f9225e17940b3808f011a066c19e82e101ea305c07e92910162158c9158c44867b059c21f912f067a095c47a8a4a867b44bc2f2816703362a342a785e30de6178421f90dd14f2317c04685db124a094c914833d0ca2130c482433d8ca2083434a928d067924960cd8a4b04b64a9c08e8cb691eb066c0468143254d059e0b380f5151a067c51a416782ce067c9338a8702ce067c5424167887e29fc546912f0c0a2a9c03880730bca25c42f183eb0de6176c184816711ea1944261cad9098612a456f48f5850a176c3288713950629f42548a3082cf1bac2ed92850e26205c0b3892311ea249448c892914a249820b3c651117a240c18881668e274a1448292810ca2059e389890712022424486865702cd2a369338a87150b499c4884a7f84ae2a345254a798a12469219eca7915d22b6c53d8acb15760cf45704a79850a29fc5428a7907223e3a34ac713066e245c480890912061a544874a8795c60a145434b618e262d82559cab312b90cf619e87070d2b195c2778694946b28d4553c0610125208e4118b51050a2a9a956d2ad124d3ec67d686711f6148f67d5923d20514ab64a4828711f12cd63488b34a54f179438086ff00ba04149354a8d8076042c08292a694f329e41898a8ca54f28d404952a58626240a933d267225d49ee1d79006a25f49ec8974a4b841e013c52552a18ffa1aca94ec40712594a4637c80fd237602c4885d10b00554a3e107805d03dd1fe63fc85d8997b1c4432a84a7197929de067844a8987130c55d4a3194fa29fc5418a3114ed4a36142928785b229da842d0850a754a16482865105b22402261ca7b15b22b6c2618adea503245c18f88bc8987) (ReplayFast.packedGroup 6 0xf0c1d783bf17e634e49838d7e81330f0c61a85bd0b0a05fc5f9800d0566010c664861101720ebc1df80991a7235a40d38739100a1f4c643812d1a02095c8c641a783461da43d987e5054e0aa4404926d0b36166417791ab0a8e46fa04cc0b90c22010c2de858502fe068c1dc83af077e354c69c8d7f00ea13241cf83cf1a3a166c3f281a70e720bb43e98d01025a095c04c4d418a6647d2692c48517d6120206ec55301b9341601e92f099ff101c76b4cd58d4a472c09491b08a9f10242a7433d8e120cf2668c55d0ad2193a663c0af0c42447262fc6610d152a9e5538c5e995332a472283b91c5132a61dd83c32069329e1dd83c3206131ce72086731c8903f61dd80fc98d30ee421c4c3b8b0a15fc2c4905497f715fc6634bbb88a211947194afb9f66116c73b48ed877243a23e0c1ad17751bd685a907c8d572f345958b708c1b0d0c39285e70e050b8e39082e30d151826520815a8bbf454c301451d8b2e16ca21cc81d07760edc71f43ab807a2f4c0a090b88303060475b845b20750606233843882f3177c930406d80da300430683eb0d5631cc37f818b0dda14bc29a86090bfa05e41048273217e23b447d417997f63664306806d0d5631cc873855f0a3a0eac6a0406d8c1a30042fe86ff0dda0fac30486ab18e601b437a817903022fec12982571a0a0c240af8da88c1b300466a8d5b18761aac63982bf006e3004229857f06ae1e443e081871b3a2bec6348d411952329c3068d988f8314c429a87c100d20e7c6a08c69875e366261dc6ab18e60afc2278cd108b630ec6ce47c18d5631cc15f80370f82068c0078cff0092349261dcc3b1add1aae2c6803917f631a4298853518021aac22981b70ea61cb466a85b30be634846c190e51a81360e1d38d5a97f7336c5fd4cd188ca360a634c2471b311f0605d80b90f812bee308860f0f83334463d8d6e8c8b02ec22e879c8247048c06841d583aa085231ecb2b015e016a2bec11f033a14240af45478fa21f0224ec6450c7a15da1edc3430bde1c0a0c4c3db031231a4872849c87b70f6c2af818918d2437424e43db87d62bec2a3857d1b26186c30e91db0a0a0f6a8edd0450c95364e1f58afb1b2615f22a3c71f0a8d364e0cf8d92a143141c8504d93a13e15246c986c30a0a191a869c03d01d52bee293852d03122bea24ec3b909392ed60939312976700ec97c4b898ade193a4a7c0790741134e08f819b02b90e0e84a836083130624374838309a631a498484c922250e0e1c184d3129e1414984494f83121c7c39190d289a74c044a783eb031243ec98843db89b605c42a443838a56149c586418998d20fac853838303124c245da83db0a4e13245c4836909a506269848bb507b606242be85290a4e0fac5d2847517120da45d94bb587b614ac2938bb48a8f141c2a3418987d6372c0c4472985b21ca2869c64b0af924d609491cb089224d20c4c52b0a4e06245dac3eb214e2ed25c5c52324a12b0e09489358d4a0c1a292c45b1aed0f6e1f58dca83130624294852707d60f6c2928b8706d20e32292c18926160f6e1ed817521a512761dd8c0483130f6c49a81890a4a0fac24e931707c1149649a83eb07b6062424e8b8889a72e2c49b449d8de2123c97f41898312060c29283eb0e0612741ee8c68893b127426983e0926b0f6c0c186f907be126a1edc57d158624d437c83db0c3a444a1edc6f9089e476c1ed8c68926b2b0c1f583e706d214a41f590a712692b0e1f58ac321320ee46c4845108be35dc2648d9695870fac5618c69262f13249844c69877231a2561c6f9171212641ed8ac2a1f71bac37490fa8c7318e45bd53158dd60f82989c123005515f62be83b91b412e2e2058b8a958705ec0c18ac309bd4bfe0be83dd09bd2ece97f8b869713125c24a81830df20f9a4a7cbb30a5214ac5c4894f080a2df2583cb0706912ece29585290e4a2ecc205894e971314ac294852d15622e524abc71f1b9524d64ab89351711255e202840312ad4c4639285292622100c49ac40b12694c462948b89080a255a985c5270a524bfa980c5290a4e2c4297fc40512a9472e09491ca976b25442058bb48c6b1624980457d877215f22abc5b10aae18d2976c043212515f61dd838525da15f422c92fd0f6a1f2c9858d888afb15f4634c3a71a9115f61db838f1aee15f46cb92ff099215bc89b8c47006e31a46c4530f8a5a14a4295852717620da45cc4ccb8c52332a986c72325714c2e338852b0a4e12e2984c3b70772365a634c52b0a4e11943388c6906ad4c1e0aa92fa98d331a4259530588e20362981c46508d6360289bc477226d061623b8184a60311641ab915d25f94bfe6cb8c051a924a546bb52fd8a5214ac307842ca5f700ec93c52f980ea00aa97bc07300550e0e1c183b91b114bd63e687a0a52f14b42959296a5e714a429580bb085d4bc6062802aa5df197c88952ed877236aa153c617054d4bae266844b088e198c4ef42298b1a08a2974c72322754b9e38a853ea5cb1ab42c185d8a5c743442ae91a8a32706648c94a8f807e013c54752e18c7619042f452dd86821984381481380fe204a02dc05b25b94b7e0cf8548854700541514017802e008c04a4e099c120dfc71b52dd8b4a0dca967c34f0876458a90ac2fb2429495e2f390a3259e09ba4c1d1f105691de608889830ef2495a96dcaf525ae)) (q (ReplayFast.packedGroup 6 0x1a0e9c34b00a206a401f802b016615fc001838b06f2074c79f90270b2e155c2cc85b50fda1fcc84890890f3215d45d9807320123dc453a82651fb6001c65a835708ca40d22ccc6770ce241d413e90348aaf02cc1c581d31e7e165c813834b00a206a401f802b0afe181400183790b661fcc3cc857500e6362c2ab8f710cee09947d7820d139115d62bf8e2700660ec41ab90090872113c228846520421ac481a45578166000c1c581d31e7e165c2bf83790b661fb4848834b00a206a401f802b0c0a2ecc0398d8b20123dc453a82651fb6272455a8cb5041a1a220e9c34b00a206a40e983bb1bbe2ecc1d38f3483a702cc2fe834b00a206a401f802b0716181400183bb03a62ecc0398d8b0bfa0e9c7b482650aad074e2bf83790b2e16cc3f987990fda422471c8e1b087201fc03c8de504da09944e48007041a0d5c6fb844f08a2074c7188d011bd115963bf86328aaf01944e4455583921a2214ac1ad00a20d2c01d92f6801309942de8b3700120852147c07f1c3509f6106926481670e2c65380b30b1a000c1c5837900a20d2c01d8295005606b413e803906ae1e6c3ad81b7046a091c7bd427d835a0a3c13785750aca3e3c13e428f889e15d42b281ad036209f42aa824707724094610846708ca2144751828f20651556227904d08a2117c820859920a50a5603a827d8f3a0ee41d3901a8167000c1c5827d0aaa0a54653807500e2155c059879da4f640c2059c60500ca30d405945579802340c3ce85fb1b3e155a3cecc010f390a56028834b052a06a43df479d9aba155e23390b91eb915561c58557071601441a581a9007e00ac03780791c350a56227838b0c0a01441a58f0d1b921554228846708ca3c247288f170c3a00f468281ad0aca215c147d2bf04b509f6028834b0f3a06a401f802b04fa0a3c8b18273213609b437585eb0b3a3d5410d8d71087d0a3e469800300ca230213ec38b11a60d2c02881a9007e00ac001827d051e0a54837806513850a5603f80731c350a3e8b1827304da086c160427d852a09f4119803f03520d2c14788f9041a458c1398efb087d329e6538dd11c81234e1a58051035200fc015838b0c0a000c4698065186a374665383b91c4930d60398d8b13920ee461048d38c0a40c403280b39e9e234c0598e4100e6362c61a8f7a8f3b0e2c2abcf0307723c522aacf1500a20d2c11d8c2b1dba00ec2aa40038716000c83c83b900d5155603981ad005501ae03581fb04023b52035cf1503e63d3a001c003071607c41bc90f521a208cc2bc858f00d608140fd85571e7e3d0478f8f390bf204243388e5d006e0d5c3c987950e5a1fec2d8855525ca3ca48b390cc8aaf01ac0fd820503e243442c7857900060de42fe83b91e4a3d4c7a481090ce2398c01b83570f2e1e4c3f5872d0aad01ae1c5806b1e9e0ee479e406b83e243442c7857921ea000c0d4838b06f201441a581f90f3a40c48198fad02123a8c01b83570f221e5c84887eb00d63f6464383af203e37446ad9007019e04bc5d98e2480d7459c1288e2500d63dba3cec1f90f3a0ee408490ca8f3b07c4868858f0abe15e400181a906f201441a583b91d82415401b83570f221ecc1dd83a7076e390480d905300ea2ecc5f583a3016e410425d879c800707c4868858f00063b9c7a88f4b040a119c79381091cc93b9e0fc81fb1dce04248e5400388ca3c840fc81fb000604248ed4f21a2b23d1c10281091e41476e23284711d69472e7618467209d110e1a5826f122a09b466486f91eaa110c8b151bfa37e0a0413f8926a37f2a6414b88f8a363148c28f918d899212028a4d2330a453e1e261851e9d973b2c10081f31e653b2e77e81fb1d9537468198ea31f0e18be2c4862e999315bc6644aa183f63742494c92b094e24a247ec283154223f288ec879053620ca550c28104fe24b247ec8fd052e2a82874cbcb01293f0e1dc8fba88870d2c1b580fb08853b9e7dc84651f85110e24c84430aed3b1e7be8ec703f63b9a7bec2011ef9432e7e081fb1e493bae77386711dd542fe1d383af204d40ee2f380a4918b231c16c88c49daf409428e8f3893cb27d416c89e49cef0984039825a9c67094c4524bfd85da2ff410b4a918b1a2a426cec20503fe3c326ccd21f021935be6b789d09b2701941c58d8313a136363918d878cbe1a2a6c1c6051ade2b926bfc2db157535c624e92b89adf0a6c4824d6981ea42ca6add14901b1354e1868243190134e616086029a3b19ac8f94d01899218a2664c21d105132962cb8bd48deb1bd48b24c6d88ea1ac261ac26513912fce0c6810b059d25de1d1880912ed133e2e284cf07452e261e7805a9013204c48a839e8fcb01e41e9839e8f73133c88b477f9ae21fd2358c61d0b33132422545478cc24aea177c6550952432a154c111063204e20e6c55f1711069e14e890a8133361c19f8341013236340d3927f1991069e04c8d8d034e329415481cd18da32d43dc8d00839b0aa404181a7194a16140d88039047a00340dd87570efe0734096815302aa34046bf82ed0d6107360d382a9010606c40068041013236341d783bf1a7235fc03a81cd25350ace2648c2685530f0c5f9406b84ca01aa0d3c33f0686069a153c2650429026604c84591ad211c461a80c508d635fc22783c324ee2fca04cc33f0686026465281a7a56a0ebc69c40998132) (ReplayFast.packedGroup 6 0xe2fd8023071618140288003000e2dc407d859913ee287c3bf911302ea1ba4086909f01c628ec4f38731143612b43fa4a3ba0ea4a1414e89d0943f0d2c0288227071618140018441000e00841bc8d05147627722fdc38b0c0a01442fd8f550be244ba507c60b04dd17ee507800700420054220820f0006008c113838b0c0a01441a58a1f06ee15742b490810b3227dc1398175021a038c32685fb13b9287e8fe89f6941f0e2c8b28a0f213a01945954a0f88820e2c3028065141e340c3fa8d9d13b9283e8b280651656245403f83dd141e287c1c5844114ea08047d683b91f8129d677483b91dc5287e011838b0c0a166416e8d82941f01442d290f7253e008c1138441071618141bc834b141e3724031802b07ca430c7ae4a0f943e285c6b484a70946286c507921f228528ee6e48d0307ca3d72011c0650045286639191a693933c1c22d8e4e87cb119c548418b9b9207fc83a40238d12062c0e581871df6445483e92dd0e462cac2d2822707161814028834b00c635a48b08c850bfa3144061810d02ea008a0c5c22707160d2c0038015004241140c5908103360384086418b804605d40c581831392001c0108441041e000c88a8689044e0e2c3028051069604344fb8d0523fa4bbc1bb855d0ad216841f283da9393060c0ba834b044e001c01080511b31089e0d58027000d008e34491151df6019401182270b4a2722113cefb00ca0e2c30282269393014487b8efb222a11041c58605165641f496e871b190a46cc4e4803b066209824e4c4410662024c130495f8d160f9638d864e844f000c13989f680470e2c028834b00260084011800703961694595907d030e209c628827104464b7403f807b044e475438d83e52392127437a89498c3a112a47cc63b0c8215da469c03911a523b658c84091225234e8dc835690a33c343398f109007341c82647f59f863eaa220c065088243442c78689071618142cc87f50bf7340c83a8677026a19d42fd90328feb244c6c986af852e27722ccc599234917f60cd9223021916662cc829b053224ba2ccc95f052e2d8a2bac1750219110e8c58a3b219233ea220c20d21ea1104129820d088617f448a86f50696014401f81a9021604141a185a521ee247c0159165087604241c585751a063d7435785988aeb0e2c30285750fe7360c3dfc29712251cc64a48731141d1ac68f1846708ca3a32357cd031eba0a6c14c8467124d166623386b11199110e220825300a200fc10685fd04fa06a4221826f0aba1662220c051007e0834082810b0bfa06a41c5834b0882086c01586af1c361e668fe860a8eff09cc84d86f922263d52357c3430b4a099c87b92350d5e1bd4401909c8e630a5c5a846b1853a27c2220c0510bfa245410690d10aba0ddc87b855f007e0414085827d03520e2c220826f0b331bac2cc4441922a0d2c37a8e1b0d6200ac22083a48d630d0c053807d031917f61068b2b00060e2c30289f68b6f12b424f8a188b33001c0138021002a0e2c302800300a20d2c4fb908104de245437c83770d06126417480cf1a3915d61068571871618144ee4565996a35e22abc251039110e636492c8876f094467c4295852a3adc2328ec4852b119c2389050851f38e42288e3083a72eec71584591c7502ce396851c800f155c1dc80b30aae17f414781d30afe000c1bc8051069610e476a85970b661fb43f990890f320eec6e982951dbe099400383a7076e0d5c77f8f1308a22ecc03a8f0b0ae22faa21cc0b30aae17f4147857f00060e2c1bc80390aca0eec1ab83a7076e113c228846708ca15d42cb86330fea1d6c0db87310486166446e8e03087200f45f14599852a3de493b8e6c8aeb3cd47a68f450d623d4a2b2c79b0f261d6c3968d470e6216cc2cb8ddf052a3c6a2abc28f03a602cc2bf800307160de42ab8f051e7e00e42cb85750b662f5483a85990f361d6c6a381b70aca45ba2ccc57f06ae119c0848ea48aeb0e2c78280390afe0de43f987f50f321d6c2ba81b70acb0a547bb45578afe000c1c583790bf2155c76685970b661fb4848908900123b6414a8c948aaf17e42bf8247007206dc1d783bf0eb21d4c3cc872d06ae16cc227845108ca165c79b8f411e621ac479d428f83a602cc2bf800307160de4681828f204e3c0476b824700721f52147c38b1a06074c059857f00060de41dc8f0f1e9200e42cb85b30aca1fd471c875b052a3b6c0db41d383a60ee4059838b0b320a3c79c86770ce23c7c13e8f40851f166405981d30bf20d2c02881a9007e00ac2bf838b00060de42cb85b30fda155c8489089001216dc33b867108ce0a3c7348f7318b23d5a147c38b052a0a3a2dbc38b0efd166605981d30bf215fc001838b06f216dc3f690912112166479c80090eff3dac14a88ec801308ec00445998166074c2fc80030afe0de42db8557089e1fb48449091069601440d4803f00560e2c228846708be16643bf8073196a31843df80091cd249dc7b647bf9cba49dc79d477f9c360f0c40e8c6d1c3d166605981d30bf2000c2bf83790b6e155c232845f08ce113c3f6908921220e2c8178f411d4e2f9c7ee824b00123dcc14a8ca88aaf1fcc3cc87ed2112074c1a58051035200fc01580b30afe000c1c5837907860d5c1d78557219a3844003807f04ca378a2abc34b00a206a401f802b176601cc7988f6504ca))) (q (q (ReplayFast.packedGroup 6 0x40f2346c6f10d9918f60cb920487c30d2c1a685e508320f82306c3af2009181e1a6834f178d156e044818f06960d341a784fd0a9e385c7168e0b0ab61c4438583910912114445d88b11152227432f922e8bef020c9024571811248121fac50905910e2632188fe866717c4199437786b6471425286d886670d2c1a680af07d10c061a7903708b2412a178c34b069e164a167c34f095612bc25088b525de227a164c11f23fd0a961a68694853f06641898c40845f02bc83041018c4a1112016c2e52321000e58d85fb258600b40018b1b053e0e242fd88d30602181c5f183430fee0144033803b007e04040ba810b033e066c851907d045e42f4381871d054a0b241998c8085930bd464042a5842226c44dc88bf135e26dc4b189bb0962103c18f87131dda0bd44d6429f8b4219ac641907d23f90406028800300ce004c1c48b1b0bf6234c180860706861fdc14f81010d1a4b4a080c8bf0fee234c0288067007a00ec5f189bb020247844db4101935e26e44d8830109624914152817d0c7a02bc4d9810105aa0ddc4d542a58fc61e343eb877501ee0d0c85187e920fa0a944d682c924560b3c4b182d522650a961898570853f000c3fb8b1b068617ec469860700a2019c01f803b005a0e245f1829f054a47f4057822f212e1fa438187050e3a0bc44f789f5118e27ec25892430fae1dd41fa89e91aa615c634985f687eb0d0c5f187e900a2019c01f80f711a60c043fb922b05f231fc77642f187120a4446142a58712000c3fb8b1b0bf6234c3038051053e0dcc02d856716a2495c04e868d23c20a9417882911196232446888d707ea49a2178c9ef13ea231c045914e854b01440018067007a2c6c5f181b181ee0b54086402d8712000c58d85fb11a6181c3fb8051005a47f45a88373013a05f40ba80670ace168401d803d24ae1a348f081b105aa0ddc4f189ab048a0a7c4f2914f118906c60d889af136226ec4dc89b3020226da0d8c243048a0a7c0d887f311a10a7e2b888d4836306c4148914f13dd06c646588c9235e231a080c4b1235e343c186815b12c500b600181010b1a06c401691728203181c1c48101135106e63eb877505e104060018b1b17c641f416a85fb11a60d0c3fb866b0c0e08bc381871d060249740808bbb00a20d2c1218245048e06e470185fd066506e616a90bd05ea380a0d8c5fb0006234c58d83430fee41f43358607045e1c0c38e860d17c618f408082bd17760e242f9826311c20424876829f048e09140d88d5311ba380c6f480b903721d443b482a505d60cba14fc9b1136e26bc4dd89b9036e12c43aa8d0f0ece258c14f840f1a5a237c5b148e18bf6000c5dd8605171237b21c4c003163617ec469860706861fdc1ac8c3520fa2eec335822f0e061834382872118c206c4100838891bf066c915438994a61814615844107d6238446f838911d5294e14682971492295c5298197166d08be83e866b11a60c042e3822e98c3000c2fd8c35177618145478b8917e7325c66c4bd591c20a5c524422f91a60c045f183430fee08ba180d0f30c7a09c2117c63d20fa04045ea822f05fe0c045f94bbb807645ca5b2c31f24e92d3e5a78297128d181e3038003163630d431e85fb11a62f548d9805b00a2019c547803b007a098434a8977079e134c58a8330871306641c44607963617ec0018c350c7a41f4335805b11a646cc5f1834300a2019c547803b04c22eec3039099162a1c9463087e909a22d92630c1010336178a5ddca8f00a2019c01d82610c7a2f8c83e81010cd6234c8d9805b06861fdc20c91750e3a2eec0a385e298b30c4c47a4c358bf6000c58d91fd184345d4392921097d712c42558b5296bf4a2c5af4be3981e47f460f4bd5802645ca5dfc69b255a112a5ddc10117e643ac24c4b65802a004c0a3812a96c7273c18989e096bb00fc8b94b51a3fa2efc1394b498626464a2f1c5e30a452cde207838896570e8c34a4b1b80062cac02880670efe00fc01d88ef91de01ae1e1806a938327bc14289c0938f271c4684ab58aba15a42ef4aa18e4a46224e3c9c7050a27d253ad097190528ee1929170943f0b44335c5a10cd64a4a50dd0b902b9283e092901c93cf40a42388ea0871312c42d78388937b1c8c34549938b42197c949492d9efa3b4c76348ef91de07cc55048ef9bba08046e148d38bca293a3f9c29113e91efe48f926a8eff2744461828513791c1e2c688d286ef47f45b88f5506ee09cc2d08b1a8d5f28dc46d8297135117ee2fd8ae50d5e244a37ac9d50536242a2fdcd6f05320a744614571851a0a444fc4441925e235414588ee85930b248d1436b8e361a2a113c40708160fc449f41e9a3fa2d2c507400380ca000a0c5c55f03d1000e0018109031611041c58379044e0dac248c29b053224121b5c441000604241c583790316089c30287f2844f18144ee8b5b1b92340c7ae846711a5062e032838b0c0a2052011c0cf2169000e0328002800f0ebc7d0400387161104003818b0bf60da400186f520fa42f4067849116564a7c2998023044e1814028834b21d6321410c877b04b609741928083007600ac48f819f0f7e16645a4892d01462d943838993031e0fcc281920516b9001e2fd836900061bd483e90bd019e4a7c1b58533044e11041c5837900a20d2c2b88dc91a06018c015882707ca3d7487581252171) (ReplayFast.packedGroup 6 0x29641604017835206b42b580168b771ebc77845b5835206b412d457388a23ecc2338e748ae31aec36b86b88ac717c45a5455b91aa233c25388d08a7b455450544eb981e135e3358f7e8917165c2c081f70b69120e01b917888fb00dc05d9178886b3aa475586d888530c6457443f5832606440c7892a87c3064c27e84090ae10cce47e89f680531bd439840258b120d5a00fc7210d05006601480250032007c1198095066506e618981b887931bcc36743898e1614f20b4c48b02d2456a1a7c69d064e45121a6ce1d191d0d2e349819918b10cce3ba8dce85e3179430142cf8e3e205a164c71d054b40ec301413b8a2e120a00fc029003d043e95087d880530bc4199810f00524ba44354029821e219c01484a310d60b3c4324029821e219c1648029003222d4167889b01d610a2087c867094e1944164884110ce127c08788ff10e204ec432410f90ce1294199834f021e0d34152847d08fe18b40698389110e043c199834f054a11f4316847f01a60e2427481130b761d143ec834d0592009400c834b079222e41c6883f07d6105c049855b11210f2687e883e871313a40c9870b0e910a96087834d0326219c252849f0a6e21f444182a519fe22621a6c13b10ce127c432413b86660e22087c13b1146043a09dc867093e0ccc1a7847d10c9043e433849f0666043c30386431129043e19985730ac60d3c327847f01a604ec08784ff10e104ee0c98867094a220445883c90276020c442410f81a618b41a6834f23fe135c087868f0b761d1c40f86b510e10f261f583e0859f0d3c199847d0ae6158c0cf92270fc21922164c2c910ce0ccc92583f5059d0a9638584e706660d2c1c6883707d6105c0cb8889014617dc15242c987ea0b241e44429936e0ccc2b98563069e128c75588b5227e191a164c3f5136e0ccc16485730ac60d3c3268865094622d4457913f11764b6427543f586660d3c43143c9914e0ccc2b98563069e26cc4498a8d113e21fc89f89711152191c44b4333879221ac178833310c10f861a5838c86670d2c1c683c9004a237400c809307c2145c42f83f509c2019404183eb106221340ca833324090fd638c870d116d0f8642f88cb10be0f241788867093e20ea1e4c43512e2237421a83e105e2219c01280190eca024c09683f5108e0f244d6842910f50f261788867094210d439283e111ba020c0128019012604b428983f5234e211c422883707d6217c1c880a306b6065439983c8886b009446e80190126212c21a82f110ce23742b98563069e05542898ad50c8e210c755887c9097212c21a82f110ce23742b98563004a00641a5834d069e024c09681550a262b543238eab113222742e888e1072226ac422484b886a0bc443388dd004a0064049851307ea22bc2518894908712a48c2443591ba009400c84350a26024a21ac8dd004a006404982f110ce212c46e812d02aa0fd44238435094210a44214435913210d441b484b85e2219c46e80250032024c0aa83f515aa286420a888f1132019442f82991095223e1a78181111e10a445885d1115910a61a6834f08520e442338e949377066c0ad89b982f60432430c861094a219a4dbc49f094e226a4d9c893095a229a4d7c38706fa3f2a46ec88511b923fe18f885e910b22141a5834f11c20ec471884891c1d223e44885d1111d22161e183af135d211644485131089210e4d6884310f62b541f08885110d211e423851311fd26be1a5834d069e38142448e12935b21f4289884293572ac420a931491471c6442f4897914617445414883916e127c44e42cf912e0b3c24f888310be20ee032883b109b0a5c4264897912e129443e885f1197019441b8297109522161a784a11196221247fc89509422202465c5d111962a0a470c34b069a0d3c80684891fe923761788866917f1a243284775803e08cc2b18019210d007e1a6801f01061fca06fc11d0605007e00f85630032037c8494755840a281206fc0df00ca218206fc01f041a0d2c704913d0eea037c180cfc906fe3f8a06fc01f0ac6443a00fc34f06021d5445f801f11ba07c4470837f11fe3ecc7728df10eca037a47fc1f106960d3c08488c72072037e06f8eb491c30d2c1a78ffb1de63e7408480df1d21007e180801f06fe0d341d89012803f22fc18083790ae600a400f801906960d3c7fd8ef31f3a019c08481f105c23a4415b8fff08b630fc7c1437b9fee0dec1c28ffe91bb0de400f801900cd231e779837f1e1922fe3ba88bf11fe231c3aa48bf8eaa009400c834d117e3f42463c025003222fe1a68d190fe510d614e885e867714ac294843485bf0cec19b82de8eab1d541a688bf077e405245fc3ad0eab0c041a58ffd06fe411a180c8bf11c223743aa830090d340441d7904890c7039c23f43018592020c4348831060213bc272887115aa21aa180c3330ae6158c42d8ae710d6113c1808ad50c9d1d5646e808311c213840aa88310666216c4358ad50a261d54432485b8812065c84243338146231c431833310b5258e7e888ff875e3f923aac5730ac6113c327875491d701942fd48e1804a006404988dd869a1fca46bcb6524f91fce3f99230919715cc2b18649249a193a463c0a1106122fe1a68ef9075e3c3a3b2c02500321d923f9c3af078638523bac34510bd0b8e33082e28ecf1cfc1ab4755869e3aa436cceb908b6)) (q (ReplayFast.packedGroup 6 0x1b48c3453580da4b72299c06d17a514c603690b88a5f01b48f8451b80da48aa25fc06d246912de036884c809b01b4026445380da42da1d4c06d101d0afe0369130842701b442241f780da210a05fc06d017d06d60368702831b01b40c641878b6e2842018c19b081a0432017c031005e3922036c06d07720eec60383a7197e352a036c18700da0de40da406d830e30042bf82131ada31141d4806d1872336c15f8bf718de05540fb4213830e0ea40368c4f18720ea40368da318f636443178ccc836b2f3c6ab41878dfe1bb425b83a900da061c62784bf180215fc0da837d11c1061e0c38213180215fc0da845309120df41d4806d18d600e40fb812d02aa12fc2338d5a83ef0ea4036852f0a62146c04b844f04662b9a0c3c1b508a612241d4806d030e12fc66d8c4f17e1061e0da837d08a6122410988af030e30041f787970fd614cc0fb8c7d0ce218420fbc1b51aea0fba0c3cc01075201b46d1818703ee31aa109cc01036a114c24483a900da0afc23383ef0f361e4c3a1872d0426368c0c3827d17b633aa109c2bf08ce00dc60086ed0df61a0c9398d7d18f6084c66e4533875201b45f88da318f630349518bd8836b30041c3857f036a14d468b853303ee317469082bf0be600dc1ab87930e5a2f6c45b8ce304fa34ca29acc01036a15fc1c387f7071623f40fb8c6711c20afa0fbc1f7152114ce1d4806d1196114447444538a6614d447c8c0108a612fc66d81091256251633b86509257339465f8bdc88a715fc229837d08ce2b041f7453386fa14cc37d8aed00ca24344eb829b161e007c60081fb030d14d6299853515ed23fe18f9192915f0ea403688cb08a2368c45748fd875201b446584511b46354247cc5330a620e4458548f5894a2e82308c61114ed23a66d18d1a91c30ea40368c451aa2368c63d8d670c5e330a46ec7530e5a3242468c4ad09462c32467cb03094e2c02465c3a900da119c2328c4d08a2313c6be48c184a6441a45dc5690c9922e622887068b6f16dc50e48b788a62ae21d2cc9b074922d601b8d5a916712247ac48b18962129c5c246118c1e18446358c7b18a922be66d8bf0915b12a45cf48ab894e2eba454c94509ee2562453c03b2562019a1dec01b00cd0ea64538c631a420ea21d9c01125610ea61d483bd076634da1d4cd4b0752358a453c5310a6a43941df83c1180d228e2f885350686331a450c84f10fd227e32c8a64913b01ec0858dc4913713ec8c947698c22160c35685bd0c6e2014848876917f902b605480ad10a5217627d84ef162120be00b882f050a217244cc19b2336039c4dc48978a1a0e8a44ac437092d224e1be8e0c912301645de408789e6021a28ac84d02b9131e439815c848327cc1208a17053a233a120c8cf13e6090414889b4848313844f98515142a1c640cc84090a7e1f5c3e787a90a1e284c4488a090482131c4f68a8b138922464f98891082e2c54449489193e62244449c285138922462f291fd122a02bc6078af907d1223e056802a911b065c47a488b85b23f52444c30b031a099c8bf416f8a1a05ba0bcca7b15b22b6c55d817915bd221e38485d1241d1a1637c86eb0d090aee10382bb21252216282854b02e648722fec32b02c516762ce89be803300642fe4883803223e2440c019156921fe00c920090fb0064664487b8032341224ec019093921e600c8bb28bbf00642ef487780322ed2304c0190c1121d600c8b8090e70064520487180324aba435c0192589219e00c922290cb00648e6486380324b82430c01914fd217e00c8a508bd300642f448598032314242bc01923b1214e00c921e909f006488c484d8032479a425c0192201209e00c8826908f00648a94829803220a2422c01918ad210e00c90f8908300648704165803205920e2c019038920fe00c9082907b006484040ff803203fa015c019005515de00c85769077105487d8ab09073182c4048fb525a120de19391dc906b0fac63442ef8e1e0bba419c69b146108a601c822885070a0c46048318b1a2fea415c20925c5207e32d928c902f062461747c18312357a3d8c1891ab11ebe0c48cc08eeb06246734765831232823a4c18918c91cce0c48bec8e6306246b0472b831234d237ac1891a9d1b660c48d648daf06246aa46cf8032098c00b91628b6b13ec5e043fb802e16d41fd46bb8a0e44ea2dac27904f620ca1fdc5b507f6005c142882a8d1f1c946e546078e4a423a1fdc5b510a50f360c48cfc835b047c286919a82df047c0cd921281df03dc933401790b2005c07783fb0c0e0ff4367883c81df20bc42e80170d76216436b829d05d606a40d686070d9e213c077830d04b61a3a077c0a3032e06ac0d6925d04da1be42ed86f302fa060c395887301de0b5460b40ef8e320cdc3c791930f1613843d883cd07960d641c7849b09ba2284455865901de05ba36bc859053a06bc0d581ad24ba43cc13686f311d221d2303c607035606b4879888c802f005c42c86cf116620e414e88768d9f06ac0d690f28d7721640d581ad21e61aec41e829710f11aee14c911c8d7304442a743fb802e216430386b907f620e235cc01710b2181c20983ff11150fee1fd88348d1f215c43c830f10e9192634984ef072246aa303c0af0be21f022fbc38b0935005e42c81ad24ba005c7ad81a90bed005e3759189035206b400b85f78472) (ReplayFast.packedGroup 6 0x299e18f897294b71bcc3684a599fae0df47e349f393563f148a842bf82fe0afa4d6ca5b14d612c453348158b3a20524d3c17b010220fa4c2c97b063a261218ac31512f525e6224843492df0c3c18d89788a5f0c24090852f060925a615b8c1486f73bdc1bd4967806e36ba2cfc5e70b3d239e19f818c901f0fec44186cc8d4725bc4b382d912d11a7e05f84bf090119a62ae85690c8d15d641e802b017e04322b2c3c31939070e0e181c10abe004c1d04555901e194416e8d7e89c7220c67444dd830615d221fc03b00cd09ee03d8dac849b123c0da424786161a7c351423988ce3afa11ac07507d107261d690148047008c85e4135826a08e411988d8826b08e41198cb3026a00ec0e48c8d1db6091c12641c9847232cc1198235026a297401d81c9041a27d421f86030e4a26b410486e91efe1b9c473824d105e27cc302805d07d63aec04b8cf10546025448f814d0aca21e403787e909ba1bfc13d84e285c721ac3414135996604d41268279934e496a126ccb30cd208e4119843f0c061c9413c88e7096226b2123c2e7041e013c1714135847208cc6e7820d007e07241268247026a239a171c20f18061bf4171424d841a155209ac135049a19ca352c6a520c5200e2c786888cd308e411988e2852319740f7427b846a0c34148827b032e2a948548a9c89c7200c2718668935b48ec14892388ce738dc3398e3a902b1fdc1ba453d8c2219342ae866c830f14f40c34729a58e0ada32bc6570e51092636089ac848f37c41268fba8473091c40a9183014e092411990d921ea08e252bc05303d90a3600d828c916f423c2104247902a22dc8ba87250e421ba4124823321ea000c4ef82471b9d29064f78d0d140120561248814946b028c1f0494d80060e32493c2bf03d922262368888923b2224238914c849332cc8ef8cb3049243cc0ec81dd2306014c0c18263002e08d41198a9500320cd2124ccb323be0922146c011051922a66a086670aed05ae0b583e0900725344938947100648fa124c233046a0cbc19a8061049247f40328c211965224e1c38892911b0e1c1be8ef4904b11c471d46dd832e223436e88249007249c4a582d91239138e45484e309ce2532351c6a30aed04d609a88029447010c64649ad8d8e06d2494cdf10ce237d2457c3b11d3922966df83af1b6d202e2ce83728cd32a9c59686732299199633486650aed110613180170686088c17c84408e871c6c13180170cfe0f6c44145bb8b8a06d22adc67f0d0206d213bd08b0b25092e0cd87428493098c00b82670446288a11dc407122108de719855f21cd08d611b8235046643d211bc233047608dc11a803f041a421c2ad858f04ee22bc1a285bb24b642ec64f423b846a295c11d860522ea1c9410491fd083908ee11d8237046608d452b803f0412421c8fe855d190626b4539837f14b209347f5423b846e08cc11a8a410ab608ec8ba8721199e16ea11dc249049608dc119823514ae24a48fe803f210e1574641916d14e508de11a8233220a32642af827714da2294520880b14ee08dc51a88e70ce63fbc11d8f62846f08dc1258cad1ef529de92d8a2e94db08cc11a910504ee010c87449ad9f9a09346fd405980b226b2457ca57115e09e2532c077016122be532824d115e3faa532ce01070e37fa528ca5114ca3fb433a8fe294cb19cc33b8fe694bb1bbc380860294b332247004a57846a08cc03290f494a73bec92d4a519f2e3e4c3388f909483083411a4a359ebe08ec7f54a1b8c16386a4fac68524b527ce38e860304ee10fc423863b0d0916ee2dd86509253082411a45bb84960924639455b8ab6092c1248df68ab737ac1268f94888320f40c6424383da21cc41f818c846b090c45b8234851b007443a428b82fa05d40af4247848e0a4414689f513f2129c4f94247846611042ad828b125109160a78145031908d611a8a1b0b75090e64082358486091c11a8f61048a22dc7014a3383361fa2518c2b10aed288e41e8702943b18442bb4a1b846e092c76f4a17841646a250ac10b020a188247bc10b020a0632471c06511b11fae03b87ea84f3238c148827911ed0b8e390911505c60afc0f74a138c420252508c8730319075e41e81d69237246c49d82d91245282e5198a3714130b643284a0581e203424fdc281052e29ea4fbc25d05f209824f6d2f5096527a63e684b293cb01f403c8530938b23dc491827f119114be29782b6937f29b45318a5d094e297a4dbc125024200aa4dac6870cb60ada4d9c4a515bd26b624991d6923f010408181070c42247c049813d009903e607c80d093570d0407a818c930702a421149598e46317a495c223024a4234138491f905e18840208857012523f6282921d0dd2152a47cc71f239d23a60da87f707a923860cf88df81ee0432465c05700a6063245bc03b04663232457c3871fc922762c4917a8fa711c43e991030049224623d92769113222422b846b1d6122265118ebe90cf02bc604484d80f60632422c3a1073e171426d484384d232da407c9cd0ca20b644e8406d80da22223fbc06d11211676036859c8fd701b444e451580da14523dfc06d13051e4e03687be8e8701b450d470380da237a00cc06d00310f6e03683da875701b41d546ff80da28d237dc06d165d1bb603688668c4301b448f461980da1882308c06d0c3117ce03692588b6f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd684c83e30bda0dd21d1c02101a210f41d14bd9a05e19c481549c3917a13f448844018802270a5e9c1db10b126be331911283df21640f746658cca0ba2180c9af0601250621a882287db100c1f6840512812f3e44783e696ef09bc1994a4f84362eea1eac05107160f522d5cb770b562de2414c003149e47f4052405b922a016a3e3c829236a2eea02dc7c700b615748674bc782ea152a5dcc4f117712f0603b805501612efe2538b0e8f331e6495a4bbd91f6417c256882297771b3c13649c3a0d2102c20389368d3f1a7c4e14a038026424a49cc7110cf5074e0e98fbc8537280c14d89390532248a5dbc915102608ba5dacae3053a2c620d3cb05034e2b725d9c08d175f023c0154a03919227bc14e8a028ccb19945994b4195ba3434581429b85360a5c5a047c7922a016c41487c704d92d360be817502b518ae137882904da1be437986cf018618aa5a3c6cf04e122a688986fd1151235e4838ad9053a2bc2214c8d7085249d2447c0a9111d0f2637583c893e327c48754b33a0ae0ba254cc4af09422eda1c4caaf0711074e0e9845108ca0ec4807414b829605040c6486f969a2a64599886f168d2b46903907b0c4e48a252ac83f05a5040634d8100939f066c4e748a981ee126437488a88c4b2b445714305983618a418283030c4a29525d1ce3d0762405a500c85d163922a637886f91151273e0b1912319bd12f625e89fe91db00cc6e644bd91ea12f2455cba311562eaa11dc23b11d9266e1d883c32035262e0a781450f25261e4e7896506222742178c2f10c091c4e50089eb140e1c4c4b546a3930e1a8a178c2f10839261e4c382dd05ae262a4c4c98905b2266a5d4c3af1c312e8633a86771c852e2620b90a6958b194457182d915892afe3288add05b22afa31bc5d70c6d07160e286cc8e8304d43a04b858cca3dfa55ed2db1951213603b884c8df7194455e82d915b1144606186fa86df0dbc1b885670a210e261e9818c821f1c2c087838887e70fcc86b423580de08d2412c8251b752e069408904934f060c4d34b678d9e06325b2cb6507820f0c7df4b659bee0efc6f94aa3882e182a4e0d2291836445a4cbc9c1077e265a4e2c6f10b4d27067df83ad1f5125763108092928727144e044458c321112468c94311a22544251895c93f3179c55149c1938223224e5c9f9050a272a5b1c5e710fd2346256849f12a5104632888d108212d868b481b685a3016c168405980b20fa2462c8c511a9233e4eb8651094e276a208c8cf0ca10b465b8836f082216841684af58be202bc13a49e98afe16147e045d38f2e19c44f440878ba61c240434929925237e22d1cc0f092b42d483e8495092e168c859423b881608ea568cad106262c72566cf8b20a21f4c75b46a78d4e0dd241acacd15e9207641a881c969721dc52f46a78d4e1672512c17b144905460a881470319200e242880309012cde43b84de923b05340a1818c918f15748bb488991122472446c88d118d2cbe391871f0c9522be4e88d0d13b507ce0f98f2e914b22941e188ae8643097419082608e0f04d4100870685fb0fcc1ce42b99f8a0ae417e825e91cf12042428d250992326a063ceaf0c3e032c06388e705692cb63288b2d13a616ac5784b2d8b5e40fa401c4cd08991f560f48a808b83200c86845bba31a12121f9c5c10b750fc61f9840b07e224221f9c91307e62bf2113c2271a29122e24585810fa9249e29a892686430864198431b86420c6c57445c78b8e170c2ad4b1ba27a0e1c1be8f9e96230f3c9548c828d071c8c34146a196960e841cf86a10ab504be71a812f1d652c368948434961701fc12f4b079d6a11c482749678066259a262cd9d09892bde82781fb1e952bb62f483e69583213c1394abb8de21bcc2d34aa383c62162166c665059925e6227897894eb15fc67b8356944b05cc0ad496f81ea289223ec45b08f923c64b88a748d2f1a5c551460987f61822376c19b0dd917562ea88f0905b25bc41647d3806e1f4a443c4ef110d21fe92e887e957304d469c487d8abe21f21d3c503074d2ad62388c76905320bc4144a9d808a2a72511c253144508de12982369257029c4954aad80724902553c3ff231d08a609a8228857f072c15f4aa38de22efa3bcc0cd25d50e9e18c8778858304d41604007874e0ee400343a79f520e9c7d748ad824222b211cc45f04712a5e0cd914703ad27c660d8c2c8473119411c48cda37e23324e1c481090a143422648cd93e2233414289c2938b27141408297152d0ef600983bc94e3187c5384a9b953632f45514aa596c21c2c5b34a9d99be15848494a9184ba0bd41304a8d8a46147c266848090cb1c445b342cd859a2192541c4c9185929fe1288cae932f0ebc7d248ad87f6265c18441238992048a25ec8ad1751049601081250979261e4ca82db130d25d63868b0692db25d413f896c94632fac5a184ad1675265e1108a31060d10a62148aca9103265c253899a8bc303fc24c44e38e3a220430185e109c5298e03d8230949311fc25f8aac91eb12ac25888f492fb25f456c831f15e9291e5318a4905b2291a53bc65f06d50ea660b871d14ba483444089f50752220a454c8a9036929ce390888094cf290c5338a368da31c743684a718c3a0342536cbcd05d1297e03e839e935b26b45368a5f095e29c2536c4ab095a298a535c2dd0ca1) (ReplayFast.packedGroup 6 0x1854186920313c1003e076816d017604b422780d90e7210140cb853b0fba1cd41aa800f010a02d204fc8c3080a181c0cb84e50a761f6c3e18655091a1c440968bd9089e19ec06c87390f66203404f90b106fe19e204fc8c3080a181c0cb84e50a761f6c3e18655091a0d7c3888bd90cf602ec096844f01b242ac3cb873b0ee61ce440687e30a4e21241aa83ef001e19f404f811505be1d2a33dc8fd01ce181c1bc80990336276c2728eb31452051454d46138c2610ac33d81b113ad139627d84e509ea27844ec89d502de0cac4d448fda11e1c942fd460786f22efc32884af095212c44ea89d713b6066c30380f7059e48b42898b2d11fa278452f925522e627641e7803b09de2e8a5dfcbbf17b30d444ea4bbfa49a276c2528a2d93ae000c0774607895e12c44ea860713b5249e88a8efb124d24ce0c1803b14252276641837a894f24ec49984a7126d206609a8741103212c4516463388e222721c2c3850c652eb6027843e91bb160446e90ee973b132440949d188ce11bc85680d892cb259418f89d093931c746424165a32a19340b2861d0bc11a665658b9d15c1172e34c85ca934b26944e442818da6052c836828097531bcc36a4b6781c231e25b0c83d04891a36374868c95f73b841d78ee8953f02340eb4a938c76177a2c3c58716c1287645d858f143909ee549827a9443288475e4a9b807616da13dc27b02b908b690a822d036901660c18058953300f40864a8d800608ba33aceeb0cee19d478b4a7f8df219ac1f44a6d82061bb2533c163025e25ca4d2c467134915262a4854b0e4a107a52fc41d0c0e107a52ec62d0d11296e3928ab894130b9c1d449ff87222a9a4f5c2c124b5085e2de821692cf00e44b341d58b36075235bc70d0d6d18361df860c91eb1bac52d4885897e31b23dfc505086e22142a586f123d10b1e0da82c70f7d0326894912d0192043225ec4bd13fe23d454c496b802a007403348c9809602c21a3c9eb12d623241d38a0682670d1c82641318f6610ba097c131026604ba098ce871bfe04c47f0469f97b2408a07fc485048a03fc34f41d584ca01240ea49fb94fe0cd20e2c6f3038926ce42b810c8de71bac37986cc8ae715cc57d495f895e195a421c95f0d111de692a87790b2519964218664931f293406847e7840e094c1364717866e1c5c3f345ad9cc2116c7a145aba23616b42d5496d80fa0e8245dc55d1175238e5f18bb690572efc328477f94122b1a0e4c3bf03910c6e18d8a668e6f1fcc6f6926f06991bde2688a5e8acb44d44cd8ba884eb303c13a8af5192513062b284c088770e9472083bf1c790e961e183c120a50336066807d09aa0e921a7c9b315b10d1e7ba904f0ed23e22140c6f70d9909fe0c180d1111d0036084800c83cb1dfc13f400d8c0a0a04006806d8e3a2ae2006c481050227141a3806d054610ec2268561220a0032036c48508360d1c28f89c509020a04417843b185a0d3c0cd89c520fe48340328b3300be018c08282e903ca2a6c439806d065d10ee032838b14d90d3e14088e2868f1214240828108361434471834316cd0a0614089c509020d3c875871d241a180c81d859f16650a064e2848509c2120420b841b07d6113c16a837920fe29741408083068e04b4286808d011e05140a790e51056179c8ba87a509da216438290eb016e10ec25f809d153e27ec31e86250e6e2b8a415c485105e20f402f898a868f0a0424283470bce0fd65e58cec868f106c5468065242e29744e2841705d203d40858792850348344e284850902105c2278379105e0a04096850d033628ec875806500be018c1748b3310e626ac3f28b1104ba334c41589f9016e15e424188a485032714240848509c2106c1f582d50a3e46c48a484370fe601941748bad069a0a041fa898f068e464c4b642818ca209fc467867105012eb603189f88a831c2c2a04b67821604140318a8d22922d9a4e2d20d003d071636689c503892e5e0858105163b00ec4ae4acd80c600aa54fcacd075e16142418e969537066c5fb4a579d820f0c6de428185020a5c54d8a9e94430efc1d78e989403008421d85e084ef2f3413b4819826a20624cac097029e284a4c2c1d923f90c6e18d8984908b04d451044d9908a13624c8d18314ae09ba4c7c9951322129c4c7400d8216020c0068c00935304d44d449fb93f6194242ec85d1401153e293852b0a5a2e5a0b5c16b0a9d2c5e0c18018934b1144726485d90ba139458b49a397ba2b8a2f6c5ed1346269427789a093f72444253890c8eff27ec3bf427f9186241413f88f29613028442d4b0381c2084a280cb091606140458e4b0989ea13ec5844b1184ce29920fec1fd1e0500260fd80088bdb13f42f649c18c162702560c38b162129ce4178ac08ed308fc3b448f1833e23c243ec47b144d15b62b68a728b8720bc43e422d8b8608b2121c1ab048514f6374853c80db0cfc036480f8e36203a593cb27175905864398160905b057c08c811f08991026204929c856b0adc15a80cb22490c564168acb062a28da116c26b04593006082806314252ff666f907b01ea1c0a5b8c1d916e12fee427827097ef017c3044213839605fc1094bf1a46e2fb60318beb80be00aa5eec19712092f6e32889a7a47a3ec433a8677206524664d382ca85bb0b7416d89189773011429945ed8a062ee21f1c11b0101)) (q (ReplayFast.packedGroup 6 0x3ccc06c873921220a9a06dcfa71ece095c7e9834503562a3c799826d01b506ae7d38f6700ca0e2c0d58ff31e6607e40ea41739f4e0adc5118f67047e16f40218e9b2026119c01b85851a8605cc2a2819b132a024c12b80691fa60d14175837900ca22d41ab87910f2a42443fd8217042a0c6413182830bb10bae7b38a8f083a3ccc57a80db84ca29ea05cc2b71d36404c23380370b0a3bf422080970466112c1bc837d1fe600ec67681d122e601a47b381f1036e1d443ac90912212085c17580db24e202e4805444b84662b9c77e424d889634a44a487a309960d4c0ba8545084a10742f2824d07d1112e2a186c30a45110609681591fa6093c4e840b9817243ac7c244318b06183c22e86450f761ecc3ad88050c6e068211fc233047e33c47e943df8df20f7a215c57f232d0cfe1dc860c802b0054500430f87160c3a0f6c0f116cd016637c805883cf02a4953405380a62c420d5c1ed0ad206ac2ae8bfb03cd0ae619f852e8197032c15c43df8dfa14f21b9c505244d0a46391868b12b20a421afc0830c790bde17b890686bb1c7417843558bca10720b0c3fb033605821a9c0f716390d0e4b289e08683126424b85a106e50c8e0cd84c6862f113c58642a58c0a427489741239d8a0a9476183171d723b1462581231ca61c1c1dc82391d4e0ebc74f844f086a0c7694a84c90ade1f942258b9b097d0c5e75c83871d850c3e1e78c82857700e42c081350402344c8f6919683d301d4417803b16c24bea091cec302460e1c75c4123824643d40328123041a39fc160813503d2298434486030e822c7c52341e99d8617e47624123824607c41048e651d8a3b0c2cb857b0bf216cc3f690912112002473782530549048e762812304ae0a92091cec50352312c17f805f02460ccc302841707860ebc1df8dc11d3e3afc97d898b01e221e2091c05f007e06a41e183af077e370474f8ebf04a64bec03a8879122a27040eb883d03d2202415d812285ff250c01f8a8f12d60bfa181c94305ff2d8c14d42a5878637020bfc7250549015e0e5817f242e014c02b824485eb083c15f928e85c705f40ba815c84eb303c57a8acf04e90b7e2f585ca856f247c158c7010dde180c1a1912e854701d4560427f8ca22b2416c8ae884970cfc0b8817d023a2ee20f0c57703c22e12116c2e70d1105b60cd924682d3066c417806300be04140a884c6824b20bc0c180ab014e2d9c56640b5833620bc5f8407f80fe02d208ac19b105e057c0b18071023200ec5f540b595d2290c1878ad680ff1aa455b8317063a2b2a016c19b00fe02d4086808513d600b2087c1f5040616b2042c19b105e0c9451d9147011e20f2016c02d00c23212016c07f033602d4086802d0d1244540c1808522d626ec2208a2e810b047404240b585ce02d408789c51909043e05a810f00fe0414381811d067e19fc3408115164605a4185907f024905a603b822c824b02d408bc2e71909045605a819b020a1c0c19f8932816b043c0cd807f005a041438180b505ce047419f882f064a28ec8a3881b011e057c1839067158623242db90ff1562146423a827e821f066c03f811d067e0134173882f021e15bc2b082b10c3e0b8c3908c85064a28ec8a38bae821f0b9c0cd807f005a043c19282f505822364642856d1321043e0cd807f005a0adc173811d02b6043c87f8ce905461e9492d8332821f066c03f811d02b600b415b82a3033601fc13e82e7005a0adc4b58021020a1c0c12d833f05fe08642ad88c907be0f641c640b5823a0cfc417871b06521d3434e886d103e056c03b82b705461b34545855b10c62322007c00f13a501fe08480e1023a0cfc0cd882f00fe026400d853114da01bc8358325016a19846018a2e816b0cfc08e819b01c2026405a8689222a444409240b583360cfc08e80e1013201fc03980770495026641784b680ff055c04c807e813f0474568830281330394070811d067e066c41785471356232c367888f14ca4454914407f82ae039c07280e1023a066c41780b5111e146c41e809f02ae0cfc83982b715a21a142b485610c4601fc04c40b5905e055c19f89c1016a41cc15b8ad10d0a15a42b08623013307dc04c40eda0e626d205ac11d013f44541834099a11641cc15b82ff0c46493c3b54085818e0c2a007c00f13b623f45ec400f918610140cd8607025a0de429b819709ca2f6429d844f01ce19ec3ed87d701b21f0c3e7873d0efa003c04289e10a2e40dc8118a5f084a179438e8099086e237c4ec82d5022e22bc09a83228133145c07385370336275c44f89cd068203d408682d5115e1864186882c810b0de4303819b118610145ec80e7032e139429d87db0f86003c04286510fae1f3c04c809f13ae19540b489d9023e143454d84d2813f181c0cd88c3080a2f64073819709ca14ec3ed87c3001e021446f82e900062f32042c02d139a227c516400f825a2f64227867b01b21ce446184050c0e065c272853b0fb61f0c073819b084e0214007865125de00b44eb89cd085647041ae80b513c2027c3168480816b190c09d409f90921a4408783530b9d003e30388c3080a13945ec867b010a02ec096844f01b21ce43d981970a761f6c40680e703361c4400784310c1e184a007c607118613945ec867b1092003c04f4085884e04b422780d90e721ecc461819713b242c4857816f184a) (ReplayFast.packedGroup 6 0x54615881508b630ac42e345ad8562247217ec2b105f9169615886a08b3b0ac4524459b856220522bac2b10ae9092615882488b2f0ac4405455b8562156a2c1c2b11465160615888e884870ac4121457b85621fda2bcc2b10b3915b615887ea8a2b0ac428a455985621e4a1d5c2b10755151e15886fe8a7b0ac4310453b85621862299c2b10c2114c615885f28a3b0ac42db44bf856214ca25bc2b10fd11246158853089130ac425f4481856212da026c2b1009907de15881f688d70ac442041b5856206d20c6c2b10319112e90e84371a210aa627f8193100e437c154443388da11aa215c2b1109a08c215ac2b522ad0eee08b836a875b0e1c1f243a58562066c310833e85cb0b944ac436f950e24421b3c2b1172d0d96009802104c90a6e009829a8613019420f41218d3a24ac0908093037a1dea181c2b10336284214dc021149d09de15880610ae909965e9887e84a703d400c423f89fe23fa0fdc3cf06dd07e6669856121ea09f401f896b02e62eec37c8ce9043225bc17441f3856200fc417819b019a0adc0818857109a097a0d5c42515d903364178a9680d70ac45094047835601ac0848047019a068e583813388ca119c09140cd80d60424023813314ae0ac402381f100d604240998ed11d6a000c749837d1d8200fc730859b034606ac09181f9105e28548b388c1019a3a24735805f0b7a1da40158e71019e3ab430785bf116504ce15881ab03e201ac0848047000607ec50a81f314563d1c8269167118204cc7ba844b04ca12043ea806883e707ec01d81f1008e000c11f837906fa019c0f9804b118209b40f2423f856207ec0358a15007606ac0fc882f075a033601d81f1019907ee4778047224e0ac40f88003008e01ac08581ab19a607ec2af8105194e159411f8309074908fe2b281f9006e0d5c3c890951bba390c7068e41047e22cc1df82771c5e2a0c71e423f8c5e3e341e18de683f707ec893837d078640020fdc8931c6d07e62bc8cd3106106ae158806b04fa07c4515804702123b4423381ab16b6018c02f800303e60df4082810b105e07e450a802b016e0eec4ae41f980d609f447741ab80d609f40f8896b0006011c0f98a2b06fa06ac14d82f721e60864651920d25862cca0f9c1f31de901ae023806b1f8207e47a7406b80d6011c0fd81f9078637720fdc06b008e3692035c047056e07ec0fc8fc113d201ac0fd81f9125a07c40018b1b05fd01ae73d8379075e3e9c0358fb883f707c402380031e463cbc0fd837d1ff107ee023892d03e23c8c17f8ff9056e39847a7858500d60ebc799406b88ce094a023c1f1040a07ec035823f070e011c4968dd5056e0bfc7928e570af6119c1d78f1d04a701d421540cd92d60c0a023c2b103e207ec035820104a6370c50a81091c8e042c001823f070e011c76583af1da9011e158857f08ce00dc1ab8791212a00ec76485950856019c2db804706ca0d9c1e3848709120334767442b807620bc1d6c05f005602dc1d643bb825a120a129c1f10212000c0fd823f070e01ac13e82531bc2377c6eb8db108d219c42fc8595006e29d2129c2b103e209f408481fb047e0e1c50a91671182124461d803f0006094c05b83bb1cc60a548a543bb826a0eec00481231cb6395433886ad0b2a16f43fc85b08777119c1d6c483025a33b2129c82f00562eec02f82f6847f01ac0fd813503e228ac1d68755021209f487a8af71bb63d2472f825304ae18cc2fc8f191e5608fc3ca43ad83e2000c0fd837f1e590cfe0cd860880d701ac0fd8205067e0e161e18f24867f334c2af81fb0562041408583c307760ec41e08f3f1e6a3d34184caaf0712253c47b421385621ba437886f90612144205fc2b102924ad43cc8267017e084a175c33f20120eb48164229939e0e4a024ca730665002674585470012013c7458049041208a46da83af08560bac741422987863a2a024ce4b1d12002474585f905763a042d2830f0a79002672c8e8b1d12165c0248e810866392c11483af0ea21d4c741909121121cb400483851cce4a6474244339d163a242fc8e5903f616142158e670a7614743f6909121120022215ce8b0786288c6da40499d1617e40fd837f009210cc21582650fda399c84a8365075e0f1c3058e828a8f0ee4742453d875e3a0a175d2ed0aba157c17581ea88d711ac091453b8a763a22219c433085514ee1c38e868a5f08643e3451b89e61a4408981910f161e143a387810ffa04e48cf83b50d6d139633a88511dc904861fd821912560c2412c8121037a00ac265c1db1775131e73b8ced04c112662f38d0886ab0d54212448d80ba0184015445d8d7a1b0c15f444b84ee27c2220d2ed04bd0d16173864c85d7245486e42a780ea0f3c049841d0afa0e7a141c41d001a108207fc14f00ea132494a831d0fca15bc07f423f8b7a1fec972413382663f8a10bcb3b13fa0a5c498402980522d8c466421588e208e4236904a83ab19ac16941ab826a2f544d84173851a019a06dc61f0ab10366061839319be055c4e0888f17f902e60aa8d29112101a61d780688137145c287862880d301a44cd8e1880d30ee48038585077e405c15b8e9b2026119c05c80690086350c106810502162574096814515360de445a406994463d9c11f85bd00860adc74d901308ce20bc0b9810d030603cc41e80f500d2036c04b809b025a))) (q (q (ReplayFast.packedGroup 6 0x13245ce92950eca15bc11e9137102e06843ac91090c4e04b498243cd8a520ebc218872b260e205a067c54f0e6606a430a83750e62186440b86210dea189c096814f028a056402683cd0d5a2ad43d780cf10f20ebc3954627875e4bec395462180864bf43d983af100a1cac6438075079a095c3b046198a9e0adc39946158e620efc3d845f387861cc22eac0c517cd153e1e185d4886f14b4293854f086e2e4a1c0c52b0a4e0e0433889ed252d17561ba80331b1216cc6d045d3878636222d9c4650a2516ae00083628a2714ac29385128b3719c41c384b28ad70f046c0837d1a451566417886a804b0dfc01285478e7e4a5a289c3870ba60092223c2b711c10f9e1bf929687b310743dc85430b2d0dd66d583750db20ebc6a683cf07b214b429383d50716369c5b685f902da2dba1eccda7070e363a1bacd3106ea0dfc6d3437586ea0adc09183d90f22425494b8da687b300dc2c286d906ae0ebc1df844f08b635346cd831d1af50dd61e18c0a857717e415d4351829e051402685f285f71a4c59a4275856e023c06641d380c6017c42b81d6837717544b08a3e834b0f0c77441178a8e11141ec841f0bce29e48fc84468037006c032801b12e217ea06bc3af034a39b206ac03501aa06ea058c82f0d9e086c310409f9646046c05a401b813e296c04f80b115aa0cbc00d809f0162042406b851315aa01fc0e981170c29074e35882928163027c00d810501ae144c56a819b005a1c0c2e78cf914b63214030820b0ebe28bc05787c72432286a04fc0d705f600fc0cd809f04b2097413a801b020a035c0a882fb0336027c12c8509077a00440e991fb0e4a45d405841d390260ccc05781d284eb0bec01f819b01ae027c13a42fb8336006c08480d7013e096451d80670a3a013c0a382fb03f3334c2af81f914c6097a17dc0d70336027c28e814704eb098412cc03b028a147204fc01b020a035c2898637013e47ec057821385ee0d4441141e18ad6097204fc0d70036041431b805d041a142404f815903c2299412e41e190720974135816d03a7107c70d409f8036041431b805d105e018443980d70a262b54173820d0212066c0ad855904b609ac10c809f02db1c94301409f8c96069c35883511069006e06b819b105e006c0c1804b0152043400c8a6502aa055c12f809e81bf019c12c882f151e32e41098918813f006c0c1882f0096006417b82750336006c0c1810d105e012c42b860701ae055c28486190a2630c40aa80a9183e2b540b6864b013e01fc0e9409f8036012c0cd8183021a039403380d702ae20bc00c80a914ca05f4914809f23ca037c3788627197216440f0427581ae006c0c1804b105e00642898c5282db2b54016807f0601006e13a819b01ae006c2ce810d02f6142428986190a8e0bec033837507ce2c8c2cd80850b6605b42d588228b671384347827907d6289c21a8a8110de0a1448545ab944e10d22cdc37514b628ba1f3c37501ae006c17d819b0b3a0434078882f005609d404683e70a862ae420f43e78d1e28ba1bac0d700360bec0cd859d021a03c4417802b04ea0dd40398bcb230637f21bac27501ae0dd413a80d70a1220e417d882f0336006c2ce810d1436217a17dc0d704ea1424009803b073e0bec70d83758a8645d420f42fb80c2079213ac0d70a1218648fd827500c2238c1994275a3f6066c06b801b0b3a142428986190a8e2b5417d8a19234e0dd4375881307ce09d4949866912810bee06b801b00ce066c2ce810d01e220bc01591fb02f6142430c8ad505f600b42cd8b23065e488489742fb81ae066c00d859d021a03c4417802b23f60bec2cdc08d00e607f217dc0d70a86066c00d859d021a05ec30c850915aa20bc59185ab079e16cc2cd82fb10bd16ae06b801b0b3a142428986190336151c30a8435021a03d455f8b1b176e0bda00dc82f0022006c079814b03ad035e0cd882f0a964ba437480d70b56004400d805d009e01340eb8f7f027a171e2aa8b648b57066c2a480d70152152c37586e715aa20bc309859d021a00c407a80f1227200ec43c802b07d2023403992930ad225a22cec82f01ca040c18140a9833620bc0c1804b015226ca06bc19b0a924ba496f8ad5025a20bc084859d02fa012c05483d302ba00ec2e385cf005607c41068233016e2d6c6708a21006a43bc3ab90ab01ae113c32582148b3b041408492df033615249748aa115aa183408c811f0c520f3c838881324aa157c2b7859d19a6191c18b86370b5618bc21d4637905e018402e83028c5f229c2d6825a8c53041496f819b0a961bac2a483e90c4601840014623905e0f5c02883028c4320f40c646198a12144c417819b01ee238407080e50756012c4478341226e15a433192488c2b144c56a864a8c2703dc0cd8a9906051846303887a8c1f03dc0cf83cf07a61de40c642fd836a1a6c17e43538e1220820fec2c104e228ba0fad04303fa07d41018f3c83fb07f476642b185620d4a126c2b104990c76158831c81ff0ac407f460d856223da04cc2b1013105a6158816883d30ac40f4460985622852303c2b113c917ce158898a8bb30ac442645cf856224ca2e5c2b11439171e1588a9a8b7f0ac449342c785620b1a2dec2b1110916de158899482970ac40a5438985620e22288c2b10a211116158844487e70ac41f94245856209122d9c2b10d4d) (ReplayFast.packedGroup 6 0x12d400587cd18221fc413e8a8f183a329460940058a5214ac2938189186611446218387017a12d400281310f91002e2958527001502f6295852708a212d4294852b0f921f343d98797085a154c1ab400b98e22ab2000c0330002002c2894001819e0df4005852b0a4e0f9c3d087cd0002205c08487750cee12e2000c00b000200cc05e82b7186502f6067837d07ce42543c887a10f9a002c012852b0a4e02f42278479155a12cc608867704fa307205ec3e7212a1fb42ca80cf001602f407f8189183a19dc102925281ff00cc012827d056e304205ec03307ce42543f687910b2a033c1be800b155a117c0fd80ff0c12042405e83af0066365c8628c4683f719dc101925281ff002c01982b71839033e067800b800203fc6b586d71b0a0dd4227846d00160ebc6c440ff8a5a14ac293837d08ce12d407f823c83130adc01940bd806630a418e8c3c801700cc6c0831d1a75000629685290a5602f4228837d000210bc216800500150006296852b0f6a1fbc3cf879706c20d8c2a88000817b00cc01280bd08b6115c61b80b91b0102f605e92f3019f0c1401940bd8f6a1e7c1f38d848067033c2e980bd061e08a406780330a5a14a4295845106fa0624217842d0017002c2a9876706c50626187822906fa02f422880cf006614b429587b50fde1e7c3cb8c1906c102f61878229004a10c40fd844b0312151417680bd186635ac23383751ae50c3e21881fb089606242a28543079e1bdc3dc857b0716165a176c4c90fca16f2114c0cf078634aa0d7c46708be30f20c4c1af03120fbc06741af8452062421880cf0a4e0ec41e18089061e06bc20b82ed126d0c3e067822901120f0c2258189017a10c42958527035e0c3c4a84229819e149c0c483c30a5a2674295899f089602f42188229061f10940fd837906d213246238d2b0a4a0c3c6d04229819e0f0c1d881890a4e14b44ce8431082e0bb44cc41af8a5a149c4ce8089127d062622581af03120dfc28680bd0862033c29383b10786352462383cf099234ac292822916e90dfe21880cf0a52149c5c383b107860bb66a483cf1a5608a61be8d88831302f406780250a52149c0c483c303f6311c4098cab0452145c43686c9174a2ce4685852508ce0bb46654229a61e149c294852b1762009428c84750b2506260fd850f0a1a06bc218841706f2138406783cf09920f0c05e80250c5a062437186e10db6149c6238d2b0a4a0c3c5d38bab0bfe1ffc35941af817a033c29685290a4e2e640d783c3089613242868b930a4a311a0d7c5290a4e14b45cc80bd019e0ec41148c290a1a2e4c2338d3a817b033c05e81ae8453033c1d883c11a7d07ee06781af87620f0c6a440db8036431a05ec0bd089503663df86e907b102f606c80250566033c1e180cf006635dc66b8d891b4202f4228915d06fd036621880cf004a14ac29381af20e6187c67981fb0452112c15980d90026116406d83cf082a162c5cf83c31aee11446c440db8dee0e84305855f01b6479222cc025056614b42958459216a2daa22cc025056614a4295852707a60f3c2c58b7d16fe13442a289aa8897033c1e183c11b2d08a6012852d0a5214ac293847b08f2494485a8bb1172a10545be41fb804a41cc21880cf06f2112c1148479216a07ec2b54229804a112c01e8cf30c3e0e4c1148329005a192a225c61f035e11ec01e80d8886317cc06743ef8a52149c4d0808912a90f66373844a87070f3c02883d886770f5c2c14185882a14241cf40ff8aa20e0c3e440cf88622fd4067838717fd033e5fa85290a562ffc2bf81850f921f343d98797019e2fbc2288357000a10ba067c0cf178603fc0124185804a033c5e18bf50a56149c25a845117de03fe30e818501fd02f630b80bd0675033e2188037019e113c012847517de2fd497987ef0f2e2ffc1bfc3870afe0d5a067c0cf17f214ac2938bf508c600dc5ff81a18afe0e1c638835681ff06845f440cf819e119c5fa40cf806e033c5f280ff18090dd61bf830f8a8e0fba07fc585075e2fa407f837906ae151c5ff40ff8e6614b4294852717ea0df45b48b7316ea13242688545212e428431c40cf8e660f542968527180a0ebc5f4830f079e16845c987b90a8606d2012c0ff06ea4c0c22c80ff0a76009415b8c3c804b03fc6cb80cf06ea00dc1d78d3f00ea2b0469180251b2914ee29d83bf1b420dd401b83bf0b66362229dc459056e0efc6234513856e310a22cc0ff0a9e10c660283bf17f108f6296852b0a4e0df425a87c90f9a42543cb85aa81ff08f406780ff06f207a41c08387079b35141d78da0870336241d78d3a83d34bec0f4801b07a61072182c2b7186d03fe1828d89019e08f4417803b06ea0adc61b80370c6a0ebc6b580ff1a750c1611e82b7060a311c1c083af18510e061ba8465019e08f403a8ac118460e04621430586ea1194295852718e218ca07fc0ff25f508f62a78375047a2f0c01b8471060a2fd211ec54f047a2f245fa854f06ea00e423283058a262ffa11ec54f047a2fbc2a7837517fe2fd422c92fd0f6a1f2c29585270b3508f62a784770baa0c1411e8be8860b153c5f08477019e14a429384c9173a34040c28a4b17a20c145eb853b05da150c59c423d8a9e06861d78c04819f0dd406781a10c32205a0d0c4690dad033e30a83750e62153c39980cf0e920f3437a83af0e56)) (q (ReplayFast.packedGroup 6 0x2fc1938096817f187c00991d281370afc0f54095905e211a024c263002e213a009c0490026036a036d07f0da10006000833880d70004372404980d6004c024810503360622024c06b0092050c03686bf0d8a004c64c819b105e026c04a85ad135602fc5e582f4817f03cc13b409580de018404a404980d6012409e80e103360264081853c8093012405ac28b227218da035c049034201ac09f80e10092066c41785150c0e1a52035c0e5009201740b04049833601b44178ad50a2e1b0c35e804900d603840a0809b036a483403283ab0902181c4c18e1a8137004c160406b809201b43648057944a2d3431b40498026066c0248061020a01aa024c03b002601b464c8013012a01bc64680cf00da1af436182f523be07f2009c82f15aa0cac009804900ae0184107806506ba098473b825b016a20f428b824504ce084a02bc0490656015c47a80b50daa02fc199405780920cac130808f00260554066404980da4994009832b00ba07ca009c06d0276145c02b858f00260d1402b8013037a081c09d806d0d862b5430e861f0c7614cc052829b0ac6126470d81ed0d9e1f9a009c05700da163c09d86bd0d86145c195882f038e498c976801304be2d3402481490c9a48948ca85330e9a1992024c6c3105e15a422e85df0091015e036813b0d7a1b0c28b850f065620bc1308e77011e05540a2805701a2026c2ae85670ad2177c199874307b6228441e92250cce263a04dc0d102760cac12d806d0d7a052404d91df0bf5026e1958261027639dc04780d1105e20f41228057008e096c03686c305aa18b456a8333138e4834178860511862ccc1748b8907d6272c0cb809b178211842c5824081a30cac12d806d02761af4361851709c20b543168ad501a204940a480a50daa06d447d8bbd20be194c49c8b8d10221f7c29c915f081105262d8880e824b03441958e77105e0984047813b028a053c026802b04b601b435e85170aba159c2b482310e9a0aac645922506a2218c2ad40d18276477c56a805723fa089c210806d0656096c10e86bd0e862a2c73b882f04c2023c0a2814f009a00ac57c81550d86145c2878125030609ac0da82c701a211142478651034e0e341bd9003095a2bba092c82f009a00ac13988610912281202bc13b065609840a7808f04b639dc03686bd0d86145c417845d00ae285c10e826704d21d0c092846b036a07641ef413b80da04ec0a480b58656098404780b5105e2c0c41e828b035f013c18141498b1e081c95592ed0bf904ee19588f50daa02fc1998105021203fe1458636817f0cac47a86d515aa2a2c13791fd04e641ac14580bf0842089c17540b5811a2c2c34a40818a2e4652036c06d06562ea4040912e80db02040368a2e810302d4040813b01fe05240d080e101ca2d8c36781db0b39052609d92cd01fd04ee0cd8081016a0cac03083c923ee099207fc081029202d44178a0d01fe09bc13881db162d03fe05a8149010203fc369819b22422e0c0d7827b0342157c2b791050276237c226820f20ee122209dc0810da606bc09d8889052503fe0cd8081105e04744368329044603fc0af84ed10ad06be09f80e101ca1b3c248418980c201aa07fc69d08a902060c48b151976143c05a819b00c203fc0aa814101c2026413286cf016217c441c808081ff02d40a4806101fe03320c4c0b501fe01945d4911e81ff02d456a818900ca126412486c10d8e143c56a841d122a47f45db88e3092603fa0c4c6c719de0cac65d414982920cac0c48cba834310340cd815d02fa18da0c4c149065601b20a4c14902122d345128637016905260a4832b031232ea0a4c6d3028a183436981a115f2442c0c48149021202d40f88ad5025a32ec89781a70476023c36780af106202dc2108af314d2279c232812283431b4c0a781890292096c2e781fc83131c745d48a450c05052610680b482630394181412584ce090a07fc26702a21b2a05ac0b501b732144e48ab8819f03d401d85b6817b0ecc417828b227200ec18140b586562ea405a833301ca0384367832b0de60a040798858816b033c86a832b0d1a1bcc88586d30336451c5d4882f020a1cbc17480b5011e0964122805f0056036c2c8825b017a099c0f240bd905e295415780bd03c9036e082824503360964460886d16ee43442b0855d142e0e540928003189102d60cd914714762c8c13080b5151e07e2067c32b0de6066c8a38275144a28ec91b826104be434401f855f10ea10aa05ec82f043a15dc00185a680ab03d41814041847208542198eb2806738942fc8e26804b0d041b8400b839221a2002c7210c8220bc5494001806600140008d1f0dae0a8c1c04005801600143e0400b8066002c15183cd000b001423380370a56149c0d0400b801600041c38d26801700040028467006e14ac29384b50f9a1e5c1ab85851a5500160198025000a18740058479225a01540cf80bd006601040128479105e031406d802a817b01bc03884b680ab00cc0128479018a015405e814920b901560198025105e03146138041000201bc447802b086e015422f90c51a4502f60198041017a01c409e8092817b009423c861d096e44b2005cc430066205c0008c2300a20e2c01d882f000a00942958527070e002c22781af063a0934439801b16fe0cec20e400b870e15fc40b800118460e2c012852b0a4e) (ReplayFast.packedGroup 6 0xb604c80df01c203940cd802d016204f409f8260805b00b40f240998132037c01680e101ce039400d819b21260adc8c0855d0abe04240a2813101ea35a407b8689008e061c0a5c5550309051604c802d153a04240a2915123020adc5b286890aa90516072802d21261574070882f1ad2209c0d7413182ae052c12f86cf0855026606f832501320adc12f409981be0474070819b043e0262079d2091efd037e102802d8212037c016822d01ca038477d826518ea4adc08180f2805b037c01680e7003620bc009822d05423bec67981cd22c24a3c032925b18ea06fc0f5805d020622a442b813105ee4a4c4c1837a82772b941898ad280d71ff403540df81ce004c07080e50036066c417806500ba040c15b88570b3a1bb42ec8079111e04ec422882f10e6040c06f81570d2904ee08180d302760d0421382f702f2061417682f315020bd4258814485eb0a144a342f3895e12ac55942ed94622d7a0bcd285157e2b1416284ab05da0a1492187db0f7a2ba496b84f708e504ee25e818502764a14162828502f103ce41780f285db1c6455242dd84060eb216cc01109950856069821484d3190c13441b3826a06ca013c4770ba90056013801483d711e40f541c587f6071214ac68917b506a60d485ca82eb05d42e7421386f222720ffc1331049036e27d8cb080e70cbc009832c80df17441a94007a5f6001c676807100de18340348fc0800f001c676806f00e218341c38184800f33b4038806f0c1a33b4037807301ae001c03280db23060bda06dc0db083d035e04b8ced077a0de40378071092201cc119836725f634a401d81ff15ce11bc227829503021d443d19091088e084c16c84671d3a288406b852304c61b0c3558d870aa90b6680a800b217e148c9488a77179a1552109c18508ce084a15dc475129107fe1b38ced03fe0ef4037807109220b620ffd2fb242e0adc21f800303fe0de41d782dd07ca0aec74742dd875e3fc415dc2bb00d10b661bc809704664bec109800300d208042fc88dd075e3e62166c8931c110b1e3bf8ae4858b29ec9438650857f06440ca88bc855f13dc8c94039807223b2155c25d04090a96009864301d50a8e39091fb05e101f6447802b00fa4262150c55d0ad21974421403587ba0a92017c213005e00d46e3429384e644ba145d2e9084901f603e818c848704d451c40e98e2a0f82071c82f01d2214c0718242850301740ee427b94a222fa13ac2e712d5059e028816684e30fec4dd803b03ad07ae062861d03d507763038852818f137406341bb80be018c4db41b992762e3c14e8b428247192c96b8122830b3eec3b181850076429486041858ec63eec0dc83bf075e1fd47db8fa325f607a40c28aa303c106e67dd83af1f461d8c97d825704e906160dc8fbb075e0efc3fa87631f463edc03a92fb030a07a20dcc82f0fea10947dd8763075e3e8c03a81d325f50676822906482b7438c0ce857d21ca056a06cc50501b104460dd8b210e3604446c38b0e822328fc0dd8b21002626040328913032a09c45638281039606e4161827b0ede1db42f889150eee1e0c41b821115a62d5c08882f3069106e60ee8ae504e22b1c51f882f0372245410e82d90ca206ec5908883045906e61388ac7147e06e457282d903e61942140c91323fa2bf414082d90ca207cc0328b1906ee2bc2140d1fd00ca09ee4898afd090e2bc45f183f906b6107c7cd4271947e09ae0ec8bdf163e45f48a886f9043209cc28884dc8373244c58c8afd014606e4590801315ca260438c83e08373089c58c8913037619440328af1084612c47d581b913022b948de823f15a60b6410c917d158d06ee1358b19003607cc5728981063e1aa4489808904e20cd404b81bb1c0509c605785f1236624545698211074d09ae1358271130109ae29b823b19760b9c1354271a5660b9c489827b04e246f4569427b8a6e08ea138cae5063e13fc3868913100e1f5c3ec80d10f521ff448a8afd014609ec36f869107962c4c1c78cd483730b54572891300362c640cb8013164244bc135865105b22b1c0ec8b7122fa4544415821104320a842a081b915a509ae417826b011a023c15b81d684d72b940098b21005a2b4c189869300362c6438c8913032e09ac3ec87fd04e209ee52e86b484e3006c58c84e109ee06840738b0484d7006c58c870b0a7e138427b8899160909a638d8832804b0f5c01240f9858a03e2126c06920a508e646282dd0471090e2ec8b46848300ec01f8260847b28dc51e889b148508e646a892f05ae2482114c59d067d084e73e83c31b6600ec10983af1ce601d490d92fb25960332111c38b0705084e73c83bf1cf9081e0328205826a1aba0fdc7190e1621920fcc6bd0d8606d20f9c309208907b60b889b883d70114964801301d506ce0ff81b283b720bc07b9113021a01441de887a838f1c843018efb06ce071c047808d0e42180c2f292c3105e076c464805f020a0c0a0edc72100360bc20e3d25b1df6182486c4189883a0ef400d8cec82cf012c1f441618b860b320a7ce4f08e23c42067c2f7029e129425880cf12a60a14555415586622a4419a414f829e12a4559414f819e25441428aa882931b24263414582ce252a0a0c013012d04ee37d9285081e2b12092c3d3119103ce0ed86ec81b7245417b40d1a25e086465d40cf96aa2cf45ac40bf8026)))) (q (q (q (ReplayFast.packedGroup 6 0x5ca008c01100ca02ac017c0a7002201940178055036e1814417813514164844030805d00ca00b431183d7079e03c407b883d1766303c06683e304a2083a02ac01100ca029c908802f0022018402e8065033600b4053882f0bca02ac0ba86d509ba04340eb80a9019a062402a83e9010a0d941cc808d061a13845629285058a09fc0cb80cf050a449c17d822b240505d6017801100ca04d40cd802d01564644505402f8c0a05d4008805d005a20bc030802f0646088c6f64175802201940f1402f802200b4030882f153e004403280ab026a0174053818502ea26fa008c19b002200b40868085040900460c1802f077a076c016882f033a00440eb419d887e019c6f6803f0f320aaa0c1c0a7005e484405583bd03b6066c0278bad1bda40641e98977023e06b425b819c805f060c2cf802f00be20bc0318873033600b426e81d3021a26ac6b4925f20fa219c30185670e3a231c5e592d50e6d060e41781db030a00bc0c180a7008e233a017c05f06f2076c016866f0e4216fc2e081c7005e011c17a81a51b4a04d424541db94a6066c01691910aa906de0cd802d2321060e016805f0305068e8fe9210834312140208abe8073029c908860500ba00e415b81b90d2900e605392110bca13741f4882f00c200e40c4c1a1046a075a01cd2fb087600e482c4179814e48442f2823519da0adc01d882f03ad02ae0bc80a78d1e1c94053920d0c06300c81d40a78836006c0538419031202ac392920d0c06300c2cf8f7f0032068c11c40b380c2067c02e85748157106c392860307aa078a053c41b033e10644788c1f0b42076a019c5551635005e16a867718061942001c605043a373400b81f1000638a471289251c41005e00b83328007207486d8e25006608cc10e8dcd014e0de40018def0406388416e88b9042e36e2001c0a7006608cc71080030719029e7128e2100730e1c00c4033826a00cc51f4017802e381c710837d0155005e01c8def1c4208746e68e25070e0b746dc870700a2098c00b846508be11447148e231c3e309c43d84cd014e124201cce21043a29f4001c21d1b9a163401c800303e2082c0db8dd91c4a00cc3a98387016506a68ca81a8843b389410e83871c4108760de821d129a006210ec37916ba0dea10bc2b31c3d037622d80bb01ba120a10acb1f22e9084601684d283c72c6c00c41bd80ca00620d1c6a301120b320c1c4dd0c2505d6417809702ea184a0b9c81914cd02a6054861282db245c48884e7121d054630f863b13f5048e1bd80ab871a006646b81a305fe235c17b85e703460814146843f0daa0c8417b801911ae068c10285e7051a10fc12e817305aa4b0c0b68241061a18141f58003241a277c055804704ce087436a8253020a0ef408481e302a2085c091864b042902ae3d68a408033235c17b81a3040a20bc0de90a321e6060c055821104320abc0238019068d0abe17b91df11ad094e46b81a3140e2d1414b893c83c705440d68b2a837b235c0d181e312d606f20f1c8d723c20bda0dec2f711ae4b0c0d18205055e078c4f18185037a1eb414b84a6837b41f40de41e391ae068c102860507d6179c36a92c3105e27e40f1803d007e094c26e91832366000c1088bcd0e260a5c25384c4855f18141f585e70daa4b0c41789ef12462d0c5a28b3f055e2c944fc81e3007a094c26e898d236646f459842af857a0b6c83e8185167a06f690689de826306f40df81d90261068e12182f7258618140bf81a3130a10720d1c2f7258605fc57782f70bce1b54961920d20fe18141f586fb06ca0abc3d281a312fa0cb456c823f11023432157c6fb105e20d448382af06520cb444d8ad8865b2d145c888b11a190abe41a86fb055e2d145c88b7b095a3432194c01509190abe37d832916f20abc5a143298dba2baa0d1d1b3043205f40c1805b238d067625e8184826704cc10081a2829f0fac0ce41338266053a07dc39d073e157c501401d803a03ec1a0407f862a2394885807e863b2a9c90590fc861f09b41994309885214bc8974305866210a418042f5870a3752152c2190d4907d620f89568373041c01e8109105e181c1e985748297246c0448989131903ce084803d020e040c4b591730a3a05f4033804f005a434c0dc82a50d12081419381f501e6052a0fac7e100ce013c8b98327025622540fa42a58fc211e431f82a5092e27cc2aa818503eb011c3d641b9820e25ac01690d30fc200f4033804f22e604240dc86d323021094200837b03ea274a0dcc47b084a100434489a706f606e2095c96b0a3a0ef409542f38882096a0d2c1a51b8d07de43181f685d713246368021073d089e11390dd05d50bc623a831c8563067c15842ed8266279a091c6a90245015e016805684cb0b9c53b42298a424ba210fc3650919086e02f80630451073e0be91ea839b431c25f80eb018a00920d0c02d034106be8fe826f04da108c3758bc68323148c0ee91b082f31c841784161884e2e2a0abc153236602ac26e80a710a5054e2f586850bde12720a2d0df032213a40e7413fa3660cca09ec02d072502463048090826345f410d816081cf2d8c00a8be280df063c044806e81cb41641f9800a81c300b48f740df80362b8a05ec82f107a017c4648302806300b4018409f805a027a058c02d017a058a04cc09d06be2d32016c02d0132037c12d815304b9) (ReplayFast.packedGroup 6 0x54e17383671976095400981530c96055445b8915225d05561b38cbb02b205342a68367002609540ac912f03162454113415386ce32ec04682550026050c0ac814d225e194448a83f102a6153434f885d0a02136421e82d90199054e2a5842080eb01d42d2818b21b90546202840312250506034904c804f20bc013413f905e2fb2098c82f026102ce41780b2827b20bc0fb4127905e054a083c82f091903de417821e81d720bc0c840e3905e055a06ec82f050101f6417807c81af20bc0dd40cf905e1842066c82f1765032e41781d2817f20bc18140bb905e09da056c82f166d02ae4178bce815320bc5a5409b905e02b2040c82f10f101c64178876809720bc9674045905e21ca01bc82f10e100ce4178862805720bc2f44029905e20f2013c7210bbd0096594837d070e3a4a010c82f0cb6264c0d5401d80522a3c01f801d004a07b426e80270042163c6678033005644ba019c82f14e60a6c41e8a71091900ae01380250042008c6674021804e00945478135004244bc053920d00163dfc4ef80cf030a008c50540218032009c02e8021004a007426e803f151e2d44136827305821bcc06682190609009e0108025003a13745478047007e0ef40e0926504f609c41a1898717521bcc09f4025951e007401f820d04fa334c085802716ba25ac2b0851d05d22f340124021804200a60138efb151e007426e82731df6496c8974027951e007401f820d04fa334c085810504ea2d742b0851d24ce009618b88030051008601f8a8f004233e41068cd3076e042c082825712d615845dd851d01960ccc174920d05a5008600e84dd151e00940108292804b0064547802f241a3dfc019402185820944547801d09ba09b4897401d807e2a3c0108037003a019c3a7804b04a20c3a00ec05d0042042408382b7007e20bc0388025103a386c0138607005615d41ee801d06e100960128a8f00e2042434488290206017401b8107005a00fc0e680e3225d00960818a8f021201c450f805d006e0084083802d056e00fc417858f03d631d42ab907300b6020440e81cd008a212c012895b0849020643e847b17ce10e488a80c102a101c600c805d0042042401682b7007e2a3c1bd808100e2445477d822d0aae41cc13780450d2a1b2423d8331049627ea022c109020e20bc0224081806e00840848107020600fc547882f05964af4156813d13e602b420f407180ba00841bd8071026a042458d803f151e020404d82511415026e31581bf1415020601b912e80e300dc0108109020e0adc01f8a8f105e155c43e81af0d2a011630381250ae900de0108109241a300c5478f7f005a0064019c03320761b54011833480672d740194021905e008401b8a8f007e01145d480f300ba1a340838103056e097c2ec887b0bc206fc0388be3225d01c65d4801906f61b4c0e285430849011601b80210032041c01f8a8f058233145d4868d0aba28bc8fe887f08a601c201bc021003204240168037040a1a2418d8a510602002c221403780420424344827b151e011c084802d007e0d0c0df80230611008600c802d007e163c0f58c75004200dc075864f19a2186c4d788ad25260c1201bd18100ba0adc41780368043460402e82b7105e008401bc47b03ba1a52010cc75056e097c8c08c750b1e0424417802106d60a8431d83a910d6450416f912e804300b401f80eb0182008402291810b1e0064547882f059222ec0b28037252647f4038c37b03ea108a012c9b7141e0c2c123802515750116022813c80db1c745c482fc80ab01b403280710282004c02a836701ae071c328814909c901c638e814122ea095c11b86d50de6163c179406d8026485c21f835d105e138c0bf405580da01540e382c880ab01c400992170102026c05f81c700a9026e008809725f6035c12b8ce081031c7403886bf22ea026a038d07f0eb901569068b3280731b440409144806f4654325912b046100267f580370786002470040379fd60ee47ec40099fd601a41df8fe900aa3fac1df8fe900d201d48628009006e161409a808300723fb417880a91fbe3e4c22d83570f361d6c0d980711ddd00e601c8d3d1ddd02a67f583bf1fd201a403a84cf150a156c67680130c96062c44b40719fd201d48628009010600e47f682f11fbe010c049812d00e20de423e4071854e0c0400c40399c023fac51182b7008601a41df80751fd2024c267922900ea024c096800908e216241fd803907a6091441f80550fa6120c7c080bb25123f7a02ac37903d100e60968009006e43940ad84bb099210747ef837901b9008e0058039105e181405383550daa484483f800b00c2017400885230a3e05e443b81e7107a00ac42984c3072e0e8c2dd8a6f02aa131a005c0a711a602ac908800b0daa008c607860523fa033c0539211079e02ac3f981850392020c562928516120b12011c0a72422008c1e786048047018402e8011014e20bc01185230a3e21dc8e886f12391008e053921106da002c05588d300c2017400889970d2a025c69482b703de0684886820e8017029c90888d3002203d4275866b0daa18141e785e3132e234c26b86d50022029c9088605079e13ac83f8209105e0f5c011848d026a02ac10a866b00aa01c48e485ed01ea178c0058945049901c6038807b04b9015607a8097066a0154093851f0d29015604b84910bc6)) (q (ReplayFast.packedGroup 6 0x23e4574400f801e00de01591e103c900ae13c817e801f003c4bd8ae3006e2ba43858049120a04d451b86050056056c186816a809314dc007897b120a055c51a8ada8067012401c871f15622b94043804900722b6401986510b5244bc48a881300d1021e65d8ae5007201244bd8d6f0e3e2ac4024871f120a022401c8ae5051229ec91082cf033e029456e88a3051d012601c890515ca2ba4043808b12f60a240378048810f2b845728ae9146e2414043897b0117037c29b800e807324145728ae115b627fc3d587d10ffa00e40458ae9026a19244438a3715960c34068825e811724145708ae515b627fc3d487d70c022b8c3d587d10e8a0e4456a897b031e0224278811302721a640458cba807324145708ae515b627fc3d487d70c022b8c3d587d10f4e1d141c8840b010600e45748ad512f6025c0c784f1022604e434c808b8bf644bc18681208073174427783c480572b8c482802b14f644bc0508055038e07ec1f0402b893204b41fa400f801e2b640158039016a002c0468041019500e6009802b001e2b6402f8ae3013a2414574870b001600c60ac84e1005a033404780f1013202fa015cae3001e2b6404e802d0336268c04f830d0062138401c8ae90e1646dc3eb87d90f9e1ff4045802b15ba06b45708cff1882175c5728a3702ae28ec56d86491595022e270830d0ae21ad43498acb064a175c51b402b813e00c401c8ae900564b5a01cc02d120a0cac51b85170d922b7404581fe806300b401882e30071027648283fd08262b6c0ab8ae4801f003c0088014812b142c89f404995962bfc53d401595c617ec65d912f00920de4258834f0956194432f8add05ce005409380f680932b941bc84251a0500de36a80330bce01da019c025004f00143444021800a1a343974005800a009477d40058e3600142ad869b021219fc01080bd006609d434b802680671a6c01080bd0c861c6c01b8101004f416c072400582a6001488a8065012a048c14580218c7619040138021005701940a940218056012435e86c90c821c6c20f8033036a156c2ac8153012a027426e802107d20e6c059409d80ba02e40dc84c0812b1c6c2bc8c83132602ea015c15300ca012435e86c90e3600ac0da89930602235a015c63b0c8200ac02486bd0d921c6c132814f0a62296400c40498c76190406a8095009200ac37c8643013a1084058409d8c76190406a80950d921be400983bb013a26f2058c0b105ce210a06ac6410d7a1c6c0da85590b72197c32e855b0a6a1b2405e863b0c86004c35480ed01fe035415a85c9044a24d452680e70ae6060418380db21e21ca44d28967021e093c67a858681ff190406d801302920c52076c0130c86190435e855b01b61c6c29a80570d92039c18384c70629039e0b8817b02fa0eac08640db8306434206ac535036a0ae41108558817b190c0a98a09034d018e03180bc8097137402540398072086a061cbb5122102ee320813c816b00b408a40b18c0a0cca052c01b0561024603c8124810b00b4042407f82a6166203bc0a503c901ce173811080c30c7c28d4057818603b2025c05d017500e60848168805f101c06d400f86f2002400780250026006c01681050c6e0174030842506f600bc1fb8213183e0d0446382ed225e012c0d3402f86f202bc1ee88fb20be12c42009002801f0de4007402585ce054a007c5fb0013006c90880730012051c306801d005e078403b815900260064082800f005a04b405781e518b607c40308605020e062c31180b718760094534888c80130024007c2e70299002601c800900364844082803b0c461812004c03900e600b40cd8b23246e45c4512811f0236007408382e900ae0984121802d0ca2003c09985af00fe002202bc2bb1946168c0ea4039803648442f2802d025a00e4174801900ae08d4106810721b22d6c012888d016e08cc06a4039803648442f28073005a066c0488b23246e2d3408d81cf07d2171401c87b703162f34473409185c201cc0cd825880e701cc070802d012202d40b180b1011e04644fc81e4816b00b40398163038e0ba4048c073005a02d2039c0730082007412e821110261a52039c073005a066c08e815f00820572005c02f0016081465d806502120174030810501ce024419f83a521b1024600c860505821b5418d80910602088c26040e7840a019400c800b020a0184084820b005e32ec90682c10daa0b9c0bf813501fe25cc18d809102e604bc18080e7135900be102800b19760b0436a830d0c0a0fac173817f05aa04d411e400b9976081403280190582496c005802f0daa0cd418d83008307019400e417987da006201ac3d7006905d64948ba10ce5059600e820e82b700741304157882e18120a9c5fb029b4b0c0f241438082096a003c00715f5027613e84c680eb025c263804186ce006c020815324220d9c0a18075015e183203ac36702ae0fac09a8013061a0b5411e836702a6071c0ab83eb00820064186808305aa023c04680290b5a0274328836f1a5a453c482404180ca055c0a98417071648341f581c7026a0d9c009814302b200b40a6812d061a020c8b38205011a0ba44d589df013a04fc4648b5b016e45d4382804100ea338406a8a2080830b5400680411682061c46888ab169e13ec31e41578c0a054a0aac34b1205054e2fd83670026054c173801b0e4d) (ReplayFast.packedGroup 6 0x19bc22792d709462152002c05300520014028883b120d00a614e800e802f098c00f400d80360afa003c00700e2000a003c071227e255c167800d0d9200dc003930d014a183c01a400792ae44fc01b82cf001a001c12486c90a0e151438f8ad5088a10d400b810d004e0164697865112fe242c0448174802f255c89f800d0d92001c2a28017045a054a00bc105008200dc12486c9006a0e242b3856f0cda0b840084007802e00344ab913f00521be43648545059e2b541ea868313be01dc01a804100ea01cc0034077a27e1b244ab85070a8a0b3c38f843500e2045a01ac7f3069a49cc2b2400d803e0b3c4ab913f0a8a141c38f8071006e228c0108ad5001a1a3421a91130ca22c040378aeb0b5212a401a400d806e02bc2f88021001a22ec0fc805914fe043454a91fc80eb14f4676407381ea2afa038c0650021007600e8038800b00140a8406f800a2c12036c00513b901a6002813a80cf001451f4063800a0b1a02fc00500e5017600280d080af00140f94055800a030a029c0050475014600283f0809f00146d4404d800a2602023c005158d01160028ad280870014544403f800a2bf201ec005122500ee0028b0e807300145904037800a107a018c005162500360028031084a081c0068013029100c6002800d0d92141c409825b0fca07f2006c013006e00340184037808649e2018c6c904be333a006c0290d861b24409850b001900a600283d11496141c2104023802e096a00fc005225d007614e8916802f060c008c0050bf5003629981a900424b22004c32b004100160028971002204140ab81090012181490685f7002e09f4141801f001a008c3f98565114a0d340c388d10ce211a414b8b52802f007430280050022008c082920d0bee25c41bc81090012003412e8b5b0ada04fc05b8bf30fe6159445281e502a6080400b8651025a45542414017801a477c1904011801200349068ded0aca005c3f940098012182c0088030803b008c10240118022334c2af83a112da00e2008c02301f600dc00e830d00460014932803f014e004402f80a920fe181490689f50716277c01d805f01d600a426d91bb019e1214224403780464994002805f0022029c90689f5006e03ac01dc06d23be01da01bc00d16c9007600e860b001a097a014cb2704721a8c0fd816a803b008c0e1400982ae00160028009014e48442f2801d0046003400581e50daa0c82002c0372422008c0028a8d03c900163028023005200f401b92110076204c2e48105021600341e980050c1a416402b84d50546428c24a847f097900ee00e8031801a097400540298046019c027896b16c60792006c023007600341de8093001a00260048010801b071c006801100460adc26e81d123060792006c1570076015401186090c0a0fac948841b008233b415b90d90052017c09f80b500c602fc02291750e0a1ba48d6849b05d20174023805301f201340289265001a01a43128031122e4a9448240698822258a02ec023118600c44ed402b823e0382011c02300ba0042011c1bd06f2017401581c700450176106806500ba00aa011c023012d017600480748057019401591e100ba082c0d1405d80564b0c011800a80af4ad409488128057002c032802b00ae060c12e826124b61b5483f860500460024082810b0bb20cc408382f90c1a02447c3869480af1794015928280a3055c26482eb001a1462026c14321b100d689392fb028100165578389129e0632001c00309220adc0cf800525be15241e98694800b067c01e80030a3a12440268109014e0adc00d805121a6031402b803500ba2cbc6e583d30fe637b42b286770ca2445400280ad0a410176344873707a6255c1bd8abc80af107c0bc81f303ea192c14a4051833e00f4001851d0922042405382b7013611ec92380dd0e6d000e08480a7003a0adc01e819f0036000c6e5913b083e014407980570a0a04ac4fb820480af019c8b9852109a2059c1178efb00ed0146001913b1b960424053841f02fa0adc059805d0c0e01ec0b289150522039c23d8736800703040be810902060adc01e819f0dd21bac391800300a2150c02b83e90c0e06e4083804f1efe171a02bc19f007a040c06086eb0212000c0288543056e0f3c34a40518156014403e40038e461c7c37482b7007a029c0cf801b083e05e42a480030dee015c290807100a2013c07e837b1efe052a02bc47b0529012602b80c712f100e603c860c806719bc4b88ab103e601fa00ad045071603ba007c049002a2b8c034803315ba022c4bd800f15ca2414328803909462ba43258adf25ae029404485d11c89012600a804915c50056034803315ba2414045897b031e003c57280150bba0ffc0518715095a13e45e2849f0ca20d640778ade80d3022c4bd803315ba01a457184f9002a2414051808910b501a60198add001e2b94024803915d2192c96b85d120a100e638f8015078e003c35d8038809300541e3800f03e617ea019c033120a022c4bd8015078e003c57280a3007214140748ae280672414045897b002a0f1c0078ae500720224019809515d2140c2e8806f1c7e2b2c90b8d2901024662019c08b12f6241400a83c7001e2b941ff8ae3084213f4816831d071e17e43ce401595b6005400788ea802b2b640078015001e32ec8978aff1596067c045897b001e2b94482806f0066))) (q (q (ReplayFast.packedGroup 5 0x4b7c1778907082a24242e885dd0ae2412433885fe802f006c004401380ca241a004c0290016004c16a8011003e00840148023003e004c16a801d1216002c00480e3002d008e00f801100260b54014800b004e00aa00bc029122e010402a88bd0326240c3498319005d004e00b8083003a00a4485800b0082001402a800f0026245c11f88bd033600b40d68a3b02da2d244814013801e00a40058041000a01540098035008a22f200bc029001601040028055004622f40078017047e245c01a804592060c444e19192802f007c00880170052002c015c2d5004309ac942401780aa00a401188bd0082001401089170552240c02a801d0052242c0058041000a003c00b823f11e60b5407140218052008c45e801d121601040028055004209a4007830d121e05142e64009805200ac004890280570114005400980520154005800f0332002448b8041062600aa011c01300aa002c00781990052010448b8023061a0c94481802b8d2600ba011c029122e0154005800f0332066c00f801d12160104002802b02de4b9c48787d90ba21e9c14f83c512060e4408e80850f8a242200ec00f008204d400e829d11b5007600f801d0046011619280508047007400980230ca2003c02a802902aa245a011c01d001200a448b804500aa0104002800f03324b9c3ec87fd00460c34192833d1205008e00b802911e600740048917008a01540208005001e066497387d90ffa008c10c890306260cf2014c0290081007600e800f00820a7445e404589ea015200ec01700aa064c020800509f24b9c3f1878d009e003c11f878f053a002c022801c809f0b54007804f00820a74479404f801e010414e804f0ca2014c013891680a7003c02a81930082001427c92e70fb21ff4354831f067a0044481804f0ca24acc480813511b6086402992ef01de422c02d911501ae0c2a029c91700aa064c020800509f24b9c3eb87cf0fb61f0c096844f121a127c0ef889f02c2243a028c2190045013e02a81930082001427c92e70fc61e34028800f00a6013c7ea405380220144337800b003e0b540078053250a03d40ec8177006a4b02029c29d00810146007805500820074318831f0b69013e14e800b008b00d418889028083014c007813500ce00f402a8719008200e4009804d006a013c35c8044806b0c9c01a4041826a019c020830d006a01a2020c011003e00dc09a806700aa13ec8c982d504d6018a01bc13502a6017c00f403580ba008a015c4e1005605b2002c0050ca20fac8228052800b00a4002890d0caa014c00389170e1e0fac2e8800f066e006c96f8b81006a242c282890f110e1a442fa806a806b) (ReplayFast.packedGroup 4 0x13cc089920f076a04e2002c001032a00240038039063e222c3c387710f8612a416191c3039600fc14291fd0085000e14b8001800a00940008005001206140018d8d1219000e005890b0012001439184a10066241a000c00b000a0024172890125d2067c007872305aa0b5c07388c3222a0034000865b0192004c0018ab100ad004e00280090016006c00382288007067c26f800300ae0e640254001800a0024172890105aa002c97480e7001e4454006890d0cb21c8c0cf890b00921384003801b117a00f448b87090d0e06d431685db050e04d4000871711e6236c48182a5121d0036822819f0e460054077865f0b01002e002800925d21384003801b170222f4822819f001e003401e89170e120dcc4878691022646742e88137121225d400f80d3082a06c447140058012001c48b80050036140c45e40058016003c3288009000e245c00b88bd000a242c325801100420b844808657095e004a010c6510012001c48b92d7002201940078009000e2e0445e803d122e241c25782990cae0a1c461890111e626145b8813122fa0c8448482d1121a09541ad8fce800b005c0078009000e2e0445e8651000a0b545359285118603d4032801d8006450a002c009007a001c48b8709000a44cc3c387850f12018440687fd1002243c06c8505121a)) (q (ReplayFast.packedGroup 1 0x6400282e101ea007400440058012001c01c801b009a0c7c328870d00020654023806311161e2c3c287470f021ff44af806f000a00ec06c80312342) (ReplayFast.packedGroup 0 0x3c008806500020a7401b800300da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27698 : (runProg 6 (evenMask 217) (s27698,get4 s27698 0) p27698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h38 h68 h72 h76 h88 h90 h96 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s27698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R (R Z7794 u116 116) u118 118),(R u1 Z3 1)⟩,⟨(R u24 Z983 24),Z5273,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z2041 38),(R Z6092 u116 116),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6989 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z244,Z4572,Z244,Z244⟩,⟨(R u24 Z1188 24),(R (R Z5424 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6248,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3110,Z7119,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R (R Z5566 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u38 Z2365 38),(R Z6514 u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3261 127),(R Z7273 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5112 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1826,Z5776,Z1826,Z1826⟩,⟨(R u49 Z2545 49),(R Z6675 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,(R Z7585 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7821 u118 118),(R u65 Z28 65)⟩,⟨Z1058,(R (R Z5313 u26 26) u90 90),Z1058,Z1058⟩,⟨(R (R Z2080 u72 72) u102 102),Z6134,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2952 113),(R Z7017 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4682,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R Z5461 u96 96),Z1235,Z1235⟩,⟨Z2244,Z6323,Z2244,Z2244⟩,⟨(R u127 Z3164 127),(R Z7153 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4836 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R (R Z5585 u26 26) u90 90),Z1520,Z1520⟩,⟨(R Z2399 u102 102),(R Z6584 u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3295 127),(R Z7338 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5183,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),Z5841,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3647,Z7660,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4136 u26 26) u90 90),(R (R Z7840 u116 116) u118 118),(R u65 Z66 65)⟩,⟨Z1086,(R (R Z5338 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2122,(R Z6158 u116 116),Z2122,Z2122⟩,⟨Z3002,(R (R Z7034 u116 116) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),(R Z4769 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R (R Z5515 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2304,Z6423,Z2304,Z2304⟩,⟨Z3213,(R (R Z7170 u116 116) u118 118),Z3213,Z3213⟩⟩,⟨⟨Z704,(R Z4880 u72 72),Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5714 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2479,Z6616,Z2479,Z2479⟩,⟨Z3418,Z7382,Z3418,Z3418⟩⟩,⟨⟨(R Z911 u90 90),Z5212,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6030,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3718,(R (R Z7685 u116 116) u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R (R Z4384 u26 26) u90 90),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5379,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2148,Z6204,Z2148,Z2148⟩,⟨(R u127 Z3051 127),(R Z7065 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4789 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1428 76),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2348,Z6452,Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z7230,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z721,(R Z4902 u72 72),Z721,Z721⟩,⟨(R Z1786 u33 33),(R Z5749 u96 96),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2527 113),(R Z6647 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R Z7442 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z952,(R (R Z5234 u26 26) u90 90),Z952,Z952⟩,⟨Z2024,Z6059,Z2024,Z2024⟩,⟨(R u127 Z2834 127),Z6931,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3763,(R Z7723 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R Z7801 u118 118),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z5286,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z2045 38),Z6098,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7004 u108 108),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u38 Z262 38),Z4624,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1192 24),(R (R Z5428 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2191,Z6268,Z2191,Z2191⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7125 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1497,(R (R Z5571 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2378,(R Z6526 u118 118),Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R Z7280 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5117,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1843 u4 4),Z5780,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z6683 u108 108) u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3617,(R (R Z7624 u108 108) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7826 u108 108),(R u65 Z32 65)⟩,⟨Z1070,Z5320,Z1070,Z1070⟩,⟨Z2084,Z6139,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z7021,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4692,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),Z5495,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2250,(R Z6342 u118 118),Z2250,Z2250⟩,⟨Z3177,(R Z7158 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4853 u72 72) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R Z5605 u96 96),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6594 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7346,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5194 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1926 38),Z5848,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2664,(R Z6710 u118 118),Z2664,Z2664⟩,⟨Z3680,(R Z7665 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4197 u26 26) u90 90),(R (R Z7844 u108 108) u118 118),(R u1 Z104 1)⟩,⟨(R u24 Z1090 24),(R Z5363 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2133,(R Z6164 u118 118),Z2133,Z2133⟩,⟨(R Z3013 u90 90),Z7041,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4774 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5520 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2326,(R Z6430 u108 108),Z2326,Z2326⟩,⟨Z3222,Z7179,Z3222,Z3222⟩⟩,⟨⟨Z708,(R Z4886 u72 72),Z708,Z708⟩,⟨Z1629,(R Z5729 u96 96),Z1629,Z1629⟩,⟨(R Z2502 u108 108),(R Z6623 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3458,(R (R Z7390 u108 108) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z915 u90 90),Z5219,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1999,Z6035,Z1999,Z1999⟩,⟨(R u113 Z2745 113),Z6906,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3725,(R Z7700 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4404 u26 26) u90 90),Z194,Z194⟩,⟨Z1168,Z5400,Z1168,Z1168⟩,⟨Z2152,Z6210,Z2152,Z2152⟩,⟨(R u127 Z3062 127),Z7075,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4794 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5541 u26 26) u90 90) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2352,Z6468,Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R Z7236 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5062 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,Z5761,Z1796,Z1796⟩,⟨(R u113 Z2531 113),(R Z6654 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,(R Z7466 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z965,(R Z5247 u96 96),Z965,Z965⟩,⟨Z2029,Z6071,Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z6969 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,(R Z7727 u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R Z7808 u108 108),(R u65 Z19 65)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨Z2049,Z6103,Z2049,Z2049⟩,⟨(R u49 Z2921 49),Z7009,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4648,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1196 24),Z5449,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2230,(R Z6282 u116 116),Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z7140 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5577 u26 26) u90 90),Z1503,Z1503⟩,⟨Z2386,Z6532,Z2386,Z2386⟩,⟨(R u63 Z3270 63),(R Z7286 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5144 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1873 38),Z5788,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z6688 u108 108),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3632,(R Z7638 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R Z7830 u116 116) u118 118),(R u1 Z41 1)⟩,⟨Z1075,Z5325,Z1075,Z1075⟩,⟨(R Z2107 u33 33),Z6146,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2977,(R Z7025 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R Z349 u72 72),Z4708,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1280,Z5503,Z1280,Z1280⟩,⟨Z2259,Z6402,Z2259,Z2259⟩,⟨Z3197,Z7162,Z3197,Z3197⟩⟩,⟨⟨Z689,(R Z4861 u72 72),Z689,Z689⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5653 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6599,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,Z7370,Z3326,Z3326⟩⟩,⟨⟨Z864,Z5198,Z864,Z864⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5853,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2668,Z6885,Z2668,Z2668⟩,⟨Z3686,Z7672,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4254,(R (R Z7848 u108 108) u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R Z5368 u96 96),Z1107,Z1107⟩,⟨(R u34 Z2138 34),Z6174,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R Z3017 u90 90),(R Z7050 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z455,(R Z4780 u72 72),Z455,Z455⟩,⟨Z1392,(R (R Z5528 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2330,Z6436,Z2330,Z2330⟩,⟨(R Z3227 u118 118),(R Z7183 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z713,(R Z4890 u72 72),Z713,Z713⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5735 u96 96),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u49 Z2509 49),Z6632,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R Z7396 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z935,(R (R (R Z5224 u26 26) u90 90) u96 96),Z935,Z935⟩,⟨Z2006,Z6043,Z2006,Z2006⟩,⟨(R u38 Z2767 38),(R Z6914 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3735,(R Z7707 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4420 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z5413,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u34 Z2156 34),Z6218,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3085,(R Z7104 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4798 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1469,(R (R Z5548 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u38 Z2357 38),Z6480,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),(R Z7246 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5073,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,Z5768,Z1813,Z1813⟩,⟨(R u113 Z2536 113),(R Z6662 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,(R Z7472 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z970,(R Z5261 u96 96),Z970,Z970⟩,⟨(R u38 Z2033 38),Z6080,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2852 127),(R Z6977 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3797,(R Z7771 u108 108),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R Z7813 u118 118),(R u65 Z23 65)⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨Z2064,Z6118,Z2064,Z2064⟩,⟨(R u113 Z2940 113),(R Z7013 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4664,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1200 24),(R Z5457 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2238 u108 108),Z6298,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),Z7148,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4827 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5581 u26 26) u90 90),Z1510,Z1510⟩,⟨(R Z2395 u102 102),Z6578,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3274 63),(R Z7302 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z5153,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,Z5828,Z1912,Z1912⟩,⟨(R u49 Z2609 49),(R Z6696 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3639,Z7652,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4034 u72 72),(R (R Z7834 u108 108) u116 116),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u24 Z1079 24),(R (R Z5330 u26 26) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2112,(R Z6152 u108 108),Z2112,Z2112⟩,⟨(R Z2991 u26 26),(R (R Z7029 u108 108) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4728,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1286 u90 90),(R (R Z5509 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2267 u12 12),Z6414,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3202,(R Z7166 u108 108),Z3202,Z3202⟩⟩,⟨⟨Z695,(R Z4865 u72 72),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5698,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2475,(R Z6610 u108 108),Z2475,Z2475⟩,⟨Z3412,(R Z7378 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z888 u26 26),Z5206,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z5865,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z2700,Z6894,Z2700,Z2700⟩,⟨Z3704,(R (R Z7679 u108 108) u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4314 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1123 u88 88),(R Z5372 u96 96),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u34 Z2144 34),Z6190,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u63 Z3037 63),Z7057,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4784 u72 72),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1401,(R (R (R Z5532 u26 26) u90 90) u96 96),Z1401,Z1401⟩,⟨Z2343,(R Z6444 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z7195,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,(R Z4897 u72 72),Z717,Z717⟩,⟨Z1765,(R Z5741 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z6639,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,(R Z7429 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z948,(R (R Z5230 u26 26) u90 90),Z948,Z948⟩,⟨Z2013,Z6052,Z2013,Z2013⟩,⟨Z2775,Z6925,Z2775,Z2775⟩,⟨Z3759,(R Z7715 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4542 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1184 24),(R (R Z5419 u26 26) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2172,(R Z6228 u118 118),Z2172,Z2172⟩,⟨Z3092,Z7114,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z550 79),(R Z4806 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,(R (R Z5561 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2361,Z6500,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z7267 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5103 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,Z5772,Z1818,Z1818⟩,⟨Z2541,(R Z6668 u118 118),Z2541,Z2541⟩,⟨Z3595,(R Z7484 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u24 Z975 24),(R Z5266 u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2037,Z6087,Z2037,Z2037⟩,⟨(R u24 Z2872 24),Z6981,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3811,(R Z7779 u116 116),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z7798 u108 108),(R u1 Z4 1)⟩,⟨Z985,Z5274,Z985,Z985⟩,⟨(R u38 Z2042 38),(R Z6094 u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6990 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z247,Z4576,Z247,Z247⟩,⟨(R u24 Z1189 24),(R (R Z5425 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2187 u98 98),Z6252,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7120,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1494,(R (R Z5568 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u38 Z2368 38),(R Z6516 u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),(R Z7275 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5113 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z1829 34),Z5777,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2546 49),(R Z6676 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3614,(R Z7600 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7823 u108 108),(R u65 Z29 65)⟩,⟨Z1063,(R Z5316 u96 96),Z1063,Z1063⟩,⟨(R Z2081 u72 72),Z6135,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u113 Z2953 113),Z7018,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4684,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1248,(R Z5462 u96 96),Z1248,Z1248⟩,⟨Z2245,Z6326,Z2245,Z2245⟩,⟨(R u127 Z3165 127),(R Z7155 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4849 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u26 26),(R (R Z5586 u26 26) u90 90),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2400 u102 102),Z6587,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3296 127),(R Z7340 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5186,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),Z5842,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3649,(R Z7662 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4152,(R Z7841 u116 116),(R u65 Z67 65)⟩,⟨(R u24 Z1087 24),(R (R Z5339 u26 26) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2125,(R Z6159 u116 116),Z2125,Z2125⟩,⟨Z3003,(R Z7035 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5516 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2315,Z6424,Z2315,Z2315⟩,⟨Z3215,(R Z7171 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z705,(R Z4883 u72 72),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5715 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2494,(R Z6618 u116 116),Z2494,Z2494⟩,⟨Z3420,(R Z7385 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R Z912 u90 90),Z5215,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6031,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u113 Z2739 113),Z6901,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,(R Z7686 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z4392 u26 26) u90 90),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1129,Z5380,Z1129,Z1129⟩,⟨Z2149,Z6206,Z2149,Z2149⟩,⟨(R u127 Z3056 127),(R Z7066 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4791 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1429,(R (R (R Z5538 u26 26) u90 90) u96 96),Z1429,Z1429⟩,⟨Z2349,Z6460,Z2349,Z2349⟩,⟨(R u63 Z3244 63),Z7231,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z722,Z5057,Z722,Z722⟩,⟨(R Z1787 u33 33),(R Z5750 u96 96),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2528 113),(R Z6648 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3519,Z7443,Z3519,Z3519⟩⟩,⟨⟨Z960,Z5237,Z960,Z960⟩,⟨Z2025,Z6060,Z2025,Z2025⟩,⟨(R u127 Z2837 127),Z6939,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3764,(R (R Z7724 u108 108) u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R Z7805 u116 116),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),Z5292,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z2046 38),Z6099,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7005,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u38 Z263 38),Z4634,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1193 24),(R (R Z5429 u26 26) u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7126 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1499,(R (R Z5572 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2380,(R Z6527 u118 118),Z2380,Z2380⟩,⟨(R u63 Z3267 63),(R Z7281 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5125,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1851 68),Z5783,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2550 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3618,(R (R Z7625 u108 108) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u72 72),(R Z7827 u116 116),(R u65 Z34 65)⟩,⟨Z1071,Z5321,Z1071,Z1071⟩,⟨Z2095,Z6140,Z2095,Z2095⟩,⟨Z2961,(R Z7022 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z4698,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,Z5497,Z1273,Z1273⟩,⟨Z2253,(R Z6343 u118 118),Z2253,Z2253⟩,⟨Z3194,Z7159,Z3194,Z3194⟩⟩,⟨⟨Z669,(R (R Z4855 u72 72) u96 96),Z669,Z669⟩,⟨Z1546,Z5615,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7348 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5195,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1927 38),Z5849,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2665,(R Z6711 u118 118),Z2665,Z2665⟩,⟨Z3682,(R Z7668 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4228,(R Z7845 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1091 24),(R Z5365 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2134,Z6166,Z2134,Z2134⟩,⟨(R Z3014 u90 90),Z7042,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4776 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R (R (R Z5521 u26 26) u90 90) u96 96),Z1388,Z1388⟩,⟨Z2327,(R Z6431 u108 108),Z2327,Z2327⟩,⟨(R Z3224 u118 118),Z7180,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z710,(R Z4887 u72 72),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5732 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2503 u108 108),(R Z6624 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3460,(R Z7391 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z917,Z5220,Z917,Z917⟩,⟨Z2001,Z6036,Z2001,Z2001⟩,⟨(R Z2750 u118 118),Z6909,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3726,(R Z7702 u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4408 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z5401,Z1171,Z1171⟩,⟨(R u34 Z2153 34),Z6212,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3063 127),(R Z7079 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4795 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1447,(R (R Z5544 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2354,Z6472,Z2354,Z2354⟩,⟨(R u127 Z3250 127),Z7237,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5063,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,Z5762,Z1799,Z1799⟩,⟨(R u113 Z2532 113),(R Z6655 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3561,(R Z7469 u108 108),Z3561,Z3561⟩⟩,⟨⟨Z966,Z5248,Z966,Z966⟩,⟨Z2030,Z6072,Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z6971,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3774,(R (R Z7730 u116 116) u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R Z7809 u108 108) u116 116),(R u65 Z20 65)⟩,⟨Z1037,Z5298,Z1037,Z1037⟩,⟨Z2050,Z6107,Z2050,Z2050⟩,⟨(R u49 Z2926 49),Z7010,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4652,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1197 24),Z5450,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2235,(R Z6286 u118 118),Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z7142 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5578 u26 26) u90 90),Z1504,Z1504⟩,⟨Z2387,Z6570,Z2387,Z2387⟩,⟨(R u63 Z3271 63),(R Z7288 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5145 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1874 38),Z5819,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2594,(R Z6690 u116 116),Z2594,Z2594⟩,⟨Z3633,(R Z7640 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4006 u72 72) u96 96),(R Z7831 u116 116),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1076,(R (R Z5327 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z2108 u33 33),Z6147,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2986,Z7026,Z2986,Z2986⟩⟩,⟨⟨(R u24 Z369 24),Z4710,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1282 u90 90),Z5504,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2263,Z6404,Z2263,Z2263⟩,⟨Z3198,(R Z7163 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z690,(R Z4862 u72 72),Z690,Z690⟩,⟨(R Z1550 u96 96),(R Z5656 u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6600,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,(R Z7374 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z885 u26 26),Z5200,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1932 38),Z5854,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2670,Z6889,Z2670,Z2670⟩,⟨Z3697,(R Z7673 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4270 u96 96),(R (R Z7849 u116 116) u118 118),(R u65 Z126 65)⟩,⟨Z1108,(R Z5369 u96 96),Z1108,Z1108⟩,⟨Z2139,Z6182,Z2139,Z2139⟩,⟨Z3018,Z7052,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4781 u72 72),Z459,Z459⟩,⟨Z1393,(R (R Z5529 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2338,(R Z6438 u116 116),Z2338,Z2338⟩,⟨(R Z3228 u118 118),(R Z7185 u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z714,(R Z4892 u72 72),Z714,Z714⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z5736 u96 96),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u49 Z2511 49),(R Z6634 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3489,(R Z7397 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z939,(R (R Z5225 u26 26) u90 90),Z939,Z939⟩,⟨Z2007,Z6044,Z2007,Z2007⟩,⟨Z2768,(R Z6915 u118 118),Z2768,Z2768⟩,⟨Z3739,(R Z7709 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4458,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),Z5415,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2159,Z6220,Z2159,Z2159⟩,⟨Z3086,Z7110,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,(R (R Z5549 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2358,(R Z6486 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7260 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5074 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,Z5769,Z1814,Z1814⟩,⟨(R u113 Z2537 113),(R Z6663 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3582,Z7473,Z3582,Z3582⟩⟩,⟨⟨(R u24 Z971 24),(R Z5262 u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z2034 38),(R Z6082 u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2859,Z6978,Z2859,Z2859⟩,⟨Z3799,(R Z7773 u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R (R Z7815 u116 116) u118 118),(R u65 Z24 65)⟩,⟨Z1052,Z5307,Z1052,Z1052⟩,⟨Z2073,Z6122,Z2073,Z2073⟩,⟨(R u113 Z2943 113),(R Z7014 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4668,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1201 24),(R Z5458 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2240 u108 108),Z6306,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7149 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4828 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1514,(R (R Z5582 u26 26) u90 90),Z1514,Z1514⟩,⟨(R Z2396 u102 102),Z6580,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7305 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5155,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1913,Z5832,Z1913,Z1913⟩,⟨(R u49 Z2610 49),Z6699,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,Z7653,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4036 u72 72),(R (R Z7835 u108 108) u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1080 24),(R (R Z5333 u26 26) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2113,Z6154,Z2113,Z2113⟩,⟨Z2992,(R Z7030 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4732,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,(R (R (R Z5510 u26 26) u90 90) u96 96),Z1287,Z1287⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3203,(R Z7167 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z697,(R Z4866 u72 72),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5710 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2476,(R Z6611 u108 108),Z2476,Z2476⟩,⟨Z3413,Z7379,Z3413,Z3413⟩⟩,⟨⟨(R Z889 u26 26),Z5207,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z5867,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u49 Z2706 49),(R Z6896 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3706,(R (R Z7680 u108 108) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4316 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5375,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u34 Z2145 34),Z6198,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3045 127),Z7059,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (R Z4785 u26 26) u72 72) u90 90),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1403,(R (R (R Z5534 u26 26) u90 90) u96 96),Z1403,Z1403⟩,⟨Z2344,Z6446,Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z7197 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,(R Z4898 u72 72),Z718,Z718⟩,⟨Z1770,(R Z5746 u96 96),Z1770,Z1770⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6640,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3496,(R Z7432 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z949,(R (R Z5231 u26 26) u90 90),Z949,Z949⟩,⟨Z2015,Z6054,Z2015,Z2015⟩,⟨Z2806,(R Z6927 u108 108),Z2806,Z2806⟩,⟨Z3760,(R Z7716 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4560,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1185 24),(R (R (R Z5420 u26 26) u90 90) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2181,Z6230,Z2181,Z2181⟩,⟨Z3094,(R Z7115 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z551 79),(R Z4809 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,(R (R Z5562 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u38 Z2362 38),Z6502,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3258 127),Z7268,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5104 u26 26) u90 90) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1819 34),Z5773,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2542 49),Z6671,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3596,(R (R Z7486 u116 116) u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u24 Z977 24),(R Z5267 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨(R u24 Z2875 24),Z6983,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3813,(R Z7782 u108 108),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,Z7799,(R u1 Z5 1)⟩,⟨(R u24 Z988 24),Z5275,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z2043 38),(R Z6095 u118 118),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7001,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u38 Z251 38),Z4580,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u24 Z1190 24),(R (R Z5426 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6260,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3119 u116 116),Z7121,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1495,(R (R Z5569 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2375,Z6520,Z2375,Z2375⟩,⟨Z3264,(R Z7276 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5114 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 Z1830 34),Z5778,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z6679 u108 108) u116 116),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3615,(R Z7609 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R (R Z7824 u108 108) u116 116),(R u65 Z30 65)⟩,⟨Z1064,Z5317,Z1064,Z1064⟩,⟨(R (R Z2082 u72 72) u102 102),Z6136,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2955 113),(R Z7019 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4685,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1256 u26 26),(R Z5463 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2247,(R Z6330 u108 108),Z2247,Z2247⟩,⟨(R u127 Z3166 127),(R Z7156 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4851 u72 72) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1534,(R Z5598 u96 96),Z1534,Z1534⟩,⟨Z2401,Z6588,Z2401,Z2401⟩,⟨(R u127 Z3298 127),(R Z7341 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5189,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z5843,Z1923,Z1923⟩,⟨(R u113 Z2636 113),(R Z6706 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3656,Z7663,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R Z7842 u118 118),(R u65 Z69 65)⟩,⟨(R u24 Z1088 24),(R Z5341 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2130,(R Z6162 u118 118),Z2130,Z2130⟩,⟨Z3005,(R Z7036 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z441 65),(R Z4771 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z5517 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2318,Z6426,Z2318,Z2318⟩,⟨Z3216,(R Z7172 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z706,(R Z4884 u72 72),Z706,Z706⟩,⟨(R u24 Z1617 24),(R Z5716 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2495,(R Z6619 u116 116),Z2495,Z2495⟩,⟨Z3452,(R Z7386 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z913,Z5216,Z913,Z913⟩,⟨(R u38 Z1948 38),Z6032,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2743 113),Z6902,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3721,(R Z7687 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R (R Z4396 u26 26) u90 90),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1130 24),Z5394,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u34 Z2150 34),Z6207,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3057 127),Z7067,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4792 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5539 u26 26) u90 90) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2350 38),Z6464,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3247 63),(R Z7233 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,(R (R Z5059 u26 26) u90 90),Z723,Z723⟩,⟨(R Z1788 u33 33),(R Z5751 u96 96),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2529 113),Z6651,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3525,Z7461,Z3525,Z3525⟩⟩,⟨⟨Z961,Z5243,Z961,Z961⟩,⟨Z2027,Z6067,Z2027,Z2027⟩,⟨(R u127 Z2840 127),(R Z6944 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3765,(R (R Z7725 u108 108) u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7806 u118 118),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),Z5294,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2047,Z6100,Z2047,Z2047⟩,⟨Z2912,(R Z7006 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z281,Z4638,Z281,Z281⟩,⟨(R u24 Z1194 24),(R (R Z5430 u26 26) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2214,(R Z6276 u108 108),Z2214,Z2214⟩,⟨(R (R Z3123 u108 108) u116 116),Z7127,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R (R Z4820 u26 26) u72 72) u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1500,(R (R Z5573 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2381,(R Z6528 u118 118),Z2381,Z2381⟩,⟨(R u63 Z3268 63),(R (R Z7284 u108 108) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5138 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),Z5784,(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6686 u108 108),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3619,(R (R Z7630 u116 116) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z3988 u72 72),(R Z7828 u118 118),Z35⟩,⟨Z1072,Z5323,Z1072,Z1072⟩,⟨(R Z2104 u33 33),Z6142,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2965,Z7023,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4700,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,Z5500,Z1274,Z1274⟩,⟨Z2254,(R Z6344 u118 118),Z2254,Z2254⟩,⟨Z3195,(R Z7160 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z671,(R (R Z4856 u72 72) u96 96),Z671,Z671⟩,⟨(R (R Z1547 u90 90) u96 96),Z5648,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6596 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7365 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5196,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5850,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2666,(R Z6712 u118 118),Z2666,Z2666⟩,⟨Z3683,(R Z7670 u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4240,(R (R (R Z7846 u108 108) u116 116) u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1092 24),(R Z5366 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2135,Z6168,Z2135,Z2135⟩,⟨(R Z3015 u90 90),Z7047,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4777 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R (R Z5522 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2328,(R Z6432 u108 108),Z2328,Z2328⟩,⟨(R Z3225 u118 118),Z7181,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z711,(R Z4888 u72 72),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5733 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2504,Z6627,Z2504,Z2504⟩,⟨Z3465,(R Z7393 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z922,(R (R Z5222 u26 26) u90 90),Z922,Z922⟩,⟨Z2002,Z6040,Z2002,Z2002⟩,⟨(R u38 Z2756 38),Z6910,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3729,(R Z7703 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4414 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),Z5404,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u34 Z2154 34),(R Z6214 u108 108),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3068,(R Z7080 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z530 15),(R Z4796 u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1452,(R (R Z5545 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2355,(R Z6474 u108 108),Z2355,Z2355⟩,⟨(R u127 Z3251 127),(R Z7243 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5069,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,Z5764,Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R Z6656 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,Z7470,Z3572,Z3572⟩⟩,⟨⟨Z967,Z5252,Z967,Z967⟩,⟨(R u38 Z2031 38),Z6075,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2849 127),Z6974,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3793,(R Z7731 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7810 u108 108) u118 118),(R u65 Z21 65)⟩,⟨Z1046,Z5299,Z1046,Z1046⟩,⟨Z2061,Z6108,Z2061,Z2061⟩,⟨(R u49 Z2929 49),(R Z7011 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4656,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1198 24),Z5451,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2236 u108 108),(R Z6288 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),Z7146,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1508,(R (R Z5579 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2390,Z6572,Z2390,Z2390⟩,⟨(R u63 Z3272 63),(R (R Z7290 u116 116) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z5146 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1879 38),Z5823,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2597 49),(R Z6691 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,(R Z7641 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4018 u72 72),(R Z7832 u118 118),(R u1 Z43 1)⟩,⟨(R u24 Z1077 24),(R (R Z5328 u26 26) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2109 u33 33),(R Z6150 u108 108),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2989 u26 26),(R Z7027 u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z375 u4 4),Z4716,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1283 u90 90),Z5506,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2264 u12 12),Z6406,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3200,(R (R Z7164 u108 108) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z691,(R Z4863 u72 72),Z691,Z691⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5658 u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6603,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R Z7375 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z886 u26 26),Z5202,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1934 38),Z5857,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2671,Z6890,Z2671,Z2671⟩,⟨Z3699,Z7677,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4272 u96 96),(R (R Z7852 u116 116) u118 118),(R u65 Z127 65)⟩,⟨Z1110,(R Z5370 u96 96),Z1110,Z1110⟩,⟨Z2140,Z6184,Z2140,Z2140⟩,⟨(R u63 Z3024 63),Z7053,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4782 u72 72),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1394,(R (R Z5530 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2339,(R Z6442 u118 118),Z2339,Z2339⟩,⟨(R Z3229 u118 118),(R Z7186 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z715,(R Z4894 u72 72),Z715,Z715⟩,⟨(R u38 (R u34 Z1725 34) 38),(R Z5739 u96 96),(R u38 (R u34 Z1725 34) 38),(R u38 (R u34 Z1725 34) 38)⟩,⟨(R u49 Z2514 49),(R Z6635 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,Z7423,Z3491,Z3491⟩⟩,⟨⟨Z940,(R (R Z5228 u26 26) u90 90),Z940,Z940⟩,⟨Z2009,Z6050,Z2009,Z2009⟩,⟨(R u38 Z2769 38),Z6920,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3756,(R Z7710 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4502,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z5417,Z1181,Z1181⟩,⟨Z2168,(R Z6222 u116 116),Z2168,Z2168⟩,⟨Z3087,Z7112,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4802 u72 72) u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R (R Z5550 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u38 Z2359 38),(R Z6488 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3255 127),(R Z7262 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5098,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,Z5770,Z1815,Z1815⟩,⟨(R u113 Z2538 113),(R Z6666 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,(R (R Z7480 u108 108) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z972,(R Z5264 u96 96),Z972,Z972⟩,⟨Z2035,(R Z6083 u108 108),Z2035,Z2035⟩,⟨(R u24 Z2869 24),(R Z6979 u116 116),(R u24 Z2869 24),(R u24 Z2869 24)⟩,⟨Z3800,(R Z7774 u118 118),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7817 u118 118),(R u65 Z25 65)⟩,⟨Z1053,Z5308,Z1053,Z1053⟩,⟨(R (R Z2078 u72 72) u102 102),Z6123,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u113 Z2946 113),Z7015,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4672,Z300,Z300⟩,⟨(R u24 Z1202 24),(R Z5459 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2241,Z6308,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7150 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4831 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1515,(R (R Z5583 u26 26) u90 90),Z1515,Z1515⟩,⟨Z2397,(R Z6582 u108 108),Z2397,Z2397⟩,⟨(R u127 Z3292 127),Z7335,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z788 79),Z5168,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),Z5835,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),Z6700,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,(R Z7655 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4038 u72 72),(R Z7836 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1083,(R (R Z5336 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2116,Z6155,Z2116,Z2116⟩,⟨Z2994,(R Z7031 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5511 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2300,Z6418,Z2300,Z2300⟩,⟨Z3209,(R Z7168 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z702,(R Z4867 u72 72),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5711 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2477,(R Z6612 u108 108),Z2477,Z2477⟩,⟨Z3415,(R Z7380 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z902,(R (R Z5208 u26 26) u90 90),Z902,Z902⟩,⟨(R u38 Z1938 38),Z5870,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2707 49),(R Z6898 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3710,(R Z7681 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R (R (R Z4378 u26 26) u90 90) u96 96),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5376,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2146,Z6200,Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z7061,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4786 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1412,(R (R (R Z5535 u26 26) u90 90) u96 96),Z1412,Z1412⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z7199 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,(R Z4899 u72 72),Z719,Z719⟩,⟨Z1773,(R Z5747 u96 96),Z1773,Z1773⟩,⟨(R u113 Z2525 113),(R Z6642 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩,⟨⟨Z950,(R (R Z5232 u26 26) u90 90),Z950,Z950⟩,⟨Z2016,Z6056,Z2016,Z2016⟩,⟨(R u63 Z2814 63),(R Z6929 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,Z7717,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4564,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1186 24),(R (R Z5421 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6232,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3096,(R Z7116 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z555 79),(R Z4810 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R (R Z5563 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u38 Z2363 38),Z6507,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3259 127),(R Z7269 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5105 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z1820 34),Z5774,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2543 49),Z6672,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3601,(R Z7488 u118 118),Z3601,Z3601⟩⟩,⟨⟨Z979,Z5270,Z979,Z979⟩,⟨Z2039,(R Z6090 u116 116),Z2039,Z2039⟩,⟨(R u24 Z2878 24),Z6984,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3823,(R Z7787 u108 108),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,(R Z7800 u116 116),(R u1 Z6 1)⟩,⟨Z998,Z5276,Z998,Z998⟩,⟨(R u38 Z2044 38),(R Z6096 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7002,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z261,Z4588,Z261,Z261⟩,⟨(R u24 Z1191 24),(R (R Z5427 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R Z7123 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R (R Z4816 u26 26) u72 72) u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1496,(R (R Z5570 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2377,(R Z6522 u116 116),Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z7278 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5116 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 Z1832 34),Z5779,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2548 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3616,(R Z7615 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R (R Z7825 u108 108) u118 118),(R u65 Z31 65)⟩,⟨Z1065,Z5319,Z1065,Z1065⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z7020 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4688,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),Z5491,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2248,Z6336,Z2248,Z2248⟩,⟨Z3175,Z7157,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4852 u72 72) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1535,(R Z5604 u96 96),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6591 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u96 96),Z7342,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5193,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z5847,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R Z2645 u116 116),(R Z6707 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3672,(R Z7664 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4172,(R (R Z7843 u108 108) u116 116),Z88⟩,⟨(R u24 Z1089 24),Z5342,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2131,(R Z6163 u118 118),Z2131,Z2131⟩,⟨Z3012,Z7037,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4773 u72 72) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z5518 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2319,Z6428,Z2319,Z2319⟩,⟨Z3219,Z7176,Z3219,Z3219⟩⟩,⟨⟨Z707,(R Z4885 u72 72),Z707,Z707⟩,⟨(R u24 Z1620 24),(R Z5725 u96 96),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2501 u108 108),(R Z6620 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3456,(R (R Z7389 u108 108) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z914 u90 90),Z5218,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1977,Z6034,Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6905,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3724,Z7698,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R (R Z4400 u26 26) u90 90),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1167,Z5399,Z1167,Z1167⟩,⟨(R u34 Z2151 34),Z6208,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3061 127),Z7071,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4793 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1440 76),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2351,Z6467,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R Z7235 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5060,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u33 33),(R Z5752 u96 96),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2530 113),Z6652,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3547,(R Z7465 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z964,Z5244,Z964,Z964⟩,⟨Z2028,Z6068,Z2028,Z2028⟩,⟨(R u127 Z2841 127),(R Z6968 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3771,(R Z7726 u108 108),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3861,Z7807,(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5295,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2048,Z6102,Z2048,Z2048⟩,⟨(R u49 Z2920 49),(R Z7007 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z290,Z4640,Z290,Z290⟩,⟨(R u24 Z1195 24),Z5440,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨Z3124,Z7137,Z3124,Z3124⟩⟩,⟨⟨Z618,(R (R (R Z4821 u26 26) u72 72) u90 90),Z618,Z618⟩,⟨Z1502,(R (R Z5574 u26 26) u90 90),Z1502,Z1502⟩,⟨Z2384,Z6530,Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R (R Z7285 u108 108) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5142 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5786,Z1871,Z1871⟩,⟨(R u113 Z2576 113),(R Z6687 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3620,Z7635,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3994 u26 26) u72 72) u90 90),Z7829,(R u1 Z40 1)⟩,⟨Z1074,Z5324,Z1074,Z1074⟩,⟨(R Z2105 u33 33),Z6143,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2968,(R Z7024 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z346 79),Z4704,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,Z5502,Z1277,Z1277⟩,⟨Z2256,Z6346,Z2256,Z2256⟩,⟨Z3196,(R Z7161 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z688,(R (R Z4857 u72 72) u96 96),Z688,Z688⟩,⟨(R (R Z1548 u90 90) u96 96),Z5650,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6598,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R Z7367 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5197 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5852,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2667,Z6884,Z2667,Z2667⟩,⟨Z3684,(R Z7671 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4242,(R (R Z7847 u108 108) u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1094,(R Z5367 u96 96),Z1094,Z1094⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R Z7048 u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4778 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5525 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2329,Z6434,Z2329,Z2329⟩,⟨Z3226,Z7182,Z3226,Z3226⟩⟩,⟨⟨Z712,(R Z4889 u72 72),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5734 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2505 u108 108),Z6631,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3467,(R (R Z7395 u116 116) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z934,(R (R Z5223 u26 26) u90 90),Z934,Z934⟩,⟨Z2004,Z6042,Z2004,Z2004⟩,⟨(R u38 Z2761 38),(R Z6912 u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3733,Z7704,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4416 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),Z5406,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R Z6216 u108 108),Z2155,Z2155⟩,⟨Z3071,Z7081,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R Z4797 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,(R (R Z5547 u26 26) u90 90),Z1465,Z1465⟩,⟨(R u38 Z2356 38),(R Z6476 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3252 127),(R Z7245 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5071,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,Z5765,Z1812,Z1812⟩,⟨(R u113 Z2534 113),Z6660,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3574,(R Z7471 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z969,(R Z5258 u96 96),Z969,Z969⟩,⟨(R u38 Z2032 38),Z6079,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2850 127),Z6975,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3794,(R Z7732 u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7812 u116 116),(R u65 Z22 65)⟩,⟨Z1048,Z5300,Z1048,Z1048⟩,⟨Z2062,Z6110,Z2062,Z2062⟩,⟨(R u49 Z2932 49),Z7012,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4660,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1199 24),(R Z5454 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2237 u108 108),Z6292,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7147 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R (R Z5580 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2393,Z6576,Z2393,Z2393⟩,⟨(R u63 Z3273 63),(R Z7291 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),Z5151,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z5824,Z1911,Z1911⟩,⟨(R u49 Z2598 49),(R Z6695 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,Z7642,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4024 u72 72),(R Z7833 u108 108),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 Z1078 24),(R (R (R Z5329 u26 26) u90 90) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2110,(R Z6151 u108 108),Z2110,Z2110⟩,⟨(R Z2990 u26 26),(R (R Z7028 u108 108) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z406,Z4720,Z406,Z406⟩,⟨(R Z1285 u90 90),Z5507,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2266 u12 12),Z6408,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3201,(R (R Z7165 u108 108) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z694,(R Z4864 u72 72),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5661 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,Z6604,Z2454,Z2454⟩,⟨Z3397,Z7377,Z3397,Z3397⟩⟩,⟨⟨Z887,Z5204,Z887,Z887⟩,⟨(R u38 (R u34 Z1935 34) 38),Z5858,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨Z2673,Z6893,Z2673,Z2673⟩,⟨Z3703,(R Z7678 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4302,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1119,(R Z5371 u96 96),Z1119,Z1119⟩,⟨(R u34 Z2141 34),Z6186,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3025 63),Z7056,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4783 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1399,(R (R Z5531 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2342,(R Z6443 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3232 63),Z7191,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,(R Z4895 u72 72),Z716,Z716⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5740 u96 96),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2515 49),(R Z6636 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,Z7427,Z3493,Z3493⟩⟩,⟨⟨Z941,(R (R Z5229 u26 26) u90 90),Z941,Z941⟩,⟨Z2010,Z6051,Z2010,Z2010⟩,⟨(R u38 Z2773 38),Z6923,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3758,(R Z7713 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4538 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1183 24),(R (R Z5418 u26 26) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2169,(R Z6226 u118 118),Z2169,Z2169⟩,⟨Z3091,(R Z7113 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4803 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,(R (R Z5560 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2360,Z6490,Z2360,Z2360⟩,⟨(R u127 Z3256 127),Z7265,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5102 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5771,Z1817,Z1817⟩,⟨(R u113 Z2540 113),(R Z6667 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,(R (R Z7481 u108 108) u118 118),Z3591,Z3591⟩⟩,⟨⟨Z974,(R Z5265 u96 96),Z974,Z974⟩,⟨Z2036,(R Z6084 u108 108),Z2036,Z2036⟩,⟨Z2871,(R Z6980 u118 118),Z2871,Z2871⟩,⟨Z3810,(R Z7777 u108 108),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7820 u116 116),(R u65 Z27 65)⟩,⟨Z1057,Z5310,Z1057,Z1057⟩,⟨(R (R Z2079 u72 72) u102 102),Z6126,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u113 Z2947 113),Z7016,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4680,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u24 Z1205 24),(R Z5460 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2243,Z6314,Z2243,Z2243⟩,⟨(R u127 Z3163 127),Z7151,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4835 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R (R Z5584 u26 26) u90 90),Z1516,Z1516⟩,⟨(R Z2398 u102 102),(R Z6583 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3293 127),Z7336,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5179,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1919 u102 102),Z5839,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3644,(R Z7657 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4048 u72 72),Z7839,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1085,(R (R Z5337 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2121,Z6156,Z2121,Z2121⟩,⟨Z2997,(R Z7032 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),(R Z4768 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5514 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2303,Z6422,Z2303,Z2303⟩,⟨Z3210,Z7169,Z3210,Z3210⟩⟩,⟨⟨Z703,(R Z4879 u72 72),Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5713 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,Z6615,Z2478,Z2478⟩,⟨Z3417,(R Z7381 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z903,(R Z5211 u96 96),Z903,Z903⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5872,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u49 Z2719 49),(R Z6899 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3716,(R Z7683 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R (R (R Z4380 u26 26) u90 90) u96 96),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5378,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u34 Z2147 34),Z6202,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3050 127),(R Z7063 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4788 u72 72) u96 96),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R (R Z5536 u26 26) u90 90) u96 96),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2347,Z6450,Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z7200 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z720,(R Z4901 u72 72),Z720,Z720⟩,⟨Z1774,(R Z5748 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2526 113),(R Z6643 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,(R Z7441 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z951,(R (R Z5233 u26 26) u90 90),Z951,Z951⟩,⟨Z2022,Z6058,Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R Z6930 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3762,(R Z7720 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4568,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1187 24),(R (R Z5423 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6244,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3101,Z7117,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),(R Z4811 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5564 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2364,Z6510,Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z7270 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5108 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u34 Z1821 34),Z5775,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6674 u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3602,(R Z7573 u108 108),Z3602,Z3602⟩⟩,⟨⟨(R u24 Z981 24),Z5271,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2040,(R Z6091 u116 116),Z2040,Z2040⟩,⟨Z2880,(R Z6987 u108 108),Z2880,Z2880⟩,⟨Z3827,(R (R Z7788 u108 108) u116 116),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27698 ok27698)
