import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s35370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 134155384815676) (lf 57349)) (node (lf 1564833) (lf 10939433024) (lf 8560172037099036901396) (lf 1564833)) (node (lf 565315) (lf 8265105201110486532124) (lf 9003056054142271029322) (lf 565315)) (node (lf 7047274535) (lf 9298239996915272777818) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740061028098481635332) (lf 3162451) (lf 14966161488) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 774698303698042896) (lf 1044925280752042020) (lf 2751782921)) (node (lf 6241689613) (lf 1008923970718318632) (lf 6241689613) (lf 6241689613)) (node (lf 62129856946281) (lf 860278797688422412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 720655664502898824) (lf 3408255) (lf 7231925392399170682888) (lf 720655664502898824)) (node (lf 4362461229) (lf 7895909108658213191704) (lf 7748515314347014651954) (lf 4362461229)) (node (lf 12618104422856248573974) (lf 8855446056262632734764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122617) (lf 860285396368900132) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10268893333) (lf 13086916648) (lf 828739304498331660) (lf 10268893333)) (node (lf 135802102669479) (lf 9298122867041077215256) (lf 990900775847247932) (lf 135802102669479)) (node (lf 1135030266232520860) (lf 9298239979323086733370) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 122606955888682) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1204363) (lf 3162419) (lf 1044942878508122180) (lf 1204363)) (node (lf 6509830173) (lf 1008919577168183374) (lf 1098959680724140052) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 94563637493800) (lf 1099005860212736104) (lf 12027736546106338197510)) (node (lf 62129454243881) (lf 127556167467103) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033517067) (lf 3539291) (lf 1044957723861254236) (lf 5033517067)) (node (lf 32438747504683) (lf 9150359758868735950864) (lf 882796791798988838) (lf 32438747504683)) (node (lf 999912930287337614) (lf 927836086473179180) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 105012756348940) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 1098953083654209544) (lf 14161191059)) (node (lf 7583834153) (lf 6862963498122637312024) (lf 990889780731052082) (lf 7583834153)) (node (lf 136354475983000) (lf 131948912050222) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712016057) (lf 945860936114782244) (lf 16712016057) (lf 16712016057))) (node (node (lf 3959644179) (lf 927848737165393964) (lf 8117477196528920117260) (lf 3959644179)) (node (lf 66524279021593) (lf 981870486713860124) (lf 1098999263142838332) (lf 66524279021593)) (node (lf 12987084341976450695200) (lf 1008923970718318656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 122607492530226) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 1044943972181205062) (lf 4630814725)) (node (lf 352291) (lf 1008923977362178134) (lf 7453286336677250744356) (lf 352291)) (node (lf 15637979273) (lf 837769590141796392) (lf 15637979273) (lf 15637979273)) (node (lf 8255283307) (lf 105012487749640) (lf 8255283307) (lf 8255283307))) (node (node (lf 95117487743115) (lf 3211625) (lf 6051162634893771505672) (lf 95117487743115)) (node (lf 3020251149) (lf 927820693310537744) (lf 7231925411090868355114) (lf 3020251149)) (node (lf 63227757764691) (lf 9297978762848117375020) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159701) (lf 860278798225293332) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182981046451145187332) (lf 981891931351760920) (lf 9002956938666584981512) (lf 10182981046451145187332)) (node (lf 16308920467) (lf 819738700702728216) (lf 882806687403638840) (lf 16308920467)) (node (lf 9224371956933029675210) (lf 1135026961187029038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 105014501015590) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 13086916654) (lf 6789149498030877360148) (lf 51131384569877)) (node (lf 138001260044443) (lf 837755296490569756) (lf 945863679390908484) (lf 138001260044443)) (node (lf 1925351) (lf 1080977167783460942) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 909832140437930040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 1044946171204460618) (lf 4765048839)) (node (lf 30239724216359) (lf 684626310882066448) (lf 882795692287361060) (lf 30239724216359)) (node (lf 6241787979) (lf 113254932676648) (lf 6241787979) (lf 6241787979)) (node (lf 1957999) (lf 1004423672310235144) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3375481) (lf 6125057697579801018376) (lf 3154239495)) (node (lf 59927477723149) (lf 1134986279256752144) (lf 945849385739747370) (lf 59927477723149)) (node (lf 51132995625029) (lf 927836086876094508) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 81370236452884) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 7231871351402665394188) (lf 12282159251)) (node (lf 134152768077988) (lf 1134990677303099416) (lf 945857084065988664) (lf 134152768077988)) (node (lf 6510321749) (lf 8265105215404137693238) (lf 6510321749) (lf 6510321749)) (node (lf 140754468946164) (lf 105014501408806) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 990879889489084564) (lf 1008906383028650038) (lf 7748461254658811691028) (lf 990879889489084564)) (node (lf 11658630518499585654812) (lf 9150422815860589019164) (lf 945864778902536262) (lf 11658630518499585654812)) (node (lf 7315693637) (lf 1080987063388209236) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 107758515421244) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 909834881834975295) (lf 155659)) (node (lf 1564827) (lf 117660831105088) (lf 891794097328144404) (lf 1564827)) (node (lf 1614019) (lf 8265123215508996046876) (lf 115455969345616) (lf 1614019)) (node (lf 16040927463) (lf 105012756471820) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907719) (lf 3342675) (lf 990907379560972370) (lf 9731907719)) (node (lf 57727112241161) (lf 927820693310341136) (lf 801732000385220646) (lf 57727112241161)) (node (lf 12249124504285399777292) (lf 1008926169741606952) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7584194665) (lf 1004400582834143244) (lf 7584194665) (lf 7584194665))) (node (node (lf 87970662170760) (lf 13086752803) (lf 8117369107938839773192) (lf 87970662170760)) (node (lf 3154452497) (lf 83565971046424) (lf 9002893911361545863218) (lf 3154452497)) (node (lf 16577650887) (lf 9298276000423524368428) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 105014366797860) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780629) (lf 131954482479144) (lf 945832893065166860) (lf 10805780629)) (node (lf 9076653869361651826838) (lf 8855446045267516456984) (lf 111056043720764) (lf 9076653869361651826838)) (node (lf 1826911) (lf 981897974504865856) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 97860763222066) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3309875) (lf 107764958199876) (lf 1597587)) (node (lf 6509830161) (lf 1135020368882270286) (lf 990873289130475540) (lf 6509830161)) (node (lf 13893165191) (lf 1080958476085461032) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040680) (lf 860268901815189512) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 3440993) (lf 1098999268176199772) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 927820693310390288) (lf 9002893904764476096550) (lf 90068884532267570048622626)) (node (lf 6510223439) (lf 1008900880973807660) (lf 6510223439) (lf 6510223439)) (node (lf 8255332403) (lf 1004418175020449804) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 8117450172732132589576) (lf 14161240211)) (node (lf 11216124835160998084624) (lf 7895981166252251250712) (lf 945853785531105330) (lf 11216124835160998084624)) (node (lf 104575551798932480008470554) (lf 963883575726948398) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 1044925280483532836) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 981891932693938220) (lf 945832893065330700) (lf 12550643867)) (node (lf 16711622839) (lf 1134992876326158364) (lf 7453376426261984362564) (lf 16711622839)) (node (lf 15101304993) (lf 1008926169741606976) (lf 15101304993) (lf 15101304993)) (node (lf 8657969217) (lf 97863783145522) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 1098987173548294214) (lf 13221568645)) (node (lf 1400995) (lf 1008926176385433690) (lf 7231952429390097743908) (lf 1400995)) (node (lf 6107553867) (lf 963870381587218472) (lf 6107553867) (lf 6107553867)) (node (lf 16040943819) (lf 882780300131205128) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 3244397) (lf 7453115184498247565320) (lf 95118293082253)) (node (lf 33538124898317) (lf 1080943082922835984) (lf 93463857561642) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 7896044227642150830124) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329300565) (lf 860288693830090772) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 86321931657349) (lf 1135014318682636312) (lf 1098953083654602760) (lf 86321931657349)) (node (lf 8929061901273685835922) (lf 9297978751853001097240) (lf 882806689282687032) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 1117024657037197358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 891817740720455718) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 123158389325870) (lf 7453250299084138692628) (lf 85837127663781805736280076)) (node (lf 1126004372998013082) (lf 1008892084880785436) (lf 1098986069003206724) (lf 1126004372998013082)) (node (lf 1990891) (lf 9298122896727891165262) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 945860937456959544) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 122609103372362) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 7600743184681767469072) (lf 9002893903664964468772) (lf 88859811120682653817520134)) (node (lf 7315480645) (lf 123151745286184) (lf 7315480645) (lf 7315480645)) (node (lf 7584210991) (lf 74774039224328) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3506553) (lf 8560027915313891016712) (lf 9731956871)) (node (lf 95119165653132) (lf 9150548910053085855760) (lf 1098971775352045610) (lf 95119165653132)) (node (lf 46734814781461) (lf 963864884029325356) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 990873288258060308) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 1080971123422527516) (lf 765688906493804556) (lf 14429905047)) (node (lf 1499191) (lf 8265069170114444247064) (lf 9003002001051137835064) (lf 1499191)) (node (lf 6510321693) (lf 927843783054721082) (lf 6510321693) (lf 6510321693)) (node (lf 140754468896988) (lf 860285396771553322) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 270363) (lf 1135014320695902262) (lf 9002839851673342902292) (lf 270363)) (node (lf 11658900736126696652828) (lf 1008892084880932892) (lf 1098987168514834502) (lf 11658900736126696652828)) (node (lf 6778560549) (lf 8265123247394833252438) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 12818448444) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 107764957970500) (lf 1138821)) (node (lf 1826967) (lf 131954482479168) (lf 8117477200926966628372) (lf 1826967)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1098999263142838352) (lf 1613893)) (node (lf 16040911047) (lf 105014769737770) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268844169) (lf 3424599) (lf 1044957723190165586) (lf 10268844169)) (node (lf 31338833158153) (lf 1080943082922639376) (lf 7305739406784581795878) (lf 31338833158153)) (node (lf 44535523106831) (lf 1117015860944044072) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663541480) (lf 882810539720867852) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422724115) (lf 107212047712272) (lf 7231952413996934955016) (lf 3422724115)) (node (lf 7583686673) (lf 927825091356852248) (lf 8117459203021131530290) (lf 7583686673)) (node (lf 1843415) (lf 1080966172666970158) (lf 1843415) (lf 1843415)) (node (lf 136905775456441) (lf 1004410480049553444) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715631349897) (lf 107213926809644) (lf 882782498147827724) (lf 101715631349897)) (node (lf 35737953558553) (lf 774704900767809564) (lf 111057922768956) (lf 35737953558553)) (node (lf 778319) (lf 1135020364117164096) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 882803389875388466) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1098986069003329604) (lf 1409359877)) (node (lf 15100813469) (lf 123156241842260) (lf 1098959680724369428) (lf 15100813469)) (node (lf 1630405) (lf 102258474074152) (lf 1630405) (lf 1630405)) (node (lf 16175145191) (lf 1004392885984198664) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624369291) (lf 3539297) (lf 127558314983528) (lf 13624369291)) (node (lf 129205167038635) (lf 1080943082922688528) (lf 909818391442309158) (lf 129205167038635)) (node (lf 53331750412305) (lf 6863008545114027376684) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 1044957718492545036) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 107212584632344) (lf 8560199052099731406856) (lf 15944596496403)) (node (lf 11289668611578869858322) (lf 9150359763266782461976) (lf 9003056040948131495986) (lf 11289668611578869858322)) (node (lf 121510733439179) (lf 119852807913518) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 1098983323445657636) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 1135001672419401772) (lf 1098955282677628940) (lf 12550627467)) (node (lf 33539064487963) (lf 774704902110019612) (lf 891820485607211076) (lf 33539064487963)) (node (lf 942183) (lf 1117015860944044096) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 1098983324385181746) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 111057050402890) (lf 11074183301)) (node (lf 10773348923201055662114) (lf 1080987066810892384) (lf 828752498637864996) (lf 10773348923201055662114)) (node (lf 129207314800843) (lf 1135007169977434152) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1004411577682149384) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907479523466) (lf 3285391) (lf 6051198663690790535176) (lf 774704907479523466)) (node (lf 3020201997) (lf 7896134284241535614992) (lf 7453367404769078444074) (lf 3020201997)) (node (lf 133605361377491) (lf 927836086473326636) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 882786897200971796) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 702645114753925252) (lf 89620667023388) (lf 666609716033650700) (lf 702645114753925252)) (node (lf 12013838485) (lf 9297996766251510611992) (lf 8560199078488010473528) (lf 12013838485)) (node (lf 68725987057755) (lf 1008906378532094006) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 105014501179430) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 138549404860462) (lf 7231925398996240449556) (lf 121506572230805)) (node (lf 68723839311931) (lf 819740898383806492) (lf 9002956971651933814852) (lf 68723839311931)) (node (lf 1990819) (lf 9298167932724164952142) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 1044940129259290680) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 115455096930384) (lf 13355901063)) (node (lf 126455045701766) (lf 9150269686876188377104) (lf 909817291930681380) (lf 126455045701766)) (node (lf 7315480589) (lf 1008919572671741992) (lf 7315480589) (lf 7315480589)) (node (lf 110620845065368920025317422) (lf 1098953083654496264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927820697673220230) (lf 3375485) (lf 7453232278088559411208) (lf 927820697673220230)) (node (lf 3154468879) (lf 8855446040869469945872) (lf 882803388063383602) (lf 3154468879)) (node (lf 64327672045589) (lf 1116987273641623596) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 105013293449236) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 107213926793256) (lf 7231925394598193938444) (lf 18143619751945)) (node (lf 65424633258023) (lf 963853888913047576) (lf 909834881834975292) (lf 65424633258023)) (node (lf 68725718556701) (lf 1080966172667019322) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 882798991828877354) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 107214866645050) (lf 990873288056471572) (lf 221207)) (node (lf 516151) (lf 7896134290838605381660) (lf 111057922818122) (lf 516151)) (node (lf 16443547845) (lf 8855446079352376918102) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 122610311200828) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 945863680263340100) (lf 1138823)) (node (lf 1318945) (lf 113255335444515) (lf 945837291111841812) (lf 1318945)) (node (lf 125357547602052) (lf 819749693805658152) (lf 990907373990936658) (lf 125357547602052)) (node (lf 15503777959) (lf 122608834625599) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3391835) (lf 1098993770618060882) (lf 5033271307)) (node (lf 7046897705) (lf 774698305040252944) (lf 828753598149492774) (lf 7046897705)) (node (lf 113813078204559) (lf 1135043453861691432) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181843688) (lf 1004411577950584844) (lf 17181843688) (lf 17181843688))) (node (node (lf 5570453523) (lf 927848735286345744) (lf 74772159889416) (lf 5570453523)) (node (lf 4362444817) (lf 1116976278524985368) (lf 8560199075189475590194) (lf 4362444817)) (node (lf 1761433) (lf 5637668910) (lf 1761433) (lf 1761433)) (node (lf 136905641238713) (lf 1004413778584485924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 878304193461829676) (lf 882782500026875916) (lf 1269787)) (node (lf 66524279136281) (lf 85766202261532) (lf 7248412732) (lf 66524279136281)) (node (lf 1827023) (lf 131948912214080) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 909832140035276850) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 108858027147334) (lf 2483134469)) (node (lf 1008894837687255184) (lf 138551552344148) (lf 8560036937906308562980) (lf 1008894837687255184)) (node (lf 1630345) (lf 123151745138728) (lf 1630345) (lf 1630345)) (node (lf 16712081641) (lf 860285394489851912) (lf 16712081641) (lf 16712081641))) (node (node (lf 1946296333) (lf 3260771) (lf 134153237332076) (lf 1946296333)) (node (lf 1053944578863022218) (lf 837748699823554576) (lf 1098969576328790054) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 8043600165833586163756) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 1098983321835044876) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980732527781374738436) (lf 927848735823216664) (lf 990866690986868744) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 1080947480969199640) (lf 990893079265771576) (lf 12282388627)) (node (lf 121510733373595) (lf 1008923970718318638) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 860285396503117862) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025429) (lf 107214866432046) (lf 1098955282677858316) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 8043555121041219354652) (lf 8117477227315245695044) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 1135043453861691456) (lf 1925349) (lf 1925349)) (node (lf 1157563659344281824) (lf 882806688410271800) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1004418179181199434) (lf 1006706695)) (node (lf 11611185285) (lf 1135030264486920288) (lf 990882084149493796) (lf 11611185285)) (node (lf 1053955576127045770) (lf 1008908577555300392) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 122604673957896) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154255887) (lf 3277173) (lf 666607517010395144) (lf 3154255887)) (node (lf 7315234829) (lf 9150512881256066826256) (lf 8560172049193664806954) (lf 7315234829)) (node (lf 981902380672499858) (lf 1008900880973955116) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114405) (lf 909832138022010900) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 89620667170844) (lf 6272631652368769122316) (lf 5838921751)) (node (lf 16443187365) (lf 981868287690801176) (lf 1044936275599687736) (lf 16443187365)) (node (lf 51133398294557) (lf 927841584434233398) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 990896932522786854) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682637) (lf 927848737836482614) (lf 9002812830075578630164) (lf 121506840682637)) (node (lf 35738221912093) (lf 837755296893321244) (lf 1044942872938086468) (lf 35738221912093)) (node (lf 7852597349) (lf 1117010363385823316) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 1098983324787834936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 127556167467088) (lf 22541666230281)) (node (lf 31338833174565) (lf 702640712344371216) (lf 90167201890340) (lf 31338833174565)) (node (lf 7315628113) (lf 123151745450024) (lf 7315628113) (lf 7315628113)) (node (lf 16040943823) (lf 1004384090159480844) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 3506557) (lf 7231889363602151653384) (lf 5435957261)) (node (lf 61026049810471) (lf 9298239956233342550032) (lf 1098976173398392882) (lf 61026049810471)) (node (lf 1761367) (lf 9150548925446248644652) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1099000914557960212) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 107214866432040) (lf 7231952416195958210572) (lf 10330428900450345598996)) (node (lf 101717107957927) (lf 8043744270026546003992) (lf 1044942872669356092) (lf 101717107957927)) (node (lf 139103053766813) (lf 1008908577555513402) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 990896932791222314) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 1008913531397734458) (lf 7453367392674450538516) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 981870486714220572) (lf 9002956974950468698186) (lf 4362575929)) (node (lf 1892455) (lf 9298276023513268551766) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 12818677820) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 891820491177246788) (lf 90117)) (node (lf 1826977) (lf 5637693504) (lf 882786898073387028) (lf 1826977)) (node (lf 581699) (lf 8855401011470265925660) (lf 1098989367538319434) (lf 581699)) (node (lf 7449927751) (lf 9150666047623862812768) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740061028098951421958) (lf 3195219) (lf 134153237332048) (lf 9740061028098951421958)) (node (lf 7046766631) (lf 79167924535312) (lf 1098968476817391652) (lf 7046766631)) (node (lf 7315431437) (lf 1080981565829988392) (lf 7315431437) (lf 7315431437)) (node (lf 62129856946257) (lf 1004393985764278284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 720655664502898824) (lf 3441023) (lf 7453286321284087955464) (lf 720655664502898824)) (node (lf 3154485265) (lf 8264843990133075312664) (lf 8117450195821876772914) (lf 3154485265)) (node (lf 14430134471) (lf 9150593961442522431532) (lf 14430134471) (lf 14430134471)) (node (lf 66528306077753) (lf 1004400584444756004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462601) (lf 117660831105064) (lf 882782497342455820) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 8265123213309972791320) (lf 1044943972181000252) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 9298276008120105762874) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 1098983323848310826) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3195187) (lf 1044942872669577284) (lf 1335435)) (node (lf 2214797329) (lf 1008919579315667022) (lf 8117513229723985657876) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 963864884028997672) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500754985) (lf 12818677855) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 3318163) (lf 120959097733212) (lf 9597722763)) (node (lf 32438747488267) (lf 819734300642885648) (lf 8117450189224807006246) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 94563637510188) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 76972189941772) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 7453367386077380771848) (lf 12013723795)) (node (lf 7583637521) (lf 774702703086764056) (lf 1044932977064804402) (lf 7583637521)) (node (lf 1794139) (lf 136347495432238) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 1004418176631062564) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 94568939421740) (lf 8560199054298754662412) (lf 6107389979)) (node (lf 11511056563710617518104) (lf 1008892084880736284) (lf 127550597431356) (lf 11511056563710617518104)) (node (lf 106390194929471084095471648) (lf 1080981565829988416) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 945860937054306354) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9463472261) (lf 3244349) (lf 108864469827654) (lf 9463472261)) (node (lf 417827) (lf 1080981571400237142) (lf 801730898994544676) (lf 417827)) (node (lf 1908873) (lf 100059853537320) (lf 1908873) (lf 1908873)) (node (lf 7315742795) (lf 74773166522376) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049483) (lf 3309929) (lf 6567671468958578475016) (lf 95118293049483)) (node (lf 7315234859) (lf 79170474868752) (lf 801734199408476202) (lf 7315234859)) (node (lf 63228026216531) (lf 837764092986343468) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867109) (lf 1004393986301149204) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86321931657363) (lf 1008895936929988632) (lf 8560280116893024223240) (lf 86321931657363)) (node (lf 102816619585683) (lf 8264961083723387158552) (lf 7748515317645549535288) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 1080987063388209198) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 882810541465698342) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569869) (lf 117660831105070) (lf 747678909252026388) (lf 51131384569869)) (node (lf 855786745484361882) (lf 85766202310684) (lf 990899676335702084) (lf 855786745484361882)) (node (lf 1990887) (lf 8043744299713359953998) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 105015709139000) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 1044957722653294666) (lf 9597689991)) (node (lf 30239724199943) (lf 6346364587667236257808) (lf 8117450188125295378468) (lf 30239724199943)) (node (lf 7315529803) (lf 5637668904) (lf 7315529803) (lf 7315529803)) (node (lf 7584211051) (lf 1044940126038065160) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 3408249) (lf 6789140484234552836104) (lf 5301723143)) (node (lf 95119232770189) (lf 8043744265628499492880) (lf 990885382684540970) (lf 95119232770189)) (node (lf 64327672045651) (lf 8265069181109560524844) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 122605479264276) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 981891931620196380) (lf 747674509326467084) (lf 14429642899)) (node (lf 134152768077972) (lf 927825091759816728) (lf 9002956965054864048184) (lf 134152768077972)) (node (lf 68725987057749) (lf 8855401025763917086774) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 122606687453222) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 1008913531129298998) (lf 8117396136133673811988) (lf 990879889489084556)) (node (lf 11658900736126696767532) (lf 927827290380304412) (lf 990900775847329862) (lf 11658900736126696767532)) (node (lf 7315693605) (lf 1117015860944044116) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 122608700391484) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 909834889686761540) (lf 548875)) (node (lf 1826971) (lf 119857706909760) (lf 9002902902068126203924) (lf 1826971)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1098993765584617552) (lf 1630403)) (node (lf 16577798375) (lf 122606552866852) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778631) (lf 3424597) (lf 1004423677276291154) (lf 10268778631)) (node (lf 3825541157) (lf 79170474672144) (lf 9002812839971183280166) (lf 3825541157)) (node (lf 12249124504285802430476) (lf 1080983764853276712) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584194641) (lf 860288693293219852) (lf 7584194641) (lf 7584194641))) (node (node (lf 87970662154376) (lf 13086916643) (lf 801715507710803976) (lf 87970662154376)) (node (lf 7583686697) (lf 819738698689347608) (lf 7453376416366379712562) (lf 7583686697)) (node (lf 14430036119) (lf 102258876825646) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 122606552842276) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715094446217) (lf 136352529055784) (lf 76973062193164) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 9150593950447406153752) (lf 945866977925742652) (lf 9076653868811560468630)) (node (lf 794719) (lf 1008919572671742016) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 97862910705714) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 107759388057668) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 117658683621460) (lf 9003001981259928535060) (lf 6510092321)) (node (lf 14430036103) (lf 1116987273641295912) (lf 14430036103) (lf 14430036103)) (node (lf 13282196222757368004648) (lf 1004384089891045384) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476787339) (lf 3473761) (lf 1099000919389798492) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 79170474721296) (lf 891803991053746214) (lf 90068884478223274941366282)) (node (lf 7583965263) (lf 1080958476085477420) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 990868890211549196) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 107212584583192) (lf 882780301003620360) (lf 14161436819)) (node (lf 1466419) (lf 8043555118842196099096) (lf 990889781804892210) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1008919572671741998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 105014367191076) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 1116987276527599660) (lf 990868890010124300) (lf 14698127515)) (node (lf 136351858475160) (lf 774704900902060060) (lf 891820483728162884) (lf 136351858475160)) (node (lf 1153045214564941984) (lf 1080983764853276736) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 105015306715186) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 1098987168514957382) (lf 10000375941)) (node (lf 1466531) (lf 1080983770423492698) (lf 7453313358275015016484) (lf 1466531)) (node (lf 7181295691) (lf 1008906378532012072) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 1004410478170505224) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 3260781) (lf 630578719991365640) (lf 95118293049477)) (node (lf 59927477723179) (lf 1116971880478670864) (lf 990885382684377130) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 8043618180232095678508) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681444) (lf 1004403881905946644) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537345173) (lf 107212853018652) (lf 6051198665889813790732) (lf 10537345173)) (node (lf 12416606373) (lf 837753097870065688) (lf 9002893914660080746552) (lf 12416606373)) (node (lf 1810525) (lf 1135039055815114798) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 1004411579695415334) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663780156267462668) (lf 131954482479150) (lf 765693305882492948) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 1080949679992455196) (lf 8117513256112264724548) (lf 9224227823600260169882)) (node (lf 1925315) (lf 8265123242996786741326) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 1004418177973239864) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 1098989372571549770) (lf 11208351879)) (node (lf 127005875298439) (lf 684626313834856464) (lf 909817290051633188) (lf 127005875298439)) (node (lf 5033730061) (lf 131948912050216) (lf 5033730061) (lf 5033730061)) (node (lf 7449960495) (lf 122604674187272) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892722831) (lf 3539321) (lf 6789149491433807593480) (lf 13892722831)) (node (lf 11611226252) (lf 9298122862643030704144) (lf 990885383758381098) (lf 11611226252)) (node (lf 64327135158293) (lf 981879282807242796) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 1004423673115541524) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 7231889365801174908940) (lf 1253401)) (node (lf 31339772796967) (lf 8855364980474223640600) (lf 1044936275868319800) (lf 31339772796967)) (node (lf 68725987057693) (lf 102260219052090) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 860288695306485802) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 102265520652346) (lf 882786895388966932) (lf 270359)) (node (lf 1564735) (lf 1080949679992602652) (lf 945866977925791818) (lf 1564735)) (node (lf 16443580645) (lf 8855419057754612645974) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 6375997500) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 107758515519556) (lf 1204357)) (node (lf 1564815) (lf 136352529055808) (lf 8560199058696801173524) (lf 1564815)) (node (lf 6778691653) (lf 9298239962830412316700) (lf 127550597431376) (lf 6778691653)) (node (lf 16040911015) (lf 105015306608690) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 3490135) (lf 115461539594322) (lf 684626317392527492)) (node (lf 57728185999397) (lf 1116971880478474256) (lf 7453313359374526644262) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 1135030259721961512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175186152) (lf 882782499154460684) (lf 16175186152) (lf 16175186152))) (node (node (lf 5570207763) (lf 107212047761424) (lf 828737103596027912) (lf 5570207763)) (node (lf 4362444841) (lf 83568521183256) (lf 891810590002561074) (lf 4362444841)) (node (lf 16711950551) (lf 1116994970222805038) (lf 16711950551) (lf 16711950551)) (node (lf 16712130745) (lf 891802892548751396) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416458905) (lf 819749701120606252) (lf 7748515293456293724172) (lf 12416458905)) (node (lf 66524816023607) (lf 85764994301980) (lf 1098989367538040892) (lf 66524816023607)) (node (lf 1843423) (lf 117653516222528) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 1004410480989077554) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 1099000917779185732) (lf 2483101701)) (node (lf 10805780625) (lf 123158389325908) (lf 6789149506826970382372) (lf 10805780625)) (node (lf 15637995717) (lf 4295344168) (lf 15637995717) (lf 15637995717)) (node (lf 16712016103) (lf 860278797419986952) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3162467) (lf 1099005865245966440) (lf 13624500363)) (node (lf 837764100167843978) (lf 1116971880478523408) (lf 990883183661285414) (lf 837764100167843978)) (node (lf 7584096337) (lf 819749694476828716) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 105012756578316) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074131) (lf 878301993096364056) (lf 909801898767892488) (lf 46730922074131)) (node (lf 11289920813158002606098) (lf 9297933715856727310360) (lf 1098976173398786098) (lf 11289920813158002606098)) (node (lf 138003542139091) (lf 123151745450030) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 1098968476817285156) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 1135014320024813612) (lf 9002956940865608237068) (lf 14698111115)) (node (lf 67624059232307) (lf 7600833263271384809500) (lf 9002902928456405270596) (lf 67624059232307)) (node (lf 942187) (lf 1135030259721961536) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 105015708975160) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 122609103142986) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 1080987068958376032) (lf 882795691481989156) (lf 88255274378863047984037892)) (node (lf 120410416439435) (lf 102258876825640) (lf 120410416439435) (lf 120410416439435)) (node (lf 1126030764498567338) (lf 909832137216704520) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 774704907278172292) (lf 3482023) (lf 6789068426640514777096) (lf 774704907278172292)) (node (lf 7315234853) (lf 8043708236831480463376) (lf 882798990822244394) (lf 7315234853)) (node (lf 120410953375891) (lf 94563637657644) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 1004410478975811604) (lf 16712114419) (lf 16712114419))) (node (node (lf 1237015) (lf 107212853067804) (lf 7748299120674179547148) (lf 1237015)) (node (lf 16443138213) (lf 927825091357048856) (lf 909828287046959160) (lf 16443138213)) (node (lf 53332555816989) (lf 1080963973643763766) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 122606687223846) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 138551552344110) (lf 7453286327881157722132) (lf 121506572230797)) (node (lf 33539064438813) (lf 819740899725983772) (lf 8560280149878373056580) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 981902372551442516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 105015709368376) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 122609640030288) (lf 13356032135)) (node (lf 1035927981061849222) (lf 702640709391581200) (lf 945846087204864036) (lf 1035927981061849222)) (node (lf 6241787973) (lf 1080977167783411752) (lf 6241787973) (lf 6241787973)) (node (lf 16175194347) (lf 1099000913752653832) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3391869) (lf 747672310303211528) (lf 1187857)) (node (lf 7449468971) (lf 9150593946049359642640) (lf 891810587452342322) (lf 7449468971)) (node (lf 64327135043605) (lf 1135001672419541036) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 81371108990996) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188949) (lf 13086605352) (lf 7305712370893166362636) (lf 31338296188949)) (node (lf 93696104730989123407855654) (lf 1008889885857841176) (lf 107757508788284) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 1116994970222854202) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 1004411579963850794) (lf 1007711) (lf 1007711))) (node (node (lf 778267) (lf 963877535123947578) (lf 1044916484390223892) (lf 778267)) (node (lf 516143) (lf 8265069172313467502620) (lf 1098989367538090058) (lf 516143)) (node (lf 16443547813) (lf 9150593984532266614870) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 127556167467068) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1004418178778546244) (lf 1204359)) (node (lf 2214830105) (lf 113262784577614) (lf 990873288056635412) (lf 2214830105)) (node (lf 1630279) (lf 837764092583575592) (lf 9003002015344788996178) (lf 1630279)) (node (lf 9076870068535266164902) (lf 111063492976714) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 3440987) (lf 1099000918718709842) (lf 2885804043)) (node (lf 7046766601) (lf 7600833256674315042832) (lf 882796790993616934) (lf 7046766601)) (node (lf 131405532717199) (lf 819749693805674540) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 909832137485139980) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 107212048072720) (lf 990866690986704904) (lf 10134659219)) (node (lf 7583834157) (lf 1134990677302902808) (lf 909824988512075826) (lf 7583834157)) (node (lf 2040033) (lf 117653516058670) (lf 2040033) (lf 2040033)) (node (lf 16712114361) (lf 105014366961700) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946378251) (lf 94568939257900) (lf 9002893890470824935436) (lf 1946378251)) (node (lf 35737953443865) (lf 927827290380107804) (lf 134148203872316) (lf 35737953443865)) (node (lf 1843297) (lf 136347495596096) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 1004413779524010034) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 122608834707526) (lf 4630618117)) (node (lf 1335331) (lf 981902377450422358) (lf 765702100633337892) (lf 1335331)) (node (lf 15637995657) (lf 131948911902760) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 1004400582565707784) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3020136461) (lf 3309923) (lf 134148204101727) (lf 3020136461)) (node (lf 1417261) (lf 837748701165731856) (lf 990883184735125542) (lf 1417261)) (node (lf 12396716473473078771728) (lf 8264961094718503436332) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056519836713138) (lf 1098955282677751820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046451145187346) (lf 107212584943640) (lf 1044909887320621064) (lf 10182981046451145187346)) (node (lf 16308953267) (lf 1116976278525034520) (lf 101162318004280) (lf 16308953267)) (node (lf 138003542139035) (lf 1080981565829988398) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 1004400584578973734) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477269) (lf 10939269166) (lf 6789140490831622602772) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 8855211860285916020764) (lf 8560199085085080240196) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 963883575726997582) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1004410481391730744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 990902975072010314) (lf 1543577607)) (node (lf 15369347237) (lf 1117024662070427760) (lf 1044925280483246116) (lf 15369347237)) (node (lf 1053962173196812426) (lf 1080966172666970152) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194605) (lf 945860934235734024) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301739535) (lf 3309941) (lf 7748299118475156291592) (lf 5301739535)) (node (lf 33538124849165) (lf 963849490866536464) (lf 882798992701292586) (lf 33538124849165)) (node (lf 1089988771729391762) (lf 1080958476085624876) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549861) (lf 909808494965243924) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 107212853215260) (lf 7231862344203410636812) (lf 10268893331)) (node (lf 16443187349) (lf 1008889885857677336) (lf 101162318168120) (lf 16443187349)) (node (lf 8389369947) (lf 8265069186607118663734) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 1004423674323501094) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572181645) (lf 107214598209590) (lf 7231952420594004721684) (lf 121506572181645)) (node (lf 68723839311917) (lf 7896044218846057807900) (lf 9003056050843736145988) (lf 68723839311917)) (node (lf 7047258181) (lf 1135024762163740756) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 1099000916973879352) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 127550328922192) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 7895909104260166680592) (lf 1098968476817162276) (lf 22542605918217)) (node (lf 6241787917) (lf 131948912214056) (lf 6241787917) (lf 6241787917)) (node (lf 16040911055) (lf 860277698176778252) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 3539325) (lf 765686710691774472) (lf 5435957257)) (node (lf 61026049777679) (lf 6346382606463792283672) (lf 7305793456577180106802) (lf 61026049777679)) (node (lf 65426781003847) (lf 8265123224305089069100) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 860278799299035172) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598984) (lf 10939269160) (lf 7453313345080875483148) (lf 10330428900450345598984)) (node (lf 101717107957911) (lf 8265105198911463276568) (lf 107759387836476) (lf 101717107957911)) (node (lf 139103322218653) (lf 8043744288718243676218) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 1004423674591936554) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 1116999922454822970) (lf 882786896194338836) (lf 1319067)) (node (lf 4362575905) (lf 1008892084881096732) (lf 8560280153176907939914) (lf 4362575905)) (node (lf 7449944167) (lf 8855446081551400173658) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 7248535612) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 891820484734795844) (lf 155653)) (node (lf 1269911) (lf 13086916672) (lf 9002893894868871446548) (lf 1269911)) (node (lf 614467) (lf 9150548916650155622428) (lf 990907372917112912) (lf 614467)) (node (lf 7986798663) (lf 9298240000213807661152) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740061028098951421956) (lf 3277139) (lf 134148203995216) (lf 9740061028098951421956)) (node (lf 31338833174537) (lf 837748699420753936) (lf 7231889380094826070054) (lf 31338833174537)) (node (lf 7315628045) (lf 1117010363385823272) (lf 7315628045) (lf 7315628045)) (node (lf 70926084186217) (lf 860280996711710732) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 79724123619464) (lf 3506559) (lf 801715505831755784) (lf 79724123619464)) (node (lf 7583686701) (lf 9297861658262689251352) (lf 8560172053591711318066) (lf 7583686701)) (node (lf 16577650899) (lf 9298167914032467279916) (lf 16577650899) (lf 16577650899)) (node (lf 70926621024313) (lf 860288694903832612) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12416393367) (lf 119859854393384) (lf 909804095509331980) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 8855419023669752184856) (lf 108858899480636) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 113255335444544) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 860288695843356722) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3227955) (lf 1044957722250641476) (lf 1597579)) (node (lf 4362346521) (lf 1080977173353726030) (lf 9002956945263654748180) (lf 4362346521)) (node (lf 14430101703) (lf 981879282806915112) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 630578720997998600) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3375457) (lf 120953527591004) (lf 10403029131)) (node (lf 58827831894059) (lf 837748699420803088) (lf 8560172046994641551398) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 963864884029014060) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 122604942393356) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 1080971122617221136) (lf 882780299124572168) (lf 14161207443)) (node (lf 7583834129) (lf 7600833261072361553944) (lf 97863783284786) (lf 7583834129)) (node (lf 51133398278219) (lf 138546787123246) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1004423674189283364) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 107213927120940) (lf 909804097791148044) (lf 10537361555)) (node (lf 11511308769138242289688) (lf 1080949679992406044) (lf 1099005860212703292) (lf 11511308769138242289688)) (node (lf 12987084341976450596896) (lf 1117010363385823296) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034753) (lf 1004418177570586674) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 108858899685446) (lf 10000343173)) (node (lf 1351843) (lf 1117010368419266646) (lf 8117369123332002562084) (lf 1351843)) (node (lf 127556637982856) (lf 927841584031383592) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742763) (lf 122604673794056) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3342697) (lf 630578718649188360) (lf 86321394720901)) (node (lf 33538124898341) (lf 963849490866372624) (lf 9002812842170206535722) (lf 33538124898341)) (node (lf 63227757748243) (lf 7600896322462261133356) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867093) (lf 860280997248581652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876947) (lf 1080971123154092056) (lf 990866692060708872) (lf 10268876947)) (node (lf 133602945163411) (lf 8855256894083166552088) (lf 8117450199120411656248) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 1117015860944044078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 882796792805621798) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127537679366701088780) (lf 119859854393390) (lf 6789167512429386874900) (lf 85837127537679366701088780)) (node (lf 1126004372998078634) (lf 927827290380156956) (lf 1044942872669454404) (lf 1126004372998078634)) (node (lf 1892547) (lf 8265105228598277226574) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 101161445752888) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 111063493083210) (lf 10134560903)) (node (lf 56628540203047) (lf 684626311284719632) (lf 8560172045895129923620) (lf 56628540203047)) (node (lf 5436432397) (lf 117653516058664) (lf 5436432397) (lf 5436432397)) (node (lf 7584211047) (lf 1044909887320743944) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3424633) (lf 738665111048454152) (lf 5301985295)) (node (lf 95119165653132) (lf 8265105194513416765456) (lf 1044928579018293290) (lf 95119165653132)) (node (lf 51132995624981) (lf 8855364991469339918380) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 945860935041040404) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 1008895937198424092) (lf 8560036924712169029644) (lf 12282159239)) (node (lf 134152365310100) (lf 7896134288639582126104) (lf 8560280143281303289912) (lf 134152365310100)) (node (lf 53332555767837) (lf 8265123229802647207990) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754468946140) (lf 1098983323579875366) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990878240020267148) (lf 1080971125167358006) (lf 8560117993903508357140) (lf 990878240020267148)) (node (lf 11658900736126696767516) (lf 85767544635420) (lf 1044943972181082182) (lf 11658900736126696767516)) (node (lf 7852564549) (lf 1135030259721961556) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 122608834625596) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 909834883244310596) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 119859854393408) (lf 909808493958610964) (lf 1237135)) (node (lf 1663171) (lf 8855446047466539712540) (lf 1044956066809086032) (lf 1663171)) (node (lf 15638257863) (lf 122606687084582) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432581) (lf 3359063) (lf 1044950575089516626) (lf 84122371432581)) (node (lf 2751766537) (lf 963849490866176016) (lf 828753594928267302) (lf 2751766537)) (node (lf 1695823) (lf 1135026961187029032) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 1004403881369075724) (lf 7584161873) (lf 7584161873))) (node (node (lf 1204243) (lf 123156241842243) (lf 9002812823478508863496) (lf 1204243)) (node (lf 4362461201) (lf 837753097467265048) (lf 891810588123512882) (lf 4362461201)) (node (lf 135804116164807) (lf 102260219002926) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417144) (lf 882810541331480612) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876937) (lf 138551552344104) (lf 7305793435686459179020) (lf 10268876937)) (node (lf 1515577) (lf 9298167903037351002136) (lf 990902974870536252) (lf 1515577)) (node (lf 778331) (lf 1080977167783411776) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 122607492366386) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1089541) (lf 3359031) (lf 122608700719172) (lf 1089541)) (node (lf 10805813401) (lf 117660831105108) (lf 1044916484659019796) (lf 10805813401)) (node (lf 127008023109831) (lf 1135001672419213352) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 860277697908342792) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624270987) (lf 3490145) (lf 127556167499880) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 963849490866225168) (lf 909818389563260966) (lf 90068884532266470469812234)) (node (lf 5436465169) (lf 1116987273641312300) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 1004423672578670604) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 774708756306296856) (lf 9002893888271801679880) (lf 7748434236364146507923)) (node (lf 32439284424723) (lf 8264916047727113371672) (lf 9003001997752602951730) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1080977167783411758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 90167202013220) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 1116999921515298860) (lf 1044912086343876620) (lf 12550627475)) (node (lf 1531963) (lf 6715389547731715719196) (lf 7748524331441874059332) (lf 1531963)) (node (lf 843877) (lf 1135026961187029056) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 97863783407666) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 1099000917913403462) (lf 11074117765)) (node (lf 1351717) (lf 1117012567442522202) (lf 828752496758816804) (lf 1351717)) (node (lf 58829174300683) (lf 1080963973643681832) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250187) (lf 891817738707189768) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3309933) (lf 630578721870413832) (lf 702640716170477700)) (node (lf 59926403964941) (lf 1134986279256588304) (lf 93465736609834) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 8855274919476792344620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 105013293056020) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268876933) (lf 774708756574732316) (lf 666609714691473420) (lf 10268876933)) (node (lf 12416606357) (lf 8043618169236979400728) (lf 891813886658396216) (lf 12416606357)) (node (lf 53332555817045) (lf 837769590544482358) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 909832139229970470) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 136350381572142) (lf 8117333085738890510356) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 1116978477548290076) (lf 8560235113882099269700) (lf 35738222026797)) (node (lf 1925283) (lf 8855446074954330406990) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 990896933730746424) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 1099000918181838922) (lf 13355835527)) (node (lf 100066766635142) (lf 8264825971336519286800) (lf 8117477209723059650596) (lf 100066766635142)) (node (lf 7315628107) (lf 136347495432232) (lf 7315628107) (lf 7315628107)) (node (lf 7449927759) (lf 1098953083654234120) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706443) (lf 3187075) (lf 747672308961034248) (lf 13892706443)) (node (lf 11611177100) (lf 8265123208911926280208) (lf 1098971775352274986) (lf 11611177100)) (node (lf 64327672045637) (lf 1008900880974118956) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 1044940126843371540) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 765688907835981836) (lf 13745439023113)) (node (lf 31339772698647) (lf 9150512885654113337368) (lf 1098979471933669432) (lf 31339772698647)) (node (lf 8389369941) (lf 963872580610555962) (lf 8389369941) (lf 8389369941)) (node (lf 1056887) (lf 105014769451050) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 107214866481210) (lf 909808493555843092) (lf 270351)) (node (lf 532543) (lf 1116978477548437532) (lf 990902974870585418) (lf 532543)) (node (lf 15638241477) (lf 9150566962934502342742) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 115461539381308) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 122608700489796) (lf 1335429)) (node (lf 1826959) (lf 138549404860480) (lf 909808495837659156) (lf 1826959)) (node (lf 5704818693) (lf 9298275991627431346204) (lf 1099005860212703312) (lf 5704818693)) (node (lf 16577781959) (lf 12818571324) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3539287) (lf 115455969452114) (lf 1138699)) (node (lf 57727112224777) (lf 1134986279256391696) (lf 828753596270444582) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 1117024657037197352) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843694) (lf 1004410478438940684) (lf 17181843694) (lf 17181843694))) (node (node (lf 5570224147) (lf 878301992559493136) (lf 8560117987306438590472) (lf 5570224147)) (node (lf 3020234769) (lf 1008889885857480728) (lf 9002902918560800620594) (lf 3020234769)) (node (lf 15101255833) (lf 1135009369000722478) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 1004411579561197604) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416393353) (lf 878301994438541356) (lf 8117450174931155845132) (lf 12416393353)) (node (lf 31339772715033) (lf 819740897712603164) (lf 120952453726268) (lf 31339772715033)) (node (lf 1827035) (lf 119852807913536) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 891817741525762098) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 1004413780866187334) (lf 4630585349)) (node (lf 15100813465) (lf 131954482479188) (lf 747687703466000420) (lf 15100813465)) (node (lf 13356277897) (lf 113254932529192) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 1004393985495842824) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155085) (lf 3195235) (lf 1099005860212703327) (lf 1155085)) (node (lf 1053936882281627786) (lf 1134986279256440848) (lf 1044926379995037734) (lf 1053936882281627786)) (node (lf 6510223377) (lf 7600878308063751618604) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 76973062479884) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 878304192119652376) (lf 9002920909869565952008) (lf 46731190542357)) (node (lf 11289920815357025861650) (lf 83567179055128) (lf 882806686598266936) (lf 11289920815357025861650)) (node (lf 121510733439131) (lf 131948912214062) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 1099000915631702052) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 107214597963822) (lf 990868891083964428) (lf 14698373275)) (node (lf 33539064422427) (lf 774704903452196892) (lf 909834882237677636) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 1117024657037197376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 122607895019576) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 945866985240674378) (lf 13221798021)) (node (lf 10773348921001831055364) (lf 1117015863829921888) (lf 909817289648865316) (lf 10773348921001831055364)) (node (lf 1053962173398212802) (lf 927843783054671912) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194667) (lf 1004413776705437704) (lf 7584194667) (lf 7584194667))) (node (node (lf 774704907479523460) (lf 3178869) (lf 666607515668217864) (lf 774704907479523460)) (node (lf 4094009357) (lf 8265069165716397735952) (lf 7748515309948968140842) (lf 4094009357)) (node (lf 133605092909203) (lf 963864884029161516) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549875) (lf 891817739512496148) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691192343) (lf 878301993364799516) (lf 666609717912698892) (lf 3691192343)) (node (lf 16443138197) (lf 83568521379864) (lf 945857082321141816) (lf 16443138197)) (node (lf 6241869909) (lf 1116992771199598646) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 945860936248999974) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521223348365) (lf 878304194132918326) (lf 801722102901522452) (lf 88521223348365)) (node (lf 68723570860077) (lf 7896026204447548293148) (lf 990899677409542212) (lf 68723570860077)) (node (lf 1876069) (lf 1008923970718318676) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 101162318291000) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 120952655151184) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 6862891436130552741904) (lf 990882084149657636) (lf 1035927981061849222)) (node (lf 7315529797) (lf 117653516222504) (lf 7315529797) (lf 7315529797)) (node (lf 16175194343) (lf 860268902083624972) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 3416479) (lf 8117315064743311228936) (lf 1140957193)) (node (lf 7449468967) (lf 9298167898639304491024) (lf 97861904072754) (lf 7449468967)) (node (lf 12544200348022960848916) (lf 8265105209906579554348) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781975) (lf 122605479493652) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 107214597963816) (lf 801717706734059532) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 1080947480969510936) (lf 945863679390810172) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 1135009369000771642) (lf 139103322218715) (lf 139103322218715)) (node (lf 974943) (lf 105014769614890) (lf 974943) (lf 974943))) (node (node (lf 188431) (lf 981891933633462330) (lf 81371108704276) (lf 188431)) (node (lf 1564859) (lf 9298086840443081441308) (lf 8117513259410799607882) (lf 1564859)) (node (lf 15369543845) (lf 9298167937122211463254) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 127550328922172) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 990899676537126980) (lf 1335431)) (node (lf 2214830097) (lf 963883583041880142) (lf 1044916484390387732) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 94562295316520) (lf 9003056064037875679324) (lf 12027736550504854511682)) (node (lf 1908841) (lf 115461539487826) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 3473755) (lf 1044956072647655516) (lf 5033287691)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 990883183661121574) (lf 57728185999369)) (node (lf 131405532684431) (lf 837764092583591980) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 909804096918732812) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 963877532305375248) (lf 1044909887320457224) (lf 10403094675)) (node (lf 7583670289) (lf 774702701878804504) (lf 9002920932959310135346) (lf 7583670289)) (node (lf 1843353) (lf 119852807749678) (lf 1843353) (lf 1843353)) (node (lf 141303956185273) (lf 90166329475108) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 107213926957100) (lf 909804095912099852) (lf 3959660571)) (node (lf 66524816023593) (lf 85767544438812) (lf 1098993765584617532) (lf 66524816023593)) (node (lf 12987084341976450695248) (lf 138546787287104) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067553) (lf 105015306485810) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 1004418178912763974) (lf 2483200005)) (node (lf 303139) (lf 981902379597906006) (lf 765702101975515172) (lf 303139)) (node (lf 1908933) (lf 136347495284776) (lf 1908933) (lf 1908933)) (node (lf 1925227) (lf 860288693024784392) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 134155384815724) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 9150422809263519252496) (lf 1044926380263669798) (lf 3020251173)) (node (lf 1728595) (lf 8855256905078282829868) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 860277698713649172) (lf 2007157) (lf 2007157))) (node (node (lf 10182981044251920580612) (lf 963859940656201752) (lf 74774039101448) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 6863008534118911098904) (lf 1098979471933276216) (lf 12550824083)) (node (lf 138003407855819) (lf 1008926169741606958) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 860288695038050342) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 13086752814) (lf 738671708118220820) (lf 33537050976269)) (node (lf 94905178124557991190806554) (lf 9150359765465805717532) (lf 909834884116725828) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 981897974504915022) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 891817741928415288) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 1004423676739420234) (lf 2617319431)) (node (lf 1026915284114751620) (lf 1135039060579942512) (lf 90167201726500) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 1116994970222805032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389500973) (lf 1004418174752014344) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154239499) (lf 3342709) (lf 666607518889443336) (lf 3154239499)) (node (lf 59927477723173) (lf 1008885487811330064) (lf 9002893906963499352106) (lf 59927477723173)) (node (lf 1089990970752647314) (lf 1116987273641459756) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 1004413777510744084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893319) (lf 927848736091652124) (lf 738667310071709708) (lf 10268893319)) (node (lf 16443023509) (lf 1080947480969347096) (lf 1098979471933440056) (lf 16443023509)) (node (lf 6241869853) (lf 1008906378532257846) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 1044940128051331110) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 720662262378037388) (lf 963877534855512118) (lf 7305739396888977145876) (lf 720662262378037388)) (node (lf 68723839311901) (lf 8264979100320919928860) (lf 1098986069003436100) (lf 68723839311901)) (node (lf 7047258149) (lf 1008926169741606996) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 107756703440956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 12818677840) (lf 9739988966106397196292)) (node (lf 57727112241189) (lf 9150287701274697891856) (lf 8560280132286187012132) (lf 57727112241189)) (node (lf 7315529741) (lf 138546787287080) (lf 7315529741) (lf 7315529741)) (node (lf 1080995317913796814) (lf 738667311078342668) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 79724190736521) (lf 3359103) (lf 9002776794681489833992) (lf 79724190736521)) (node (lf 91277957943849737030778894) (lf 6862891440528599253016) (lf 7453367409167124955186) (lf 91277957943849737030778894)) (node (lf 47834326425623) (lf 8855419034664868462636) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 1004393987374891044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345582600) (lf 13086752808) (lf 828739302619283468) (lf 10330428900450345582600)) (node (lf 135802102669491) (lf 8855401009271242670104) (lf 1098986069003108412) (lf 135802102669491)) (node (lf 138553499295962) (lf 8265105217603160948794) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105583) (lf 1044940128319766570) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 1135014320964337722) (lf 7748515297854340235284) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 1134992876326518812) (lf 990902975944425546) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 9150593986731289870426) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 14966161468) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 1004411581708681284) (lf 155655)) (node (lf 1269903) (lf 117658683621440) (lf 891794095449096212) (lf 1269903)) (node (lf 680003) (lf 9298122869240100470812) (lf 1044950569250865232) (lf 680003)) (node (lf 6912794663) (lf 9298276037806919712880) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432583) (lf 3293523) (lf 134155384815696) (lf 84122371432583)) (node (lf 57728185999399) (lf 79169132494864) (lf 7231925408891845099558) (lf 57728185999399)) (node (lf 12249052440094292082700) (lf 1135024762163740712) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 62129722695761) (lf 860285394758287372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87970662170764) (lf 3539327) (lf 7748434226463977652232) (lf 87970662170764)) (node (lf 4362461225) (lf 774702701744554008) (lf 882803390747803698) (lf 4362461225)) (node (lf 14430134423) (lf 9298239971626505338924) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 1004403882979688484) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520954912905) (lf 123158389325864) (lf 76971183144972) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 9298140881439586730008) (lf 1098987168514752572) (lf 9076653869361651925142)) (node (lf 138553499295900) (lf 963883575726948416) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056415) (lf 1004403883919212594) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3277107) (lf 107759387836479) (lf 1335443)) (node (lf 6509830169) (lf 1117005970372755534) (lf 8560280123490093989908) (lf 6509830169)) (node (lf 15503843527) (lf 1008900880973791272) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 1004379691844468744) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476770955) (lf 3408225) (lf 122610311331932) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 79169132544016) (lf 882796793678037030) (lf 90067113590792198824411146)) (node (lf 8781650092016033906830) (lf 981879282806931500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 945860934504169484) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 1116999919636250640) (lf 7748515291257270468616) (lf 12013756563)) (node (lf 11216124825265393434640) (lf 774702704428941336) (lf 1098976173398556722) (lf 11216124825265393434640)) (node (lf 67626072694811) (lf 113255335444526) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615707) (lf 1044940127917113380) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 963877534184423468) (lf 9002920912068589207564) (lf 10537361547)) (node (lf 12416639129) (lf 1116978477548240924) (lf 134148204101692) (lf 12416639129)) (node (lf 17248821469) (lf 1135024762163740736) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 1044940128856637490) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074084997) (lf 3326269) (lf 122608834936902) (lf 11074084997)) (node (lf 1368227) (lf 1135024766928781398) (lf 9002812838871671652388) (lf 1368227)) (node (lf 1663051) (lf 100061195714600) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 882810539452432392) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743109) (lf 3178861) (lf 7231754255613330292744) (lf 95117487743109)) (node (lf 59926403964965) (lf 1008885487811166224) (lf 882798990016872490) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 837764094328520748) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306045013) (lf 860285395295158292) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537312403) (lf 1116999920173121560) (lf 1044909887589253128) (lf 10537312403)) (node (lf 133603213598867) (lf 9150404799263056248856) (lf 8560172056890246201400) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 1135030259721961518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558077) (lf 1004410480183771174) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280084) (lf 123156241842222) (lf 7231889370199221420052) (lf 85837127663781805736280084)) (node (lf 1126004372998078618) (lf 981870486713909276) (lf 107759387934788) (lf 1126004372998078618)) (node (lf 1892515) (lf 9150548944137946316878) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 122607895183416) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 111057922941002) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 684626312492679184) (lf 882795694166409252) (lf 88859811084653856798556166)) (node (lf 6241738821) (lf 119852807749672) (lf 6241738821) (lf 6241738821)) (node (lf 7584211023) (lf 105012488142856) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3449251) (lf 8117306057544056471560) (lf 9731956875)) (node (lf 11611226276) (lf 8855401004873196158992) (lf 93465736773674) (lf 11611226276)) (node (lf 64327135158341) (lf 9298086849239174463532) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 990896931314827284) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 747674511205515276) (lf 14429642887)) (node (lf 134152767963284) (lf 8043708241229526974488) (lf 990893080339775544) (lf 134152767963284)) (node (lf 8389402717) (lf 8855446061760190873654) (lf 8389402717) (lf 8389402717)) (node (lf 139105000128732) (lf 1099000915765919782) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 990879889489035404) (lf 1116999922186387510) (lf 828743702544842772) (lf 990879889489035404)) (node (lf 11658900734477227884572) (lf 963856087936139292) (lf 108858899562566) (lf 11658900734477227884572)) (node (lf 7852564517) (lf 1135039055815114836) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 122609103093820) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1004413780731969604) (lf 1106053)) (node (lf 1564823) (lf 123158389325888) (lf 7748542319452104507412) (lf 1564823)) (node (lf 1728707) (lf 9150593952646429409308) (lf 120953527566416) (lf 1728707)) (node (lf 15638257831) (lf 105014501302310) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907717) (lf 3408215) (lf 1044950569250971730) (lf 9731907717)) (node (lf 7046766629) (lf 1008885487810969616) (lf 7231952430489609371686) (lf 7046766629)) (node (lf 44535523139655) (lf 1080987063388209192) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541480) (lf 882782497342480396) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1812111379) (lf 878287698908119056) (lf 828737102253850632) (lf 1812111379)) (node (lf 7583834159) (lf 83567179005976) (lf 7748524321546269409330) (lf 7583834159)) (node (lf 9076798001593970114710) (lf 1008908577555300398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 882795693293994020) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416393365) (lf 94568939110444) (lf 7453367388276404027404) (lf 12416393365)) (node (lf 35737953558569) (lf 9150666008041444212760) (lf 1044946171204288572) (lf 35737953558569)) (node (lf 778327) (lf 1117005965339246656) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 882810542271004722) (lf 2023615) (lf 2023615)))) (node (node (node (lf 872488965) (lf 3424567) (lf 1098986074036666436) (lf 872488965)) (node (lf 10805813393) (lf 119859854393428) (lf 9003056024455457079316) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 100059182383144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 738665112055087112) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3514795) (lf 127550597431391) (lf 11476885643)) (node (lf 102815948431499) (lf 1008885487811018768) (lf 8560199068592405823526) (lf 102815948431499)) (node (lf 62128917192783) (lf 1135001672419229740) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 1044912086343999500) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 878296495538143256) (lf 909801896888844296) (lf 1220629)) (node (lf 63225878470707) (lf 8855211858086892765208) (lf 1044932977333436466) (lf 63225878470707)) (node (lf 104576584825607806998102042) (lf 1117005965339246638) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 122606553235492) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 1135001675037114412) (lf 76973062357004) (lf 14698111123)) (node (lf 33539064487979) (lf 6862963500321660567580) (lf 8117459212916736180292) (lf 33539064487979)) (node (lf 942181) (lf 1080987063388209216) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 122607492759602) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 111063492853834) (lf 13221601413)) (node (lf 10773096719422698307588) (lf 1135026965952036954) (lf 8560118002699601379364) (lf 10773096719422698307588)) (node (lf 58829979607051) (lf 1116992771199516712) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250155) (lf 891787499385962504) (lf 16846250155) (lf 16846250155))) (node (node (lf 774698310208405636) (lf 3211631) (lf 9002641686692668473352) (lf 774698310208405636)) (node (lf 4094009381) (lf 927820693713305616) (lf 7305793452179133595690) (lf 4094009381)) (node (lf 102158438020456222074355730) (lf 9297996777246626889772) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101522781798484) (lf 882810540257738772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312389) (lf 878296495806578716) (lf 7231790286609372577804) (lf 10537312389)) (node (lf 16443187379) (lf 9150422813661565763608) (lf 909828285167910968) (lf 16443187379)) (node (lf 6510321755) (lf 100061195796534) (lf 6510321755) (lf 6510321755)) (node (lf 68726792364093) (lf 1004413778718703654) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86322065875085) (lf 136352529055790) (lf 765693307761541140) (lf 86322065875085)) (node (lf 35738222026781) (lf 1134992876326207516) (lf 945863681135755332) (lf 35738222026781)) (node (lf 1990851) (lf 9150593980134220103758) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 1004423675531460664) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 115461539381328) (lf 11208417415)) (node (lf 126456052375714) (lf 8855121781696298680336) (lf 8560199067492894195748) (lf 126456052375714)) (node (lf 6241738765) (lf 138546787123240) (lf 6241738765) (lf 6241738765)) (node (lf 7449731119) (lf 1098983321566609416) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 3219847) (lf 7231871349203642138632) (lf 13892706439)) (node (lf 3154468903) (lf 8855419019271705673744) (lf 9002839868166017318962) (lf 3154468903)) (node (lf 51132995510293) (lf 1080958476085788716) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 1044916484390510612) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301653) (lf 94568939094056) (lf 765688909715030028) (lf 31337759301653)) (node (lf 30239992635415) (lf 9298086838244058185752) (lf 891820483057057852) (lf 30239992635415)) (node (lf 6241820701) (lf 1008908577555349562) (lf 6241820701) (lf 6241820701)) (node (lf 1056863) (lf 882810541734133802) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 927848738104918074) (lf 81369229656084) (lf 778273)) (node (lf 516155) (lf 1134992876326354972) (lf 1044946171204337738) (lf 516155)) (node (lf 15638241445) (lf 9298140915524447191126) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 122609640030268) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 945863686705791044) (lf 1597573)) (node (lf 8191210140627507527822) (lf 138551552344128) (lf 9002920916466635718676) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 94561087356968) (lf 134148204101712) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 107764958093380) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3359067) (lf 122609640243282) (lf 2885787659)) (node (lf 3825541129) (lf 774698303832293392) (lf 8560118003799113007142) (lf 3825541129)) (node (lf 131405532717255) (lf 1135039055815114792) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 891789698409218060) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570256915) (lf 107212047908880) (lf 882780298319200264) (lf 5570256915)) (node (lf 7583670313) (lf 1080947480969150488) (lf 909824986633027634) (lf 7583670313)) (node (lf 2040023) (lf 113254932676654) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 909832139095752740) (lf 16712114409) (lf 16712114409))) (node (node (lf 6789122479188201341064) (lf 837764099630121004) (lf 8560172032700990390284) (lf 6789122479188201341064)) (node (lf 66524279136297) (lf 837755296490520604) (lf 127550328799292) (lf 66524279136297)) (node (lf 1827031) (lf 123151745450048) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 1004411580500721714) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 108864469598278) (lf 1409392645)) (node (lf 15100813457) (lf 136352529055828) (lf 8117315080136474017828) (lf 15100813457)) (node (lf 1908935) (lf 5637521448) (lf 1908935) (lf 1908935)) (node (lf 16712016101) (lf 860280996443275272) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957195) (lf 3228003) (lf 1099005867393450088) (lf 1140957195)) (node (lf 8633913990596238000266) (lf 8264961079325340647440) (lf 91266713518118) (lf 8633913990596238000266)) (node (lf 7583965201) (lf 819749695819005996) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 122604942622732) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 107212584779800) (lf 945830694042075144) (lf 10182728842672787832836)) (node (lf 12550856883) (lf 1008889885857529880) (lf 101160438956088) (lf 12550856883)) (node (lf 138003542139083) (lf 136347495596078) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 860280998456541222) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 102265520603182) (lf 1044912086612508684) (lf 1286173)) (node (lf 67623924949035) (lf 7895981168451274506268) (lf 7748542345840383574084) (lf 67623924949035)) (node (lf 1892581) (lf 1135039055815114816) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 882810542673657912) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3178821) (lf 945866978798223434) (lf 1105927)) (node (lf 10773348923200854310916) (lf 1117015865977405536) (lf 90165322678308) (lf 10773348923200854310916)) (node (lf 981897982089117834) (lf 981886979388424232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389501035) (lf 74773166686216) (lf 8389501035) (lf 8389501035))) (node (node (lf 1171471) (lf 3228021) (lf 7231790284410349322248) (lf 1171471)) (node (lf 7315365933) (lf 8855364976076177129488) (lf 8117450191423830261802) (lf 7315365933)) (node (lf 1089990970954113218) (lf 981879282807078956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980582645) (lf 1004411578487455764) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 9002677717688710758412) (lf 5838675991)) (node (lf 12416491669) (lf 963853888912883736) (lf 990893079265935416) (lf 12416491669)) (node (lf 68725718605909) (lf 1135007169977516086) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 1004418176765280294) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506840682645) (lf 107214598045750) (lf 801722104780570644) (lf 121506840682645)) (node (lf 68723570860061) (lf 8264961085922410414108) (lf 9003002007648207601732) (lf 68723570860061)) (node (lf 7315726437) (lf 1080981565829988436) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 122607895412792) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3539279) (lf 122610311200848) (lf 1122313)) (node (lf 2751782949) (lf 702640711002193936) (lf 1044925280483409956) (lf 2751782949)) (node (lf 5436383245) (lf 119852807913512) (lf 5436383245) (lf 5436383245)) (node (lf 16175194319) (lf 666609717040283660) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 3441021) (lf 8560036922513145774088) (lf 44531361882121)) (node (lf 25841409253391) (lf 9150666003643397701648) (lf 97863783120946) (lf 25841409253391)) (node (lf 12544308438262509764628) (lf 8855401020266358947884) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 1098983322371915796) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330320810210796666888) (lf 102265520603176) (lf 9002812825677532119052) (lf 10330320810210796666888)) (node (lf 93696104730989123407757334) (lf 1134990677303263256) (lf 990899676335603772) (lf 93696104730989123407757334)) (node (lf 123709890977949) (lf 9298086856935755857978) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 945860936517435434) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778263) (lf 1008908582051905594) (lf 1098959680723976212) (lf 778263)) (node (lf 1564855) (lf 963856087936303132) (lf 8560235117180634153034) (lf 1564855)) (node (lf 1099005867796758692) (lf 9298239994716249522262) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408159) (lf 7248273468) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 1004423676336767044) (lf 1597575)) (node (lf 4362346525) (lf 981897981551394894) (lf 81371108868116) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 927836086473162792) (lf 1098999263142969436) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 120959097626716) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885902347) (lf 3490139) (lf 1044956066809110620) (lf 2885902347)) (node (lf 1400875) (lf 8855211853688846254096) (lf 91266713354278) (lf 1400875)) (node (lf 1071978770998051014) (lf 94562295332908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 1004413776973873164) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013707411) (lf 981891930814890000) (lf 74774038937608) (lf 12013707411)) (node (lf 4362412049) (lf 6715389545532692463640) (lf 945853783786258482) (lf 4362412049)) (node (lf 2039961) (lf 123151745286190) (lf 2039961) (lf 2039961)) (node (lf 17249018041) (lf 122606553006116) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107144219) (lf 927836092177694764) (lf 7748542315054057996300) (lf 6107144219)) (node (lf 66524816023577) (lf 963856087935942684) (lf 120953527566396) (lf 66524816023577)) (node (lf 12986944728738600452128) (lf 981902372551442496) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067521) (lf 97862910869554) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 1044943978019749958) (lf 4630683653)) (node (lf 319523) (lf 1008923975214694486) (lf 765702103854563364) (lf 319523)) (node (lf 1613961) (lf 138546786975784) (lf 1613961) (lf 1613961)) (node (lf 7449976939) (lf 1004403881100640264) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 3178857) (lf 5460866824533992112136) (lf 86321394720907)) (node (lf 4094009387) (lf 9297996761853464100880) (lf 1098969576329019430) (lf 4094009387)) (node (lf 50033618231379) (lf 9150404810258172526636) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 1004392886789505044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981046450943836164) (lf 963877532842246168) (lf 1098953083654373384) (lf 10182981046450943836164)) (node (lf 16308986035) (lf 819738699360550936) (lf 7453367412465659838520) (lf 16308986035)) (node (lf 120410684874907) (lf 1117012562409111598) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 1004403883113906214) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 113262784528430) (lf 9002749779680795328532) (lf 51129237020685)) (node (lf 102816351084699) (lf 9297933718055750565916) (lf 9002920942854914785348) (lf 102816351084699)) (node (lf 1876131) (lf 1008919572671791182) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 1004411580903374904) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 1044946177043005514) (lf 4764803079)) (node (lf 1368103) (lf 1135043458626453624) (lf 7453367401470543560740) (lf 1368103)) (node (lf 5436432453) (lf 1135009369000722472) (lf 5436432453) (lf 5436432453)) (node (lf 110016824881924623630630956) (lf 990896930509520904) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301723147) (lf 3252619) (lf 9002677715489687502856) (lf 5301723147)) (node (lf 59926403915789) (lf 1080943082922999824) (lf 909820590465564714) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 1135001672419377196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 105013293219860) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 107212853379100) (lf 738667311950757900) (lf 12282175639)) (node (lf 101167016476820) (lf 1116976278525181976) (lf 8560235107285029503032) (lf 101167016476820)) (node (lf 68725718605853) (lf 8043744286519220420662) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 1044957720237375526) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8117288054694580748428) (lf 981891933365026870) (lf 828743700665794580) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 8855274910680699322396) (lf 8560199086184591867974) (lf 68723570745373)) (node (lf 7852630117) (lf 1135026961187029076) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 107764957872188) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3342673) (lf 7248535632) (lf 9740061023700435124228)) (node (lf 3825541159) (lf 9297861653864642740240) (lf 990882085223497764) (lf 3825541159)) (node (lf 7315628101) (lf 981902372551442472) (lf 7315628101) (lf 7315628101)) (node (lf 1974385) (lf 1004392886252634124) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 3383707) (lf 801715504489578504) (lf 88520417976457)) (node (lf 3154485289) (lf 702645109048705048) (lf 882803388868755506) (lf 3154485289)) (node (lf 12618104422856248672278) (lf 9150566939844758159404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122665) (lf 860280998322323492) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84122774184073) (lf 113262784528424) (lf 8560117989505461846028) (lf 84122774184073)) (node (lf 101717107859607) (lf 9150548914451132366872) (lf 909835981346619452) (lf 101717107859607)) (node (lf 123160135155868) (lf 9298167921729048674362) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105567) (lf 105014769844266) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 113262784528448) (lf 8117450179329202356244) (lf 1319055)) (node (lf 1597507) (lf 8043744272225569259548) (lf 9003002010946742485066) (lf 1597507)) (node (lf 7047274567) (lf 9298167939321234718810) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 134153237332028) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a43f3c8e70fcd1fde3fb81f8aaaf00fc20b55558226554e09f9551a996105aaa7c831112722bc449482f91ce20baaa6c2330211552e0d481dcaa931b34aa3c4172a8b217c46d554382223552aa0c7df11b554fe0358270aa7b01cc30c842e882f100420b553b8b8a007c13855398b161eac2d05429836250a2a9bc315062e2b22a9ac7ab0aca04d4a8994a52a6154ce39885790ec5136e20784da84e7091430794b5001e09caa98c21f079e06740e353cb89d64f2a9e6c4f309d64f32a97c1b32a5b039c10b552b8f46163ca9284bf112e226447f88f5114a223c2d081eb09fd54a63d185652a26549e11088b1038e1fce42a87f2aa4b068c39584bf0a55548e04895218466065aa8fc733078916962c585a4aa3b19d433985d2aa370fdc0af8382aa3308842b295178b161e8c2d087078e0e545645488e591ce2392a89c58b044215942d04b3f967e544c58783931615544e1cf839918852cfe1d08397073a2cfaa88d51112560e7c4be551187420e7449b550f98c6319425f8c66aa1b36646d184bf1b55542e307863aa99317d4a645509a4564f5c274941a9aab100401f813d2996105a26dc6b909b52c666aa8b18aa0f53fc4b55505834e030c0ee539d8f5e1d8277ccef9213613a481951f7a3ee4e74274937c89b704ac26d55038f5e522ca7785d2aa03262c509839b128d46268c4914d09d2460a294c19f097e14a2a7fca13079e27eaa7ec40d0ca2174a1e3c3f5078d53ee0fd8205032d53e602380670125206642488189aab35541cd8391189d355663683951aa92d7e1018211032d2d1e02a841896332d1c58c838f16bd53de09084dca9eb165c2c98520a9e7019c13954f18b2a165c26b54ef8c2e184c3ca433384860ccaa76c22d032d53ae207812109b553a639983c6a9171ebca4554e7881e136aa72c5ff00be18ac04094e391861f4e45187d292ff25fc49c839b13fd4ece9d993bf091e4f22a70c2470c1e09ba1e4c3f50791537e1fa87330791537632880b3056d45be11780c9020d45a68b791690586462a8b7c2d7057e45baa1bc2d5286d536e2ed862aa9af090404b82aca9ab5354a6b919508d246d2a6bd4d529ae119c8cc54d98bb6105aa6bc46d29ab46948d0847f231d534e23d847708ca4ee2a68c46f08d64f52a67c24101420ab242fc8a310bd5336089803d09d65194a2f813c8fbf228c3ef54cb90c21f8642487e0a993015406a543d8c3250f2a63c79f07f91da606480c30ed201ac01554c590421f6238ec40b0b32165c21747118e221c743ca54c381420aaa410c8ed1041042e32d86591a09041608581ff020953061858321154d52fe11994bd81d6040a934d2690bce178c9ee5269a4ce177c93454bba9764f1c2f29416a977177c2f093c8a97304ac26f437587e20dd2a5bc7cd10b152d62f780d4a92b102c2cc94951ea552ce2f794b185c652be02680d4a95b02a422b54ab8356069c22b54a98b2e510c01581a5042d206e47f881aa94f162c2d181c5294b229c3f6c8f50fd90976397872d0ba50356122825c81a3034400880d484e3091c13854a381521162a1ec24728795266a5193c729324ed2a51d4a308d611a48d754a3a7e2120c8ce54a18c9a116422a80230e6a174aa4fc27b24f144be892913d08d244baa4ec7310af21d92a4dc19f0a59526623884692321525e054845aa92b01cc21750cba24a44f424190caa927524c9e38481235d524e23f8485232152468d5940f09064f0aa47c851115b22bc456548d8e56068c1dc548b8ce61e520f3c59507ea1cf43ca41e583ca07ec0f3548989e6521e088813ea90b177412a54838c0e018421154818466040aa3fc27b28fb094ca3dc07f28f320043e6c8ef0f9951de02f816b010151d60db85230e7e1612a39c23d0ffe0952a38c29504a551be11e82c504ad216e42d88c991be2322a36c74b0d9d1f163e288d90d9d51ae37c8169070d51a62e785bb0831519e2758113027d51962f38256a8c708840fc85a10fea23fc4525461827e517e40287dd91a21f72a2ec1570dc2516e0bd870d28b31fa445788e8a8af19dc34a545587e20554371837728a71c3441688ff11c1514639885448d331034a28437f8c1e0dfc03782728d271a4c3be8698a8a319440598458a89f1cec1e2544d8ba619f43578794a1a3047408d82168ed3073c0ea80c3042e046c86847678ece1de43b450d1848e033401581cf03aa4342a25c15f074e065a251c599094521ae0ad821690c7228c43547bd8f7a218aa23c409288d204e4768812a893191432192d0910b1f1444248c18bfe10823e0c7c11181209e3e2882690cb1f04432480d91de2032a23c5f10831202e476880aa88b209440ac8df1029510e0b18167005551060b281610055056e0ae815b005550fe39881ab0a8950f60398272a87720dc47f88f0a8730b4c16882bd22dd50de16c82c1259950d6346868b26d550ce23f9138a86307f410281e2a85f069c0d5845aa85b50b49a98483267d50b6238846b269150ae206840928564e442419370a85711c4235937a84a708f412954298f021de415783c8a84f1e043bc81a9078d452e8a58a11122e0c444de514ba296272c1868924a84b1a2c346932ea2970c3c1928912a1a301bc10b50c1809e106285fd0c1217e00bc019914aa17f43048688039217d43060188037007a4302a11c22b07f9) (ReplayFast.packedGroup 6 0x103c2068542ac031b9c1ba55f9abf205ea43bc7f910ed57fe3bc877d0a8e57f610384a2abf756340e4558f833a1ca4ac781c8abf31f9c3fa54c380ba1804a6155f7ab1a1d4aafac2070a8d57ce31587c110b11fde0ab87f6abe308c4ad7473b8e760ac41e455ef80c6024aaf6d4cd2acd57ae1038108abd3447c94f827b24b905f610d813502fa1f940e255c7844204d4ae39512abcf06ac2bb81e2abcb039c08355e3836a0f1aaf0c4290949577e90f941709e613ac9e3940928d2577628884d6abb705543e455d9826a0712aebc899114d57560e495d38fe22142ad0d5a1082d574644688a50b4952a606294a8ab630674ad855cf80ee05ea0d3c1a5034e00aaad8c3d72b61573635894eaab97226443955c98352537aae3d55902f957163bd87830ec9570e3998764ab831124adfc66f092556f631595bb8f822002adcc64f057156de39885750ec956d60ce83cf039156ce0ce95b18e520eeaad7c7b70b5556b646c884c829305240a1802aab5722ec4488500aafb1ec4abe55a98b4a55640bd55a7833a56960e487ed114e167aad1c2552b432024430559f841a065aacec72b089214b2acdd4410711566639e8548ab2f031c060802aab2b057c1c3559380960332ac8c0e9021155ce32c879b0ae6067c39384490eaa55cc29647f78fda1fdaac7c7552b1b1fcc47d558b81d60422ac4c1a30a59561e0af8388ab0b0244aa64427884e174aac1c06704e1560621d8108a9a353442d1557f8c1e09c2abec2310af616aaabdc7e502ed55e60d58546aaef081c08155758e4e14b2ab9c84911f152fe04894beaae306d439e8546aadf1094250556d826a071aab5c851115a1692ab4d4a5039154de0cf81c8aa5f06740e4552b8152034aa92c1c9294a168aa88c7f103911f963f687e4aa07060410b5501833e1c9c295c4bf0a555366442885ca9a31d54a66c8d9114d531e40c87fc80cb1f24452406380c6019410b54c38f8e1feaa60c1f91179529e33b84a4a9431794aa4549b8e4e239aa4ac6770d2d524e41e879d0ad622b4ab35491816a0412a45c2472a051da60258768a8e71794a3954638b16518aa44c6e12a55521611094a6a9030244a40547f806651fa294c58d0a5116863d185a0a8df179ca36545587325152a32d4932921508e189953696331654a9749078b1a5492482c47129a1240e01a94d88e5f1cbca454901aa22540220cc40d083123fe59f8b1891fb0c8ca6048f587da531a479c23d299923be2cb949491db191ca6148e78b1a526a460c4031181237e01e946491a7179ca3748af847a5212451c40d2941227e01f94888663090c198424f847a093a154c24105510ab612082ac8557090415545a38b16168a20ec4030839108e201842286ef0fc41bb4269847e09a2133c23f04cd0dce1f8837285fb0fcc17e4255847a0952128c23d04a10a9e12082a684af08f412b433584860cd242ac3ed28450ff61f683fc8997101c265441f8806107a210c4030841131e20384c6899f101c26744c9880e1322296c58d0a59124e2c884928ff321543fc485390aa214a41fc855107d20ce42a8832903b215440e41f9915e07e23f8c8af0fe12126457889e8fd322bc3f4400d90920032423c849108d202642488088fab21243ea482b909220aa3e3c8a30f8d1f5e45187d6910f228c443487591a621d2445c8e711152246473889091b323d4479489991ea2262437c8f510dd20e647a8838917323fc45c47c991fe1f2244bc8ff112d223647f888c90e323fc438483791fe20da416c8ff1059234646888d8908b2344422483591a220d243ec8df10f9210e46f8842903f237c40f467191de19c243dc8ef10f522ce47688b28f7723b43dd488191da22023bbc9070eed233e4808776917b24143bb48bb92061dda45cc8fd0eed19c646786708b6b22e42da48b7916e16d245ac8b50b6922ce45985b48ffb22f42da47fb917616d20fcc7fb03f11fe63fe81f88feb1fe40fc47c98fea07e2006c7c900191f1e3e3800c8f871f0c00647bf8f7e00323ddc7bb0019014e0299562877b0fbc1de43b987de0ee21ddc3ef077514be2c6852e8a57163429544ff8b1e13fa280c58f0a0112562c88494899b101c26655678b1616822cec58b0b39167e2c5859eaa7308aca9c551f87ea547aa28c59528a153ce12394f2a18310248604b4788122d1aa7ec24929f953a61fa94e8a9ef103ca7b54cf8c8e533aa55c40d295552b620694aca9731ae4a5c5497881a525aa46c3ef2919528e20694a2a907100ca415469809e51a2a27c3f5289d50fe2bc943e894f166425342b384920aca15ac2490569559620690c08a8316542a055638812106222ec40d08b9115e206845688ab103422a44a18b32128224fc599093d12962cc84a4870b0fdc1c2438987ee0e221c5c3f70715135e20784d687970fd41e543c587ea0f121e1c3f5078509be123826e84eb091c13a42b784920ada26fc40f09bd136620784d884db091c136450f8b2e143a1c1c3f707050e1e1fb83868693092c1a442b984920ae2217c40b085d1166206845888b7103422d44dd881e13722a4c5950a9115162ca85448a8716542a145478b2a151aa17c40d285d16ae2c985aaaa7b102ca9e54f1881e53c2a6ec24929b951ae1fb946a86ff091c1bf556180a6511aaafc1110666531409f555daa7e0422aadc1792ab3)) (q (ReplayFast.packedGroup 6 0x59be344865e9b373b046cd835b2ce6062c7ae8bef051e3beaa40c2951c65383e0c783aa9b373cf45f78efb03163d7414987930f02366c3488c6a9b371a247b048f397de23cc77d418b97de3bec0c588f3a9020aec5f78efb2d4259d20c5cbef1df659c45f78efb031600f412b8805108a23cc7b285eb2cde366c1f48f409b373d040de8e812182280e7b088319e8611d47a840e18fbe5a445f78efb007a08f470783f507d60fdc09e813f043636746b58d191a9e280c36b819d02aa366cb1a883103f2038406e87c6acdf2fbc77d818b007a095c40387df2d221cfcb379693027d59be0c588f32cde3d92b4ac6b10db959be2f587170dba1ac47aa84e92cdd5a4e1fa8d6b07ae3d02b3bc6a32cee3ce2b48c11302223d54b478f3891e72fbc77d818b007a095c40288d1100e1f7c3ff882111e63ce408886a306665a7c3678bef1df600f430e86cd027a1e64a2a48f397de3bec0c5803d04ae201446888070fbe18741fa83f72cee5a3c7a08f5528ce13ac47986cf0d9a1d1c1eb94551a995a3e1fa83f702561ae41a4567787ea0fdc34d86a1069204ac7aa418b83163b02a40c2bd1e6d062e5f78efb07ea0fdc7a0969503163ce41a68355023e3cf47b283490bce1a6ca40967704ae2014468968f2d221b32b3bcbef2cee3beaa40c3f507ee047c1a486b91eaa0d54a408f64ad230fd41fb86c51ad6353c1eb839917ca052c5aa568f87ea0fdc08f83490d723d5434d8bef1df60d547b285e70d9e5206273966e83172fbc77d8f610bc63d04b4a96930f121e041fb948106b6062c7b287612ce60eac351874b0df6337c69286cb05ce0c2c46b968f2d13232432f548197de3d847a0969506560fd41b0969129020b9c05382b90ca23d342349688ad233d84b488e808007000c00282ad288a0cd2b4acbef1df60b747b0569189063d0c2f69690ad272fbc77d8e330426080414696931d02040407a8a86ad272fbc7a0948105ce3d045f78efb1c6600cc146824f100623241fa80a71ec20ae42f1968f0b8216e4b3996952d26314ab4acc6f0cbe1b5c33f863aad270f5c3a78b9903b63d62b39cf611e821e243c096991ec952061fa8cc32d4259ca5f7d48117de0134a5a96952d2e5a4ab4acbef009a5a5ca4080d50be65a52b50c3f505655a7e279966ead3b33741c88cbead2f5204b4b8e812d3a53247a1569d89063d82b4bc04d06b23d947a094810f121e4c3c094b51eba1a447b087610d121d2c16b8d06a9031e241fa878104b62fbca588f371ec23d04a408f3d06b20d2c7b287611e721d2c1d78c5f1a2a0c1c6ba548197de3d0412d94b11e6e0fd43c9878107f252041a98f39075e342c629830b0d2a35c2a40cf4107f23d843c487930f023d943b0874b1a4a31bc18586951b6d2fbeb4b8bef29023d02b4dc393072204f4aa086cca9033cf47608e810426080410483f7037a0fe40ee8b9917862f441ca830915fe520453b4befad2e3b047408789040208241ac8f4103ba3d940de969b17322f0c1858beb273a2fbc7b0569b9eca3d043c487811ec21d843a58bcf060e2ea25f7c74b17dd5a5e7a083571e7a0d741fc96972d363d0479e8f650f121e041fb8f610ec21d2c6ab8395031a2d82b4dcf4106ba3d943c487811ec25a663b0874b18dd5a5e7408213040238cc08080f5052e2a1ab4acf3d1eca1e043c78f5d0e460a643818c6cad273d041fc8f3cad23120c0298f42ad1f0fd431e8643057202cc7a643a587f20e92b46c3af0c8a535ab45c3af06695a26ab08f42aa9f553cb2642b3814e0acab43c13d28be22bab42c5ff2d07017c2115681807a04f4a2f8254acff17fca6d567d8a0653aab3dc6ab0232132ab3cc5f12cd959de020966eaceb3d8416f8e80ace70ebc79b56718bd259be21e8f42acdb0124ab1566b8d461b32b34c6b129ed599e1fb966580ce09b2b31c3ef0e5222e226ac4d50a1d598625f84490aaa4fd23aac7290ea9597e01e824eacbb1edcb2dc2370b5556fe07295be884f114421356598ef61e2c3485657810251e412a5655836a1cf42a256078f3a581ab29c0e701d200aa046c08d010e00aa1dcc19d0e520ee2b28c6f70715593e2a7844909524fb2b26c6e702b20ddaad9c3df054256cab25c56b039159260ab96478dc213fab22d25d051a447ab21c5732b1d59068a3828d250158fe2f48416ab1f0f5cac7563dac7a0a6c146924eac7b445414790e2ac1b0f5cb0648338b4a58d441988b0ac7751040158339070d58e619e83c6ac67029c069410bac66042c68056378442067c2a99569aad2559ab0ec3992c3958d61cc81550dc60ddab19c10b0cba3812b18c6c52a2d58be370962711d222b444985a503d613fab16d4dd0492152405781af056e172c015562b82d2143ab14c22702f5589e3708708ac3b0554b0e5625834a0772b11d4d5120a4ee424193fcac4304a40928216ac3f159c2b4856117f958763d195a9844e56a2579c00f0032034a56cd61d15e612a456c561d896a12b46e7561b8aee16aaaf0c0ef0cee5782b0cc1a90791585e3bc8694ac030564b004e03856a02ac053810695ef380c57984b315ed58560d494e89c0712d425b8e02ac27221426640658b16055c03285a4ac230174134560f8e4e1d52b06c6592b1d582e0b08382915721d445556098ac6089cb03d567299a1d4ab02c8330eed53463ce94d0ac07) (q (ReplayFast.packedGroup 6 0x22cc3dd84c51d810a8e7318f272cce38cc3c083f70f1e0e3484e826d04de51cc02b80190b8217e41518f951c7200d414e832d29ca05ac0ba88ff207e3b1a196c38d041e08041fb8703167e428c7d842a387ea0ae41c6820f04020fdc1218e37006a0a7458582a301021f2c3ea88c529b61c0c59f8393032e314c1ae832f20923d647c142a3853a00d41218401071a0fd43c083f70f1e05ac0ba8399072223fca6d8c3318a61c8c45f832d06ba1eec1518ec496170e341fa878107ee1e3c6208c43189e23fc58587230dae05d41ae8c5107a23b32627c3f718860fd4620820f0402065c0a5851f0a3a04bc5ca8c47189e312c0ce83cf2a5138de71b83f5053239041fc83af18a5427673196671c8e0a74719900300be17fc79383f507ee09b41379473003217047c782b904863dbc84e90ad0c56539445f80311d9e0d7481786a31eb142b61c6820f04020fdc3818b3f205e428e1ae8196a13b0e343c083f70f1e05ac0ba88ff1d9e40fe1ae87229f4f0e641cf8cb29efb42e427690a29ec30fdc7b083f704da003c06a4e63a15a3c9c81096af1efa0904719903f2cce398c02f840107ee1914136826f28e600642e085f91f4e11a482f845908b612342108865116a1aac23f908d0a624272b57d67120be11a48564f279e4e40842f090ac9e4f175c2ed9028858f3a041638f270bba176c7864f27a04217a479342c79d020b1c07056ad982e0c3460e56ab9ede0b147ef56a98d1a3b7ab48c3f507ee047c1a4568782ae589cb3ad45902f156f619283111a31550e0c681db02a1410e29884d69ccf13ccaa14e5f808259d412a4e4d80be02025f7ce6f0e0638f21f0c03d02ea0a44b2b42c79c660b1c80190211e1a40a42ff96671c8e0a5401995bc858f0f8471982c72086399c7268f2b17de397ab3ac8010f8259fa5f7c0410bfe1a8c121840100be0a54b3a96870f7a22cc20b842109da139c246844b2146424c832853117dd39367338e4d1ca53c6e431969108b1394e23a8f1a9c9b1a8c1fa83f71ca60a54136826f2cce393400c85c10c8a0ae471b42c7858e51cc7d342c7a8e60b1ab53d5a104a951ce1fa83f72d5209b2729c041047a17fc200825528e6201c400885f0f82105cb3f86290d82195445943e187ea0fdc72983e1058e5a9cb54c01b0692170c13756a787ee09b2b52c05f02ea0202b51c4e92b413e8e01f84171f462162a40c0412ced0b1e71983f71f1e3e547808fab04da5a8c2e0804107ea006403382b91c723da414a9481058e094ab51c3f704dd5a7e00d827487c3408479390b3215a3e9c020968f06aa42347768ff309d20b741f04e539ca6399c8105699814e0ae2b4bc5c10bf2528cb48c48d0841399e856847520f1394eb488e532cce391a729ce531cbf599c7334e5388d2394cb388e5f0c8a599c71b4e5f88d2394c72686ab1cbd394eb338e52ad271f043144e5f87ee09b413796670032170472d845b0a6211fc72f55bd85a656f2726c46908025a4c12188b510ca38cc1fb826d04de599c02b80190b8239347298459091a2302b49ce3307ee17e42ff827500ce3932821d0431c6611d481b569180ee38cc2225687806617fc02f886110b21f5440487c100fe094c18e8628acef22bca40c5ff290159d601987ff115d59c61fa965f8ca202cc15c55bd84a652064008fa38f823d9634486289d0303841fb8e811ec316dc1374f5d806622ba7acc5ff08061ef445988c10c8e1914246845920c93d56add86289ea319144594f4d8026558a740ce8101c13d2644288689e871774ade88ae9e8351e40404f3da8f2094a79cc59101ca07e279bc8650f7d3bee44388069d83539c7d14e8187ee558c007826c9c670fdca1e4d9b807a05d4b434bef87ee115422b85c1003209d2501c019019903865018f5101c23b043c9821300a616e47b0847d08c63a047a694a308621292479c5ed00a50f86ad08256831717fc20e40e19ea203841f08f6503163d842dc84f11eb213ac7aa847d08c63a047a688318a62525a0c5c0e107c23d942798f430316201cb4f8f5d0fa62fbc77d803d218259b47408e33052a10c47a48f5100be03dc03f43e187c25a445f78efb007a062c40387df106204da1f0c3e107ee05ac38d83aa87c303840978bef1e7a05d471996791e8613a47aa968f06bd0386b48818b100a23445f78efb007a201c3ef813f07c203847b288319ec23d040de8e812ce620c2070c0e12cee1b3c1ee8f4087c32fbc77d85e90bba3d0c21e8f5c831723cc5f78efb007a095c2f485dd1e863d742208e3317de3bec479828d2cbd03867a08d9b025e080410480e103ba3a040de8bef11e60bb45d840e181c23ce4b388f6507ea062c1d78f37014e0ae47b086511e9a11a4b3a418b97de366c09780e106be3bec0c58f5d0bba23cc01e8257100a21141fa83e11ad604d45a581952902314a070d6711eca062c7ae8bef1df60fd41a7968f1e7a3d54149969301c2314ab49cbef1df6062c7ae96711eca0d3c79e82931b3604bc10082091d0207740de8b9881c359c47b28bef1df6062c7ae85dd11e6366c01e8257100e1f7cb4880e12d2604fa070d6711eca2fbc77d818b1eba17744798d9b007a095c40383d701c25a4e27496759e8659ce2f890c0ace32fbc77d818b1eba17744798d9b007a095c40288d1025e1af4b3b83652d1e3d54275946f1ec1) (ReplayFast.packedGroup 6 0x3848108e171d22405c767803d098a38e40b983a5013b1a842758113080e038411f83eb0ffe201c40288810fbe234426584cd28ce04f436686cf0dc2055c393855f033e086c3cc870d28ba23a402e884903f21eec04e852c82e71a8427580f3007a044c07083f507ee09e412a87ff100e201440188810fbe234440f84cd28ce04f436686cf0abe05cc1cc8701073e3534808958f05a622ba71cc0f3007a0384817834f1f6e3f7c13c82551006207c80883f92052234e16e88af8d160ca2262c03d2d1e405c07083f507ee09dc45782bb04a62014468884511a63dbc0538bef1fbe40a42dc85c90692004c46e902f069e3edc1fc84c50e7e38e2262c4c507d1237627586a128d9234e457824d053e0b9a457c0e104ee5a847b782bd05de305a107c627049a5a442e4834d041e3a447db8fdf17de3dbc1628bef1ede3f7c4578bef05cd22be07082ef07f2327a107c0e10082083c46e8809074b09dc12a420f80820d341aa968f01c2083c7538eb91d16139c72d420f869a5a442e4869b023e0d54b47832b00960e944578bef041e1b3c4698f6d0e9a550c7bc48d391a6110c7f948d3808256844694f6b81c20fe41778d18841f0104070820f1cb709e4b534bef87ea5a62457c04b115e42642709543215122be02584e709da550c84443a5809601041a6811f06aa5a3c72d825517de201441a88af1ed63df427384ed1fda0e948444f7d9ed6010472d8255100a20d402590991ffe138485483a583b605440b583a49ed7010472d96a6915f0d34b48869b0656083c45786cc9cb7038413c827b1c792fbe37d804107ee0d54b4780e104aa201c3e9885f082e22bc5f7805d010205ac47f4bef9cb6139c73748af869a5a3c195820f09ce3f22313d68f01c208fc13e86010c4e10040208f6b06aa5a4408f869b069a22bc3ff8807100a200440588b30fa6217c46887c11f0a3df45f7805d1f2b01fc79382669efb012c0708601082e18a432a818d02a2076c7be4bef9cb639bc5f784e70d993e167538eb91d16139c38186cc9ed7189c02080e104fa3dac45788010f82038430096a90c513dae313804101c209f4457968f2d4620043e080e10c0218a4346906e9eb30bbc61946279d22038413e862704a20aecb5096aa8c4f201440088d10f8240a4344902901c2180413e861d0f261e043138f59205e0d3c7ef8fb70d223da61fc8c6a9ec30bbc7b74f59ad1e405c38186a11f6e0d347ef8ecf09d651ba793c3110c513c6e2ff86870c513c062ff8ec69dcf01fc76ad4e30c513b1e346862880070ebc0014e9b86060c646904e859d0a59c474d4ec18d12189a740c5ff0c51398e18883251669391e35894e69c83044c09e420f9fb20d547c240e181c20fdca70820e9c731c5c36e4e378b920ae2719c3f507ee5a3c1a486b321312cfe07980cc918304440898f012d1e3c8240cd4b7082d13160db80cc865f0104ad08252858f00d420b94b700fd0a8e02096a6841f3a0407082c705463d847318f272cce38cc1fb826d04de51cc02b8019003617042e185f9041e391c71e8e3906ae0d647148e6f007e044427988c1065b05ac6aa420f87ea0fdc13785c104da006415c85f900ae51cc1518f6105763c9c719820f20063edc7c78f6f08060d5c1ac82431d9e40bc7ef81110d460ebc585833520163c6c414420f87ea0fdc13785c104da006415c85f90b86006c02b947305463d8415d8e631e4e38cc01a832d041e13144608b3f0b661aac7208fbd1ed63b247e48fb3075e38dc43687bd1032215ca6b94cf082e3a2c7e084ef065e525a720c3f507ee09bc2e0826d00320ae42fc85c30036015c71983591dee41247c18fff21320ebc71b886d0f7a206442b94d7299e105c75c906b09de525c29890a89c6f108c27c94e6967f090c20083f507ee09bc2e0826d00320ae42fc80571c662cfc20b88570f7a20844598e3706b23bdc7c18fff02225a2a71bc3f505723ef47b584210c8e123422c8fc0967f090c20083f507ee09bc2e0826d00320ae42fc85c30036015c7198b3f1f7a3dac76484ef09d23f347e494e709ba14c427c8fc10846191c627c8630ff52cfe121840107ea0fdc13785c104da006415c85f90b86006c1ac8ef71f063ffc27784e9075e42a484c8b0b09ba14c483548c185761314121840107ea0ae41fb86a311820eac37d954909e613b42738ecd1dce3b9426e85311db23b141d78b0a91831af41b144c5848610041fa82b906ae0d747de8f6b1fb23ecc35183af16163f0422c845b091a230443687bd1056215c19a8417023213b47e4832f8a623f32107c243006a38ccb33840107ea0fdc13785c104da006415c85f900ae0aec107820102d60cbc7de8f6b032e0d747ec8fb30d460ebc5858fc108b21234460886d0faa0a6c040432f82d638cc1fb826f04da006c00c805706ae0d641978ed51cce4122197c243006a10041fa85c1057217e41978ec51d9a3bdc1d786a3098a04647728b0b1db2116422d8531091a3b9c46084ed0e9a1f144344b0b8c8e531ca6744c587ea0ae47628243066a20a443187c70842028424684591db10cbe0b585c30222355427484f321321464a73432d806a38cc20083f507ee09bc2e0826d00320ae42fc85c30036015ca3982a31e4e3e547c28f6906ae0d641208ec71f6213cc20b88570f7a1084211848d09f211647cc86470142)))) (q (q (ReplayFast.packedGroup 6 0x164c101820b0b2a3e6281fc5970b2a166422b84550042172426f4b858b2a16645c294ad1d6135061878d40a043405c3c3877f06ba1d8280bc5930b2a15f2808c5950b32400e059865108b92e1685884831fe6409253cc0f714f12d9e5c28b8296c716542cc8b67097e2d8a7ffc0f7091e29a25c2c4af17093fe6b3987609fe716542cc845708aa00442dc956281c712cc5b540df81be038c3dd4b8d91ca1c325c3c5970b2a3e0a5bbc13d16b355043674b4d8b2a2ddc5ac8b4d07a22e1a5bbc59316ee2e342ab8b7296ef15442a68b769fdb164c2cb859916ca2dec2578b7c9fd31e1c3bf95610ec13f663c8877f0d2d3f4e79e80849f9b0bbc1334fc18242137a7dec5970b2a3e127d9c1111aaa3eae0b594f49f3b1ac4a784f9983ba15fa7c2c12109b13a1e3518111082e215c430885d10421f847434f83881e52e27bfce992a7a3a0a7bec79d0eb12ff65fe855117f13dde39e81b507913dd61ee83d716953db638495152acd3dae2c585630d8a16847b2d5150e113ce6a6283349e630a6c7b24f2183f655da16dc2db1e413cae39885409e4306f4a3082569e2f17041384f098ca2116a77fc5d71e3656ec1294ef782d61482778c193030a085a776c57d0356161a772c1ab0a913b66b0283769d9f19543144ecd8bfe017c2104ec991ba06f446d87df28cd3b1630096109d8317fc3154ebd8f061dec75cc6db0ec13ace37c962a9d4f010412b42af855e06c41e1480f82320cd41f58256864f099c193881f101d3a8613b82529d1714c4a7b4e8791a23a1619a889f1cf70f5c3674e758f4a396e1fe8e530e1134363a0874517df22e438cc8e10e191c062f386a304aa1a9619983eb90421ffa198c7c910950b161628fdf1ff211d47f442f79e7222f2162cd0d013a0b147488e87008217a417b82570ffe3acc409833108d23a1217bc2dd1d650b16686809d058a0bda1d2d6a11edd0bde767803d1f1e03841af836505ee40a42f182dd074a1ffc40088130f820cc47b78bef0b72172436e82770df61c6481086011d810cc607083af0c8a39ea17bcecf0e7e40a401e8e170bc60b741d287ff100a200c4098821108a232417b8f6f05f359c4805846320210bde08880e107d60ebc32282a9055a0cd41f183e70662197c17c82f7013e1a9435487a903760dbca6042c5858a3eac23a8f9c858b01042f483a50ffe20844098e750e020aec16296a11d891c063808e5b1d891c061d7870105520a9c2d9800980120cd273ac0410bd20e943ff8821102603840888e75058a0ebc19a85b31cf70bbc1544e759cea59c473d967120ca117c83e4e7b88d211d48274e759efe11d47ba43a5874a038272dd6711db211a47784e5390a623aa686cd0d1e19232e46888ca9c671aacb4547fd866a20ac3fe4d0d9ca63caa469c3e7066a22be41088408e030bbc07042abaa8e1b3a0b9c5b90b921b7204ed68f013a1c047868f2102e63cc41aa834f1d7a3c1478484e905563dac77f42abace23c5c2348f2a82e702743808f2b013a5a3c3808f2102e639ec78682ab2d223af445788dd1e1122be01f84e72a8d0aaeb478f2109ce1a842e48bef1dfe22bc46986cf11aa22042668523292e3c5c050864705560afc78448d3ad1e3c8427385c917de3bfc07083f505de3c2468c83d11a1923063dd87d8915f5a3c4608ebd069a3c1478485c917de3bfc79084e71ed50aae4098bef1dfe038417782aa8e03234c1a881732d1e0d2c71987011f6e3b247e48fb3007e13ccaa388dc8e0338cc469835306a205ccb478e5b1d223f7c45787011edd396e72d8e751d9a22bc3808ec49cb71e043c487611cb63a2c23a8ea09d1703844578e8b1eda1d2c13f83f918dd3a2e08986a109e600fc070827f05de3a2cb4d8c329d170fdc6174e5b9d4e3fb445787011eed38ce1a583531d723ffc7ec88af0e023e0a469ceb306963f4c7fc88af0e023dfa457c2e32d411c061fc80e10c4f09fc7ac44c59016099a107c1751aa905ce0b985e50bbe40a20b9c09d02e6178485c85e106a63caa0b9cf0d06a640ba04ec09d0bd2178c814409dad1e0384313820f02e6010438088d31d4e39d4274809d1d720d3c72d8e8a813b05cc10786270e02234c73a968f1d4e13a40898e0900821a842628255013a201c40287df11a204f445786cc91a7234c126968f1dca13a42798e33212600840098469019e4154b3882e69dcb13141514e298026008406648d39dda234c7648721008203841fb83ab02d606547148edf80ba09ecb2b48d3ad1e3b9402080e104f20954403885f11a63bdc273841691a7038413c80411d9a0954402884507ea0fdc35983490026008416787171d9a0fe42f580cd036e0fa439f86dc8e0305cc10787011efa038413c804104aa3b34401881f1de2038413c80f311a63b7a7bec0e10e0209e4079817300825a3c12a8803103e3df4274906f1fda424c469c3f911a53df607080411cb539be1eb8d4c915f0fdc1cc839f1a9d1c060b9820f0c4e131407980412d1e22bc7be8f850e0213ccb534701869e03ccb4780e121321c047374f8581c23f2471e870189d21c027bec8af1efa3f0c23a8fd29efb0104b47834f1efa388484690b3013b027412a48af9dda3b244578e291efb0fdc7bcc1951c731c841d548afad1e3b941a78ef709ce03cc070870180ba0b1a262c27701c105ce10786272d1e) (ReplayFast.packedGroup 6 0x16b40c685ff0c02188c826871b1f660d3c7cb471d86d20de47cb81110665188e854803f1d3240842ff8601031a17f42fd85ad0b6217e4aa486ff0c4622ec7a5871d087223bc02b8e5101f60b1a45dc03f082e217446886cf2a9238342cb85890b3254f470c88bb105e51fc1a58f96a8ff00fc20b88571042044419996351aa938662cc85972a7a1d0c7f24e0d8b2e166470c953d1c193a662d685b11d3142a62ff8601031a16b42d8861d0a4a381c8108fbd2002010481e904d09ce3a66aa484170c46568a6cdc1db0afd083e7cb953d1e75063630085ff28ba16b474c8b87031a394414e90a928fe40f4089820f214600ec6cd8353204100ee218803a841f044c274820ea07b165c2cc8f572a7a40f2a3fd0a91d3218741aa8e06a15318042ff945d031a394414e861d209a1c0c85480390a4a3dfc81080330c5a1f5a854c77f0f1a1874391818d1d87164c2cb812f16be14820c6ce99170e18042ff945d0b5a16c421c903d031a3b0ca3f90a92a2a4134381843f2a92428aa8ace99170e17fc21c903d031a3b0c854947f0c0251742d6843f21465684a3f85ad06a640841498254a15317fc30084e909d6428cb3c904c831b0634854547f807e10fc8514e998c0217fca2e947f1d8655047a582110f1a0e1c2fc94f30c0217fca2e947f1d8639440ba829d2a2a55043bf878d0c3a53d43918b13007717fc7ce903d0c0239443c882150efe080c30e84e9214659cc81d8e9902061f5c347803aaa8318042d685f90b2e16542cc953d0e3a10e479d8e350862006c08881752146355427484d91ead5456108878d070e17fc30085f916be10e4a798f4aa8ff08443c683870c0217fca2e85ad0bf218740978f5120420a4c854816b031a39440198255100e1f4ca3f8f4b0102015c13a547f8e3a015c0404e518b2e1664728953d1c6942a630085ff28ba18740978f5120420a4c01c8f7f29ea1bec3eb862d008200cc8518431087e3942316c5ff0b5a095440087c10c5a1a1c85490a3086240ea854c5950b3211a4a5690a8a8e71c8c290545d8b2e16647df953d1e7d42f614a8f5c9eff165c2cc8f7ea167202c3e5504f84fa0a5471a50218b2e1664859501f814e0ad2800c71b21613fc63ea886c9f0f0b3c7f14ec7aac2381e7038ef49cf317741478ec69c0f00e473c85950b32381c2318ee29ef716542cc80a908b9381ea568edc8a4b3d4470385251dea59cc76985950b3252b42348edc8a4b41ac2924f518a4a381c775c1db0b2616542bf4e078a4a00e48108e789c030634a7a4d418482175c7a845258f0e1dfc3b28eeb1a8214926d6c2ef1a2135061ae8d41217a42ac3a790009a8335043a4874d1ff93506853874b1fe1149677580390f8a1e443c3877f04161a447038d410a4a3ab485382e30d123fc47bd83c91b6e36041fc83af1f0d35062ca8e011a8236b2292d01f0d123adc84c8fbd0a49407e2c9901e9c0f1e443bf86910f8a1e341ae83570e46381c34490bd1fae1c0c684831b1b71381e70385930b2a380480fc54f1c09381e85390ab1f9e1a243818e068a4b41a429290969dd73bac77a80391cf216542cc94ad08da3b72237c1190d561ff201dc68701ee2bba01cc03908de3fcc01d42d18fe61dda01dc48308fa405201cc46f0f8a00e42ed8ff3205900e63e2846f1dea00e4797903f212e40447c087d70b2a166422a863d1fe640b401d82d110ae105c273947285a30904168432785de0c9a3ebc5970b3218042ff90b685a3101c45986ab0d423ebc1aa90bc81f30de413640bd80ba51fa01cc46f00723fcc05e90a7090240b205ec483090a407a01cc7c529ae200c46488070fae0b4401c85dd0b2616542cc84570afe15f422a8095036e1cfc31e80bd01f259bc840446f88de413ca8a90690f0e1dfc80b87611f325172a8ac7c50bba535c40087c1051e1a2423890a90c51535e01c85dd05a20a3c12954c78bea2d1a577c5970b2a2bba827d04f20d2119484054c582320cd2a39c35d2179413e82784711e320144a388483201d51c62fa9562a8db02d410a859704061654829810701f22bba310c62111655186300805d0512099a577cadf15de12fc573545d88d640b285cc5dd28e142de823953d1ec542ce30085ff215b3bf4a9e8f14a09f413c237509d83ba1602761c5970b3218042ff8ec32a7a3b5a568c48f01ee2b42237d09d08de42b2858c18f29e942b623d9052a153165c2cc86010bfe3d3ca9e903490ef21dc2494f8786a20d5c7c350a38b2e166430085ff21433d1ca9e9006a09b165c2cc8f672a7a41327e0c5970b2a3f0284ed05d08e2429a753c5e91d4d42662ca85992959424e47288ba9f3359cc2c9820304161654ab08f98a12301843038420a11b1a845ac946695a71364a78801b0b861c72568c5970b2a166456884bf15a542260b59062a0fb089c3d1956720df5454386506591221fd2831c6fb29e940960ab82270f3a556cab34b85874251723e2cb8520c642c43e2846920493ac6034871c8f8b1e1c3bf85930b2a1f148328eb0a0d71e1c3bf85930b2a41963b0857c9d633ac484887c5216e42c45c290630f0e1dfc2ca90a10ebe138c6efc5250e92377a82ac1132c253ac62ca859709b253c45fcc5bb1e991f165c29063216211c4b398eb083bf1f1442e41bf816a080c1058595025e06fc0ef852509ca2fe2827c0b52093)) (q (ReplayFast.packedGroup 6 0x6342c9861d0bb618b47ce94f11ece1a6caa48d550df63bda37fc5970b2a044c0888f571f063cea316c03f0082149477e418d8e021f5c01e85dd031a016c2c9859715a218b472582951176201c37f87d30e363bdc726462d9f3a00f42ee85930b2e13a472e862d052a22ec38d88070a421f4ca3b4ad18e023e743eb803d0bba00ec2c9859915a213a44778fcb0526095440087c10c5241cc569c4b3095631c2568c7010fae00f42ee818d11de3eec149825510021f0401d8629202a1a1c81648ef8b26165c38d81950a411c063eb803d031a016c01d85970b2a16645688f47206613ac80d840f29721364a788f93021a00842e1869b0b92117480788ef1c9653cc1b4828f0e012b463eb824d031a04bc2cb859509e63be420794b906c923be2ee823d0806017c45d87ff0f7a1eec459844d1d991f5e0c6861d0fae23bc09785930b2e16545688b4709e63be45698f66968f164c2cb85951e8e406c569c4d929e2006c2e18f9695a304bc10885970f1a16545698f4715a2406a569c12f0422165c3c6859509e63be47b38ad1881e52e4a78820f070e170ca7948ef8fae063402d82110f1a3e7480d8f231eae176c01f83590c5a0cb6033832c8c5b3f2c0978e5d16be18b23ebc18d00b613a42758f111e8e40cc31183590dff1bfc2eb902c8dff392c018812f16be3eec316d4f5053a05d437d94e48c4708443c6806706b20cb61a988ee831b06342dd94f10be241ac37f418dacda016c2cb8595168e0634860832d1e9a1362196c32d1cba13ac7cc8e72865b04bc85f8ff3042a080c1968e7f1e323c8c0818ad11e3d0cb62ee8295065a39343e6880111750cb614a85dd007605ac12a88010f82418c315418d8c461bfc19684e51e46397483982950066017c316808102d605d40c68fca8c5b1f2c3de8ecd091e3fcc82c432d8dfe00ec7928e6120ee177414a8033065a1f2c3ea87bd118a3b342558628865b398402f832d0c5a020237fc6ff215613ac84546ff89e2139484d46238b2e16542cc8f9d09b253c401085c908ba1bfc2788f351ce641b431190868dff3c94730907720ba188e14a848f1eba3b34280c863100d137e2c9820304161654b39909c865b3f3c73080312d49083e3bf85930b2e1e345af947280b71bfc3eb805b0bb6137c02a85d52ac5016e30e86ff0fae140402d820f0a4a3d2c0978e510efe164c2cb878d0b2a40ec7ec832d28ba2d7c0ba85211fda1c8c7ce903d097e2d9c5b1432d86b24134275903d29e2170c7d9420f8dfe1f5ca6384df08021404728890310b21f0401d85930b2e083c29086fb0536536a107c61d0dfe1f5c292820f0659016e30e86ff0fae149409785011ca204e481e840700b641343118e0d00aa2b4a706c6ff0fae1874292805b209a17cc3118139207a101c2808e51025e558c569c4df120621643e08ad329ea0d645af4ad38a02394401d86fb0e36536c14e945c8c4704e481e84e91d61016e09c903d0c3a1bfc3eb852509d604e481e85011ca20a6c02d41398b2e1654569405b8816188c30e86ff0fae149410785011ca200c47068589080e3d5437d86fd29ea05ac21884df1206215c43088810fc21f5426584cd0272067c02d4f558a02394401d862b1186217c4818eb18862137a3ebc5970b3242b237fc5011ca200ec37f871d8066177479882d3118a202485c46ff8b2e166485b46478c7a190c7bd8f4e89bf165c2cc90a0841f044c08884df207a1ae4107462d82d60632280c439207610e428087910efe187434b868d1fca18b478a835928ba0a647b4462d88723f94346803b0bba0a3c1678f5504a1137e2cb8595021a044c26f903c8a031c742e2904d0c4610e428046238b2e165435086a3207a52e410745018c463c5411e8f4b00ce41342ec871d0b8e17142e185c10076187437f85010072381c1478f7f008a3f047bd903d206a101c45986471ee6029c015811f0c5a083a280c6231e2a00f428046ff8ffe1764147825500821bfa311d04d0bb21c742db803b0c3a149402380d50fae51741a5820f0d46044421f8fe5200e100401f84f30c46215c20b4623848620844598335075e3dcc808862320691f5e30e8525025e41342ec838d0e060d8c5c3903d080e1a8427586cd0fae2352477c38704d91f5e01d87d71ee6350482347d7a0220b8c81a904708e23dfa38eceb12b063d2a37fc43f200d18b61219011206a10147f282cf04a21ffc45986238c86411a280c03b207617741478e792b760952107c5970b32083a02dc0850102087402d805920ca14020c6c5930b2e1c6c290403b8bfe18042c985970c3a063431190a3087e394401d80390a4a381c7bf9021031e0a5401985210fae1bec316403b8bfe180401d904d0bf2188c85184311e96063470685fd0bf616b42d885970b12165401888ef204222ec3ff8807100a208444087df11a21c7437f903d2d3e136237fc11309d6132c09e84cd0d9a1b3c0ab86ff0e4e56aa7d9c5930b2e165426c801b1f2f09d41d38e998752148270cc1c10e9a4232477c623298e428a01dc623214617fc300818d0b5a1c6c7ce967929ea40f4728816b022600c401d813d0fba201445d8359204122ee14a82548077188c85196790075188e2ff86012152188c27984e9209a3e7481e4623a15217fc300818d0b5a165c2cc8623209a1c6c45d953d1f660d3c79d48bba152) (q (ReplayFast.packedGroup 6 0x6fc02f84c3031a00c426f85d70d1e130478d8687118637046f087d3096201fa260c03b0981137e26181bf0be259e422e82db1f3a42040c6805b042a080c860810309be123c7f987910efe164c30e8e9f20b203dc56e84af0d2e51b226fc03b0b2616647668dbf159e1ef407b84b9117e39fc2ee86288987187476344c18e3a3c7a0dfc61d1d8e3e74b3c8e5d0be2558c0278e271f323fcc73081bf1ca911767ce82150b26080c2cc861d0a4a04bc0c6845d2cf20d645af8fd90982130c72e8e5902121a345778dc109623782261c61d0a4a05d47e58fc7042a080c084868d01f62bba260c21504062dd40848b55064a29aa22ec61d0a4a063416d80db1f3a113c02d901b0226188c725803106b23eec0ba96a50fa21f7409e42db81b6113c30e82db0a4a063422e86230536392a22ec35d0c3a14943c382110b26165c101820b0f1a59e41ac835316be0e1c1e385210dae137c0f0845d053a39147308b4d03820e545e9445d8b2616547da8fcf03820cb65fe8bfa85b7036c19682db0c3a381c80084c085b7036c0c682db051e59cc78842db88ba177414a803d1f3a130cb3c901b1fc63a5408982da8987397408986fe88bb080c105812f03ba08547888f0b1cfe59e40de8e31020629e478f432d85260a7478896791c61036e30e85db08ba130c06d832d0526149c7858e7f007200dc0de818d2aa9149e2ed861d0a4a063401f8113082e215c43088210fc21a9c1a98f8d0a4e3a22196c0db071a130c22e85db089e08443c6861d0d9a14940c6803f02261c0420b88610fc20cb472285271c4d1b36261845d00b6176c30e86cd007239fca408eb68d9b176c0c6803f0226105c43087e1101209543664701806a016c2ed818d10325a92353c1130d5635541ca833281b7130c30e86a72002381c089818d01b6117401f85db082e21843f0828f06b21b3237fce4505b6389a366ce7f0a4e3c2a353c4c308ba176c30e8e8d007200dc0c68113082e21843f086a681b711742ed861d01b601043668e8d0072063420b88611012535a366c0db0082176c30e90011c0e0634b5340db88ba036c73f83591d19036e26185db0c3a00e401b818d0226105c43087e101b61a9e7da8527837a04fa06dc05b0076176c30e8039006e063420b88590f8218ac31487a110c21f5442b88810f7a130c08986bd0b120d6470588ef1c62017c7668e4d08460b1c333816d02e213ecb1380db11c223ac3fc88b90a4e1a9c26646a5a126589a261c45d0bb63e7430e8ea9007200dc0c6841710c220242618fcb29ae0d647914647911a2382261c61d007200dc2ed818d082e218440487e10c8e0a4c2614647806e0954261cf2306a63fbc7d281bd290d117602d8f9d08ba130c0c6803f0c8e176c20b88590f820a6478090728c8f016c22e84c3007e176c0c6841710b21f047ce803b1f960d647918e7920e5130e2ed861d0a4a381c7de9001212e3c8c7e58041052659da22ec4c308ba016c2ed85970b2a18743238e0720020d547978fd71f5e0104149950f0d56046412a8e5f07261a92323c4c308ba176c0c6803f082e21844048f2f051e0952261c45d0bb6187429285f3031a00fc089841710ae20841a994b11f5e3ff47198f8088bb187422e90011c0e044c261462d8f4658da261c61d2002381c01f85db031a105c43087e10e36164c2cb8ef70279117622e82990983113c108878d05360a3c71f832d1e0d11762ed803b0c3a1174292818d1f45117602d85db0076187422e84c11f46381a260c5db0546130c23f84c08987176c20b88590f823c6c78f445d80b618740c684e11c0e1174260c5930b2a00d40208e311e4a38040ed84c288bb13842ed84030076117431687bd098222cc11e824306aa3c0a260c5db00761304355842300be0d5471d8f031c021bec72f462d8b2616543ff82551b363c9222ec5db0c7a190c7bd96771e31113e02d84030076187422780390a4a381c7418efd1f7a08f42ee8f5708ba1b348008f3f05260d5479d86ab0dfe3d1c31682551ec61ffc32388b28dff18742278e0700723a0c7de8f5708ba59cc366cf6709c641ac7ad445d8c3a113c70380391d0611747b38fbd1eae1e1c3bf8595213241ac7a78f5b1ec61d7c6ef445d8c3a113c2928efd1c0e400479f82930f221dfc7a9868f1ec61a1c63d444f831a1bfc2278f470bb635543808f570d9a1aac79d845d1ece063402d844f1e8e187431685db082e21643e0816b29ea1bec38d967f1e7e0a4c1a98efc8d9b11747b3818d089e3d1c30e862d0bb6105c43087e110ae22043808f570dfe164c2ca84cd1aaa04fc0b581b70aba53d47ad84c38dae160222ec18d089e3d1c30e862d0bb6105c42e88d10e023d5c37f86a11aaa4224366444f8e023d5c37f818d00b61174b3c8e351ea600c47f98f4f089e175c7b1444f80be100c01d85970b2a16642478a191b7636f476684c310da2194006844f116911763808f57031a016c201803b0b323d9c2ec86a11ea63fcc7a7848f143210fc71a845d1d9a18f4627445d8062016c02f87011eae1a842ec86ff031a100c01d85950b3228647668dbd10da219400688b5012a113c22e8f4e8e030634097805b0422165c3c685950b32187420784bd29720e2c3808f47087e3d4c7ce94f109b2083c2e48021071a11747a7848f1b76356437381592a9e13fa380c5970dfe) (ReplayFast.packedGroup 6 0xbfc59a557796120c04587556b860231a2aaed55d06260bfc691555d987a0c046365555a03e0ad40558100aa9330ac66e83071959550e654830719b1549e147827721ed3286a938307194155065838307163954be31a8692aa4f309c2548c1eaa2b560caae4f7d8ace089c7be4ca1994212a4654548f984e5404610523985360a041469238a1571e6436290aaa87302ec1ef8135291d0b06a1c82c0aa1f1b1468c5501844e3ac436287711d052b062548ac0a9e704d40e554e58af255e2a71cb1d061a2c8aa6bccd9061a32a2554caa909522aba54dca9b09522a72a5cd6750e11529625a84ad1a55523e32e8573039656343ac4a978f46169218cd55b0b3d0c5618a8319152e0c4c17f8aa6952f2a641838a9686330c545408a8306022a1a18ac319062a0c7c1848c9e86335ab418c83031865521e19b946aa90305a41c54f7dabda3df2851c091214551de0ac84fea8e7549c2d1546da94a559a7f8c05f2d0a3fc403f545387e21b9cb02964ca87f1e742b19566a85b0cdc1b25423897e13fa9c6c22f0ebd49fe2b583dd1ed549b61c98f5ea4c70cdca74523d866e48f4a745159a2b20a6c14790e4a47b08141c5522782aa0dd2900c07f0f9a1efa8bdc5030a91457e11083d32a5d456e2a38541035e539a8acd277051a44ea419c227106544563d3859ca1d30f2c66150e18aea151a85fc57f0ec542e647a95ad2c1d42de5918b1d061e2cba856c6e307321c32855c56d0eb142a62b38cf2a14703acaa64fd380663f4a850c127042d4276371815528b5426ea16918122f211a48bd474f8e9e1d2c9b45093836a06b426e508d8066382c02f947aa11705eca2c8708a11305a41c4506d80820952262c4c50ffd41ae16982bd2599418e27392e0a08f1e143be8764a043514cb264f1b843e0f7447a4317833e57ecb0741e99f460c5a0e5c1cb03d20732168c58b05a23a2275cc51d07552a7e3c2877d1d710c8e0f881c6863b0c741918c291e362a7a808c29904fe48e2800d43526b61a249ac4c7398e612a46474ffd87422d727f7cfef222a0a0c8754fef85360a0494b4fd7962e31ac1c88c4c9d370a5c13f90e085833f5c160431d9d36508c18d831d150d3d467a8926708ee457a0c6c4bf03193e8e1828fa29fdb36bc2548d8c9fcb06d41e54f5d9eba49c4933846724fd3e8e7d18c6b060230ea7f1c07304e13f66870828321d10b0691f82c122bd3f5e16c82c322b12b5e56b84a915e13f3e93c82c324793f061128b8c9ac7055c0aa8d629f6b1b8c7584fb39b5e0c046a14fa386260bfc6904e9b9d36508c5484f958d124f1a7c6cf951f193e5e90087d7245d3e56346868b24593e3690f868924393e06371815529813da62548f689023204443194829e9b3d343458f809e9b3d349404f818d1249da163c05f058d3dfe1c98b1e9ec708dc2dc85b71ec507ae47088eb105a214c1bb81eb07f92e361fe8b8d109d3da61128f689ef7556c2d246298c0218a27b9c20d02013daea9c948f10a93da63d5956b10a93d9ea71807e9ec7562c33e4f5f8dc61c327aecf5d24c611b492f4f5d88d211fc9364f5b836a1522191c32315320c84540432386460c9460e4f5783520f1a7aac6e317dd32ae655961917560f746574cab995e0f4464e4317862e30a466d830719550c5e18b8321061e305a18bcc1d0616327a182c31b060a0c5c6194f53983a30b41e88c1a9ea311d423e915a9e9f029c0674eff8dc620b477f4f4d8d1a49e2460c8c1027d3d2e1e496190362034a7a3c03500ba5184859807e9e7f08bc0ee4f3d807e13cc35194a09e771a8c08883349e6331bc1ef8b989e4b04440df4f1b863e336a785c8b91dff23843844efd80ba215c430885910161f543e08f949df3341c66683d119b53b2676482d7057e4b9a764d39905864b223b4c2470ed101ee019807a88df101c2374ec789d64232407c6ab101d2c2e2028b0a9d8b1e14b0b4065844e0192261c54d098538662728e189d631e647b54ea98bbe3b2274fc5d71e61397e2ed8e5e9d130884b254e838f3a5822380c2210e0139e601e82549cc3176caab4e5185965a3271dc0e52b8138d60d1959c9c671564a8045298ab214a22d0c58b0b4138363d194549c1700cc85c4ddface641aa6dec2891d89135637884d487730f5c1dc4d9b8462586a6acc2312bcd240e200890291db090447648df847a237a42ac7ab10a931c60978f5097fb03aca534bf98b2a50fa227c44f1ebd2f4e0fd8207020d25ee4bd8301060e25ba4bdc97b05fe266a5bac015002e54725b3c04f2a552d8e3448c2885b713ac16d4b4dac7a0a2c14c90e8968f14c422d4aef8c12182c3ca43758dc60dd2568c5772be129e62d188ab092929ae0d5854494331e2c3c286bb2a3924fe0368216927b0a5cb1e48bb845e03a410b47d789da13cc913407b84f63cf403d475f8b3203ac10b471d844a05e2380c5532acd1bfe49e893f0ba51b36366847f08d24e32366d37708da4dc2353c58b0b1e37ca311c6790ba5149e35986dc89bf02c429c845a856f029c15b44c3920e575c2cf44c1843e56d222ecbf909b10b6e01e908c837f1a8c199418d8f46089cae8964881b7036c0c6902d01b6063480a80db031a16542cc861d037e00e474a8463295a403a0dfc0db08ba0634788805b05b600f41698efe831b117416d805b0f221dfc2c985990c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x58243c5948f2bda54543cc89a90d8a267c4ce951d06760e2c09a968702d233524d4d5431841269e362899f125e32ca0d8c6730f0a0cfc0d8499f826a08941ee857111ea0c8e42788510fce1fc41914997932e2664a8e49958cea19cc4d186c50cea19cc4d789950f3224be0aa86e329711aa6b4d96090d522cbc33b8b25165a2c8c1158b31163a1e14593892f133e2ccc2b084a90b42229443895bf1c76111ca728b2a933f2c8c11587a30ac6168445388d92c6e5abc590492f964e19dc59280e5165a1e8c496892f2a3a2c8c3c58afb2a2615944548891133e2ccc36a89a71ed60e341c98b1f0676556ca358a1902a62ca425e9646934f1b5457d87850efa0f3c3b18b212bc615fa4cfc7a32a26229c46c88a51036159459187850cc21e2c93f9637071a0e4c590833f163e0e141c3825f040a0bf414f83ca8d531aa4aa448d38daa1d82354c6a929ad14be22481a30e56523429784bd06562862354c3151df22edc5dd86750cee19cc3d182272c121df465c839f134e1aa435e86d5132a267c371870911d222b42548a968d530e7c1f681b70f46089c2c5873f0f0a1df433087632a66152c7b59567115222943f3882f10e232d40aa86e302f20dd445c86a902220ecc46948af915e0f9a4d3d6092d5e19d4339948f2c7a1b544d1951d081e269c4cc8bf90ac252244d44cf782c2136265ccc9f1336267466885d309521b54a9995fa9777089cb4d8cdb073e58f435e87a319de2eec65e86e30ac23db25ddccef045e1e8c3c987850efa5aa466685610eca5274ab38cfd114a522444b8cf71c6a05a4672875f03a62f4a4d3c40f08163acc4d34bb79df258245db89ad217e5acc5dd4cb5993632d465c84a91c755ace33b83ed0f46089c2c587850efa5adc36a96bf0ec6152cab3857f115222c441795e32d662ebc5d68bab176605541ba80e507621fe2b59c3cf19625acc66355e3867e578ab5bc6750ce6268c4ca81550e32253c4a6951c97771e8cb4d96b7177542fe3d196bb17612edeb4d9609291e42fc5db81e8999352bc06a804702092ede3d182270f0a1df43c596bd2d821b5419d87630d76152c25e95670afe22a426888912c9233a46649535176d5b0633a8673134654744a7953513315afe33b839f1ed615847b48ce0ad4719d433989a32a3a544c4a750bf8f461e143c58cdb133a2ec4a8e86d506761aec25e8cd3217e544c1c688a928d62244b248cd4a17f2ec43c2877d19a61c640ab8cd509a242fa77ccef929ad538e0d496a2a91f25ec4c750e9870e0e140b282709df35a6cb048ef921d226b4a71948f2d5f06a4b5c54e38f46089ca718bb5976a3ac43718cb324fe2eb2874d69b1df21e8c113858b2c121e14330878b21d25aa4b5f838d073e5a944ce8cdf19a6330ca8e856306761684a3588a52d5e3352b5fd69b1df21e1487496a9291d540666983d1198d523e11395ed291e3d4cb5f9542a91f523ca809543aa86334a874d69b1df219dc3d182270b1658243c286610f165b041c6839f2d4a327c4ce8cd319a22ec41f9951d01ca544c19d955b114a0e140a982051036097c3e482fd033a0a7c87456c1ad363be411396092d7a5b0466f8bbf199e54d467956c1976a5afe36285630b4222a4472870b0c3a1a4a5daccd324fe2ed2b5ec6730f0a0cdc0d8d6b9078a06c415a56b59c060f2a77cc2270f0a336c6838cef073e49fca808eb117763be437196a91979538eb5a8bbe932b26544c9951c8d4b0fcc39486e10d4926ce1068106935f26bc4d985d294c7538c5314aa195423372b5dccd32d6632cab5cc6730f0a0f1c1e4824b067e0ad4012951cab1b15c4ac656b799de5acc65e56b5998233ccb59c1550e315ac61068108ad5f1b84b3156ad8b9619f2237c24308dd5a8e3c296192d460772b55c13529715aa60d496a7866e0f1ab52c24704960e12b51c64b203d0c8e1918178ad3f15ec3b24e338b1e1e1433085711c66335cb4f8cc3066e578ab4fd6630e520f5c47887529c67163c71987272d3b226446746098c1218eab4dc67f03d1188e33d8622ad2306743fc568f867e0f1ab46c7990d8a1c22b45c39f19b559fe2b281350b3e55640bb5679802e009406956778f261e44b37d0d102a1599ead683fc89ff239427f86bd2c4d595e1ac8760ac97012c0a8563d8f0a1df43b049ad9f4e5a724d5c24b081e1ae42e949a1935626b42e9499f933e26842e949a3934626942e9560183a6034aaadc33b070d13fe37381590f0a1e2c448882f09fd1db619d95948e33089c09a955b2a251c3e446871889ff13fcb0084bd06561aea385c70f0eda1c2aae0c6e10e192d3635e8760927b24f45a6550faa1e3492adad5c105fe0c046315543860e328aa6bd543184d2a86550830d19592a76a6b8a9c9f9f56d47e7561b8f3a586ab1bc3d10e521b143a9563581e2085ab15c22114ed586e2b3859cac2f02440825613983e38ec6125609aa5e07a2b02c0ab056957ee66c8cd119ae089c54b88ab1c7557b6af695fb06020bfc63755fb9a4a0c4c61f55ed995e30b41838cdeabcf38d4ae5d5cb1c7557462a482050a1d56d616995b48633089c0aa8318ab1b1d4cac681c6aa1f543c69155c19a320c4c61b55b5a5ce0af493c55ab801e006411780d2aad756ac17f956aab57347c1898c3894f312a453c55a387b60e7c47a559d88924b7aabbd5770626) (ReplayFast.packedGroup 6 0x1eac11289cf139a54742b480bb0b46229c3f684c112a306c4689484b8e160c541989609165a2eb44d7884b079a25445d796af1a1d25465d9895090970e7c11287a52c120ff4428884b109220dc4dc8baf138e2724a8e85d10b9e19dc695877d0362343c36a95330a5e34f24dcc6772c122f145e489512cba152c2ba8bc71c6a2eca4d7c331175a2cb433b960917620f344d789512d5e26e44db951c976706c45e04bb1873e3dac7b485611a4d2eb65968bc3175a347c5d7c57b2cb92eb668c82270cee345c2548a97114a225cb048561137a26eca8e86771a2e1df4b5786d51a1654cc71a8d1c965b0cc45968bad0f4a0e7c10d83d907fa21443f88baf2cba152c2ba8323026a34c405d9536975f0e7c3d289911a652eb61cf833107b22dd62b48f6a965b086c33b83312c1226ec4de8d172a3a02ec5968d1f2cba152c2ba8d191a3a04d40cf81c50fd6225c71a81b11a152cb605d89bd1376547433b8d17043612a42b48a97114e1fb40d8915f1a1525464a889532a391c2e198870b2ab926ceb578d12909f07f44d9470babda19cc5968677062a0cc43be8b75175a08941cf95a3109e239419886930c3a1c2c36295b4975b345c68f8bc3046e19746cd8e0308aa347422492df057e4e425bacb2d066258245ba839f07b6159c7b54b758f0a26ec4de950f1a322f0ca8e8b2f103a342a597c72907aa3a0a596c3312bda56d4471c79911c52c861cf899e95f715acad98a99107a0b643f8915e95330f7cad98a19a8761d524d7c6d52c7926a632e959c934f1e4c3c882b5014e039c10b810102a6573a316c56b0f4618b416c960e934715a4a92499b8ad651b474442d58f460b524cbc0e701a50c16182833090ab12bc68b42d5844e159442a81352a261c6416a88a703e21fb40e2499187b204d42b7832292e359d4386494f895611249f8494d91c25a32471c6c52871234e161923a912b50dc8b448558e3207c43fa481d867e3d5a3fac1352a511f9649b839913ad1dde54b876d8dc241ba35dc33b21d10cc60f483310d5318e434944ffa1e60a3491a433189fe147419844ffaa92535c19881e91352582427f86a907261e2c3bb86a50fc905160a281968d53582419881e9135213fc35486bb0eda5824b57822b07da1e8c2c586770f0a1df433087e50dc63ac4af686d52a661d8c650854b0b3a229443888b90fea0c1cb0947f5993a1cac653476d8eee07a235dc6750ce658243c586a50ed91aa6b0484ff04561e8c3c2877d0d522ed435d88d30eed1f9664d830718311dde33a86732c121db63b6948f0ba51db64c8830712e11aee33a8673135e2efc2b28f6b079e06c466746a9ac121e2c0af948f074e1a941c396a32a3a0cdc458894f132e214c1e7885489ff19d4339878b133626742e986a5196613fc1cb8c1c89ff1e2c4cd86750ce626742e986a519661b8c64f83f30cee33443d1858b0f0a1df433084ff2d5e330c3548cdf0daa54cc3b18cd70a961c72354c6c50d7513fe3c5899b0cea19cc4ce85d30d4a32cc3d18bb12a2622a427f851919a91a961d3876c86630cc4aa08b2286eb087c1ee88f51ca65a32198d54906621aa4b4d96090f0a19843c58375071a0e641cf968b1966327c4cd899d19a619dcb5483f32a3a3344661955b06761644072815302d20e1466a825f0dc255f466f87990ada1a9438e822319ae2a642bb965c8d4b0fcc3cc86c50ada1ca4b31877711e220743fc8753076a0bf21bac6a9066258241ba83152d5e0dd4339965d0af61a4c30e82311c0619dc3c286612bda26a43cc86c50a221c2c47588530d4a08941fe8f53060e32aa352ccd10b221a9235dc799193e330c65983f30e521b8c78546a58f32327c66a86a519850dd6118969b0f0a1df46778cdb06ea5a7c6834375844a1e943c2856d06ea32f4b548ccd07a2599cb1b43758d8a08943d286e3125e1c2409788e329c62364b1b8ccc866358243c2878b03d219dc1988375071a0e7c7d396a5193e26745d88cd12a3a0fcc072821b0b221b5419d955b28d61aec0a9820519aa12f4a74964919865a4444a437586621aa40f486772c12198418a965d0a9615d43f2837517622ecc4a7894d17722eb41f687a52a3a1b8c38e81b1175d1c762c88e350e565a721bac2370ce6380cb2e85750a9619dc10d87f5026a0dd41f687a506460f3c4d181b1196232746628ccb02aa03942c8819f0f921f8c38e49a38f0a2dd44cb8f4b17a65ae23fac21b0cea19dc3398cd3194633844d18cb719d60fb43d280e50b2205540cf87f509fe144467447e583d20cc418a87e50d5226a4a47965d0aea152c11b9609026a269c3d28323079e5af464e83071835269e33a87850f162674a8e86d50676545435d838b02d233da191c21b06460ff21bac21b193e334465983f301ca16440aa81790fc620b43e483750332067419594e9198526562ba8762866307a4b04878b06620e341cf8fa7193e266c4ce8bb119a6337c1f9951d0d8a1e64aad816919aa1b84719433186621f965d88bab060e2e42198d6090d5207a418a82372cba152c50c86750cee19cc3f2813519a6268c67983dd03620cc23f2c6750ce6265466f89af198206c40aa8ccf0e3a1f94a984995843619dc4ca81b1134e540419849a78f32086c4d343318436334c6518ce1196e331c1f688f501ca16440aa819d0661286618a821b0cea)) (q (ReplayFast.packedGroup 6 0x86c4f5c399125d22564f588949b1b46bc9cc82c925cd24ce6c68dab2a1a24cc224920e9b07588426c49e78fca279a4d7d22309ce47fa499cb5d135e2faa3f2c933073e1f926bfcd7f0a4105de11281769aff32f42bf4d75823e05426b8c77d0f16305636b8722960727ac112821f16052f7660a83d107ba2f7260acd7f079e30424f3c9e7128d2f8660a83d107ba2f8260acc15079e360a698ca751599336e3c987910c960ae45ec80ab042d268e698832519b5241611489a291571b142b1960689035354b118905090a12049de470b9c7622ac38549a38172268a6b5c95b061a254a134c449233901860308268957315c4ab64a7594ea29dc1eb8ab89a9319643aa4a19943256c265ac7a5196935162b98db29a7f155438e4a7587a20f7453a4d3b895a373269bc68d0d1650824a6c8b9129934c666d830d1a9534be5618adf061e2aaa695c0a705cd2a5e1148a969a4f0e7c7b44d1d8a1e1482689d5bd1b320c3469a4ccd999a2b3267ec8d90ea132ae655802a99af335c4934cf7ad320b9a679c78512b22a7ca8e47778f461dda675c12b09b933a60a594ec99bf1304ae98bc685ab0cdc16a83c699b736dc1888d2496eb1b8c1c98b7499af284c18689ce99a707ec2d54ccf8f261e143c8877d0f160b9c3b082490daa188c325944c999b2ad41878af899971e6cb064cc78fe2072a573ccc715ce2ab2578cccb15e1331e6638311061a368a665cccb064a3332663cd1b064a34ea578ccc715e12b9e562830f15cd332e6d7830d1a8529966658e6314ce0c3c5324ccd8622347a665cb5d14de0c3459c4cc7955e0c3c5634023802a008c0664a03801e280a661c6a3298933060a381dc997b1e143c595d099730f7418b4cb7ab76094217ec0e505f924ce3f28393126532d63cc8db293cf284c1c889e699630cdc1574cab8f261e4409190a0994332849b549cd8f261e444e68bd92a5932868bf8483268d319611b80eb020d2f963d483fc97b302bc4e64bcd8b8e173433e4bc78f4a0ff241bc40b106d2eee5f48d6f07ae36ca5dcc12102a12edea638444976b0c1447181050f2608dc7b1851102121d7c86080e9088a2ece308842e97631964a684baf975e1a34344913c975f44ec3459146906f103441b8bad81d612825c6d34908be4d4a387c70f2c912dd63d28b8c965f03a403a4b2d8f0a0f1c4e64afb80be2a66019947c942b1e947e04a0b806651ec1274a018f0a0b9cb1c89cc93d708ac110822715fd273632582b8937307f47b949b381d2059403a49af826a36624d4cdb717d60f5c6b849a7a41a487c23491fa92b31b549ce43458496174c1a2959691c707f4b58489596b6086c5f4484b9fda12cc2558d8a906f1714b56462d8c921162189c7930f220bfe05280a3042d073625a84a9151106c618a81b101220cc40e68301062606c411982ff03d255ac33b8673186a555431684a91f9d07360d8851d03991fd6052960085ff14740d841cd83d206c4b049617295e0cc411980910ce655548518fcf2ad6073417f84a91a2d1aee2228519085d18b611986732aaa0cc4b0494af112905160ad8145005514be0e780d2836306c4abb8330836306c40f4430583f657aa16ac205070d06c60d8955d066106c618a81b105aa2ebc11786730cee0cc4182830105fe380c630956b09523b22294ca0f095227fa16ac1b10cea19dc198830506020bfc18a96090f1625ecada8b9918c225f4a8e85292ad60b541c686bb11fd14a609a821b06020bfcb2e85750a96319c05d819f089207143f588970a52144463243d580420542150c997021107362548c60836357b40e68331060a0c0417f83152c1206c411b86731c0619dc3be8b992d5e366c22a8c53054231844d48c6683630cc431683d5060a0c040e682ff2c1214bc4ac895b17b206c4a8e462d86620c1418081cd05fe5824297879917ca18b45f4452fad5e14ba316c65d0d8a3df2297d5b52ad6314c3628b2e839b57b4b048331060a0c042978315039a59742a582370ce6380c10d81b70f0a1e6441b85850a4618b43fa951d1096238c6b5484b867e3f9241bd5b3033a2a6441e82d92a211fd6207840d141a3d6c4f641cd86620c1418081cd1b66238c6cb41cdac120cc418283010a5e073418a462d8492092c5058fe513d514be339867507a60f7c50b8a151aea06c42e941cd843619cc33b8331060258243c286610f161e8c0e68d85140228146ce80e52a3a2bec2b58d6b2ace22a445288a70a5e1f9c40d88d90c5a0cfc6ca81b507960a7c80f89a705fa04140fe825f00ee0e2cb1481551a9d14be3c2878b071a0e646a7833b2ab608140fe96b4839b1e8c10d81352a2615943fa88a9114e07c43f387ed02ee212c0e64305860a0c54198852f1a9220dc5e589af136655f47d949b39a6a34841cf8225045e15842d08f6b11520f343f38d112b9206a432589a6935f14bc1828d490662352c32e8d21044a0f6cad1884d11b242ac69a4951873e2dd2425c077292120de29783051a920cc469a8d210f4a0e7c4c8470b8952167a297c677062a0cc4b04870b1096273c4e68d2f1a4654742978d452cba2ebc2a585751a6e2f3469f813507b202ec0e587eb112e38d44a8452f935e2f3429783cd136514be11286771a5e12a43d585a5114a225c41b89cf139a54743be96af0daa344ca99852f1a7d26be33b8d2f0952) (q (ReplayFast.packedGroup 6 0x1e9c2d1548b8e96177c32f4b85acbe128a111c22300f22e12784c0b31e1152263db86770b5607fc252547ba452480c23392148d6b1adc35a8794a8bf183c13a54378d5e1ab43ca4d7d9bea0f446be46eb878e04b439e873709ad1ba637586e90ba54a5e319863704b90216075958117f9020e0428001010534be2f2889f0d462d6261dd29718762a441868c6a9a27344c697533f8c2a1e5294bd297064a0c3c541529798660c44543529384ee0a2c94b524b82be065a91ec03d04aa517c09b52278d62135a660c1ff040e032479f8cc1029e594a8d2c7850ef21a428c0c6310c6a09728bec0b505d545e6abe84b315d9444636b8766a1c3036c3e250db8f661a5a0a0c5e909d2044cb40413b8282001409d508997262e941878b98a0df0f445cb50478166597cb1c802a96870e6c1c78b429fc72f8c6b483d71b21304e5cc8c6f07ae314a5eec3d118252eee5ee8bba9eaf1e9c3ce8db690ab0c2c42a4d439a863d5a7bfc4f325013db613f829925690b6e2f382da91bb177c46e4ea9806e3aa233ec54d2911192e325867c9eb717a486d4f0b83b63dfa65ac7a31969256639890e08e5b1cb44ac4d7f8732489a667c73d2bc51a9637986a4903b1cdc40e4cab8e625392639c6f92111135630c8fe282c7058c26a48778b2221da3fec2430ff92e36a4c898ba34a11d423e8463231d24ce499898b08ea11f48bc498ba2fa120c9a04933a6b64d2423b918085cb262c1728ccf01221e2c639893311fe0e148888cab036124ce4c5843f05ca333c0d88cab222224cc1758bd329d2597c84d493385ca262c221843f011e333c639963d0db606c4655835d20024444122877d0f0a1d943498439011202443c9879101fa03fc06080c905c6547c41b8f6d2b2e35fc31696210a2215d44998b8d26b24cdc94a82831eb52e365c684751ae3118c99f4cab9316110c34982e5011e022404882e705da029c07e80ff019251341af88371955333e2218d7085cb0b944c58bcd88861a4a172d63d05ca19e44c5906f0122411c3c58439175a1b5c9498bcd0aea525a5e6c84f24950b964c5808901223c2c3c2877d0f1610fc2218b0328f61d8436b83ab199e50dc91e81fd02c220dc5e6959705c951eea3d851b036146968d2846508ee4ef28d2d19908be4692a3dc7850efa51ec36b8760a8f7262c048947a9aff15fc290862d0056134c6bf547b931641bc3c2877d0f164a4c3b0544d808a59da837c06720dd50ee3c2878b0a1e08142a249cd89d6464a172c84f139a0b92a1cc03f008246f2368c5e5007e13ccaa386d098e7262c044906e95a72b4c6394d35860e0c8469a4d2d860e34b25c5c39d171550de3c2877d0f16492c3b05363846e52f29a1c13525bf112425f920e98af067c0ce8c56a497492c1d546138c2609ba6a8cd51072a2d6a7b1cd53072a2d726a1cf63060e0c846a15293869e4a4a7abcf5718d12c3e58b8b0f061e2c22958c3372a3d4aae7598520a5270eaca408520a5233d6c63552518bba017c741524b869e0e2a191c1350645492660e8b07073e30aa911c5ef0c1144463c2877d06a61d82785c7850efa595a5dad2b7293e44f25bacc6918960e4c6484a9f845608845cc498b93160412500c249048a0b9a4c5c78b22fe2ed43c2939d01820c1491188e3153e256478583890d261874b3986d70cee19cca5180c9086e280412294b306ba33cca6f95231202262c888828125324a3c23492929317262c4a5897d12f225d410f8b749403238c59780c1060a488c06382bb01e60b9c5008249165a00ac1aa952312024924888d107222149269488a0b24924944234924aa523017402f9290a2ff2ed435481b0976b1e143be8a9f255658f436b86090362031c06080c90eca558c8bf835d106e3db45da4f4785de3d1a5dac62d176945ee0ad9520976b1e1418288e3088a2ed4a91857f22f614828bfd63d0dae06c454f86090daa45fa955ca9f2c7a1b5436b83590c1206c48bfcf5322fd3f6691c95271fb119f6309867c9ca730dc631830f18f5093e0198e5328f2093a940cea70bd20104ad0515fa2be0eaa505c28d141548d63908444a4470d641a78b2d05cd47868ed91e909ce47828cec39d072e32ca6aac11309d235528bfc2e70c96092406395630ba618442224ccf8c2654ec667436186ce35d41b0516986ce457e1bc8364a28f139ca505127931625d41c9897ca20f44bc22f84752265436e2f085db250142fe2ee85e30bd24f62855c45f256141be30982709fdb49e4234926a9fcb09f47a14fcf806a52827a3c2891e8d3f067e084f309d24d8a7e0d34b09d64d0a7d9c6a10d46441a7d3cfa721ae436c27390de9f4f3e9c27984e922813e9e89684eb224d3a2613d8e889eff012c5dc4f7d8d421b3a7b9c30118693db63c2877d0ec21b5433d8623048a333a7b4c30b16693d8e6d7830b1a3d3d6e62d83cf17493d5e647830f18713d4e7a98f5714220c2c4de4f5786420c1c4e54f53931225cc187897c9e97017403d4f0b8f261e143c8878b2a76522a5bac3cf16e93be633c949717593a2602e8e83806651ec12a4cab849632aa675c03f09e6528235cc6b919d5398e2f182549ca700cc0424e338bc249a2701c05f00ba4aaa581c6db0bed225658188949b571e143be8761153e36aa4d6c9ad164536ae36a86229b470884ad34d9d935a3dfc5984d95826a) (ReplayFast.packedGroup 6 0x1bc437a94fd0ba6005411d824b14aa24344a189c713c210641e586c70d8251547b8900513ee0994a4182a5189d196e016845900221064a51865b1d25098e298851104c5196e23e902a8a17182c37885d284c7145c2c8858b1b7e01ec016802f03de07dc3b78de30a3210945b98eb31aba34cca2a90ad0732098413188e90fd205ec28590c1298e10f47948eaf0bce03dc741450b8b1e406480290311e92520a284c5090a62114428585110b22162c6df450b8a1611f42a585110a2e00bc2c881f303de07dc2c58dcf0d8a37445fc8bf30a322da409a95d90fde1f9c0bc8625873e362a285c07b005e42bc84a843d2056179485d8035088639a2284c50900f642bc21e902b005e14442c6858b1bba15fc23b84f31d6a076c779450980f600b4284850b218210f423e8eae8a1714442c6858b0afa15fc23a847d0cb612dc8bc8e93019233ea284c64d0b1a162c2888dfb273a15f203dc02f0b12187443c868708ea189443e88bf1c2e118c23e900d1d2602a425d901900f621ec284850b0c9a19243ca85a7084a16442c4858b1b9a145c3978dbf15b21b146e8450b8a1602a470b85892946525c24c8539042e076406880cd1e660aec0268e4910fe3c3a43dd00d015212ec80c887b2946525c24b858f0b16386c6ea8df1167e1a3c36287af1be9386e2c785a90b4e15dc70d868f1da213ac6eb487b8b22163c2c585c10c9221ec228842f1b8a15dc501487b8b1a163c2c58de92a4a37aa25dc5030a622d1c2e484d680f711d4343807b03b63aec76888d509d6540a03dc0f30bb216442c5807b110621ec25d407b8d4203cc054840b0b1a163c81884cf09d6001c08681191da23e44025824b06a254ac0a8802b011a3c3c15d816b00e6392403d8f44917f10c4312487d8c4a10c443c8475203a11e443c462590f211d4312951110f21894016886788f211f4ab1804f1d55189643c8475005a1894802847d1c49189643c868708c600bc23a85d9005a16442c584030bfe062c43488670f7a2194468888510fa22fc25d862508fa03cc74b8e252032403474980a91c813a5e2ec8e25201a3a4c29888310d7242d431e8f910d82090c45a4e25acda4304a638e249cfb16342c78dd29c4b389474b8e7d0a0242f2717c47b1d6921e643c802d0bdb531c860966d1e5a17b475a80f71cd121e68158477205600bc2ec887909ce42ec8188035110639a4432818b0872411243cc87908be419a43cc473088e4254852904b0a621724a7b94e51de505762c8858d0b1e162c6f484251b9501a6288842e805b00b42fa85d500d2057443c4b3f8b22163c2c58dc50d4e19dc86d415d8d0e16442c5843f167e38bc07d815d09752cfe343828f05a621fc12887ff0f7a062c2188e4e90ff16442c580fb2932382a43cc5f50b22162c796868d087e39a407d9499217917de00d81508bdb163c21f84311cd2411401982951fe1057643c87bd031610c47894069805a17b40348eaf0bda11f48574069805a17d42f68f29215e16e40178069036e11e4231909f20c220c40ed908f1dde3fd43a582da80d300b402785f50bda3ca485785b9005e16442c6858f0b161a2c1698069019a03cc25d887910fe220440488df1dde11e4231909f20c220c4a51908f21461a84267810d02a101a6054846320c100b62dc802f0b22162c034950d205611f42318e93201a02a441894a3292e406429c815d1112220c44087e1101221ec46a85f7204617bc787802d0d1612ea2fbc02f00d25434815847d1d2616e4231900d1062406405494a3292e14e40ae888111aa3aec441887b0b22162c30e86870bee12ec0268b3e9c833aec81880cd09d6543a016c0f30b721754054883120323aec06680d1005a010c72082bb04a601e472455258b4e1a3aa88c4792039543e0258ed0aa1b01a480e8fe188f240aa280c501031501a60348fe0aa072204818550188ea42927f0c47508e64292034c4771fc200bc2df85bd0b7217542c495012a06139c85d9031005a00d401f888310ca062c23a845f1de641147118e6920ce076c03480a9294600ac08d8f32aa07152c2dc847508be412aa80c4751d69386e0258589019a38a405480a3014a054470d9502a9cb13cc85a54d78a62117c8304fe19fc200ba85ac58d0b1e162c6e985111bb901a62c8858f00ae01a485a50bb89ce42ea85ac41f20893f867f084ed09ce11d423b845f21693f862ea847708e611d422f8fe1216a42ee20b94d9206142d62dc904ba14a3ad48338831212940c62c6858f0d42131a7f0c0411fc217bc7964fe188ea42ba799c043292e12640548539042e03fc0664ebb83b63b4446e8fe09c8300b40258ed109d639020aec6a11c2e16fc2de858d0b1e133c08681131da2012c0ed802b019a05440ae81890ebd0686054802a805f00bc0d09030805f10f421f8e71216a10c4a6b904b10da42ec02f87d52ac6531c0278f331d760a5407b802ea17717542fa8f3321760a54a4854e3814602a4251418b8b22163c0c54e79852639e2a6fd4d90b1a163c08984c8a9af163c21f84311ce25a1482554d5824200aaa62c05f083d527e4048e0aa93b0a34a3e5499897621f440141a188ea42ea04fc813013e0ab40d087ba86671aac1994ea18bd23a82017c02f00fd51f601980d3019a0aec079947ca91f1ffca47549190da1ef4404948f917e382c32d8e80a91b)))) (q (q (ReplayFast.packedGroup 6 0x10940758aed0a32000435e87750b1a07bc0fb876f0b162e0c24e8d65073203ec845449d8d7a3acc35c946b071a422c03c8c88804717ac34740078a22001a00ac9f72056033413240078216127429e8505093a042c29e850d093e114420686f50dda1be41098589000250dc075858b0a3218cc36e85d317f224844a18965002a008c003463380021af43ba81ef03ee1dbc2c585f10bd61a3c2228af700ee243425b8ab70c6629b2486cd670c662e22286c7830a1a1fba29ec213041a16243ca84250a1e14f424f449d8f16042c106849d0a1e0004358840f093603ac28886770b1623a4486410b821614442c584250942529c252897114a212dc172892092e310346d545ed800217c42f690ae821714444b880010a2e109425094a7094a2bac08585f12aca558436e86b12876196c29c8587167f07f40ee410b88a610342c586c10a62161c32d944313ee11d4085847d01963a4a575c5bf0ba21b72574ca8f096e323a52ac453081a510c01584d30cb518ce1cc908a8b5b16242d686331443385c23a8e2293ef425481584e908ee3bcc0258eb493c315c4afb8ab8938f1624319c7950a6e18ca33dc5eb0db910b633d842d094925c62c6858b0a221094a5383cb879634f24acc4750d0e408a474c0010be223a4833845f205523a62318475201921e60d7802a8fdf081c24c854882bb08bca5e402daba60ff2003c135017239da000c5910b1a163c2c58001000e00b46f48dcb1a7a0574281849f0cee0f2e6fd830f1b51057600080070b2216342c5802d1b96163c6f4815d00f7127c250878b005f0834287402d800201ec01783cb005a1fbc24f84a10f0a13461038548805b0f2c0008879093e00041e58879175a103c003802d0b1619dc47484d1121b188c52884b7124123a62c7858b11d237c243cc87900f600bc21b8431204613b4a6b909e91d3163c2c58bad117f12dc57248858e62152243fc49f09421e14afa487d8a82150c3c295fc879721e4003802f0b22163c2c58dc50796374436285171b9d21ee0da95988797001c03d800110f2162c2c88cab17e6163c6e285190b1e162c2c88dc516d204d428b8dcf0c4a0f2a43cc007000200b443c85910b1a162c6df8a311bba28cc2128735197a13443114879800e21a62c7858b1ba9001e28d80068fd3202473140078a2201ec017858d0b1e14740038ded1cfa2de43628def2afa2ffc09a83cb073e367a232c7b110d1001e000800708ca1fa4806847320b51fa622f846120391196000807b005a1192003c51d0a22000403d802d005e001c3f4887908cb430421e8eaf08ca418243cc001201a118c8154007805e001c000858f10f610c443c487b893e2eb433b8adb096e375a43cc07b005e10dc3f794d7204521a62ba8cd312b11fa623984e708ee117c279905b1d3a3b6c78590568e6b127c2518503085a081c28585488d8f32f424f450b8e6a1ce42e940018002142c21e86c18b5a18cea80901c8b5b11cc7f0450b80f600b484f847308f6408cab28eae8a131964852441d8b1e162c2c8851b1b890f2e3ba81ef03ee1dbc4b8423b81d61292000c23b00f600b401786c70a621fbc1e5800700022ff431c841d0b1e162c6ea8adb1bb231d428e850b16e1107629883cb0c721fbc0038bfd0b1e162c20e8d3915ca0c24640441d8a96163c28e85750aee142420e86c5190e2e04285c07907421b0220ec1f303de07dc2c78c0516fe321409a80b9038a01e4abd40078b22163c2c58dc50a3615d46dd8dc70d8a3722000c02f005a01ec3638531079610f4000850b20310006017807b0d8e14c43f78451005a0f2c221843d0a6e08ec206858d0b12163c350841d000221b443487d5110a40c426784e7000a001c08c8e171c923e4407d807d00fe05ac2d6863315de169c29045ad8496110c72485d30c7616b43908f45050a3ee22d6c33b04dd107680287e91c9d00062c8858f083a107c2d6800100be42ec72443cb8fde16442c79041211e0f2c21f90230bca139c85d9031000221e21e5d08f0fde41042c8858f088a39941e5805f206221e67a4841e8fdf10c421c84371cca408c84787e9806a1bc62f290ba8d8f08ec03d802f0b2216342c4858f0b16370c6f48e7d0b52146c28e8ded16f21b146f7957d17fe04d43638deb096e2b8c07582e5094a10e421b93631c423bbc868964a8d8f08ec2c7858d0b22370c33b858b1bd2169c34a450995d61b14574423b8a1208ec22a845b015a16342c58511084a529c2bf857d094a37ec25b82e522f11b063ba81ef03ee1dbca2d465b8f16125c28742a5873251ac6b2423b8a2200bc11d8531054a139c285c47521290f567088e131af20ebc70a42a5847611d42989095047600bc23b8475206222243f08eb5054a161c0db81db1de600fca3342a5a062220446a85e50e7e3df2132c4771d6908ee288823a802b0054013815084c700441ea423b8a6208ec132823b005e00b403d853104c60f2c284840d05490f2e029843d211e13ac77742a5884a145c03d802d005e16442c6858f2046406480284430d42392402f841f10d2221426781191f22092c285850f041a182425242658a12103403d802d0b22162c22c94a31442373400884b708322b548118443086e142c4dc850e8477098c284807b005a00bc28c85170cb614e429b8531081a1dbc2c7858b084a3acca53820d0a1e) (ReplayFast.packedGroup 6 0x2b7404781032952565c8bf858683cf1ab435985890b1650dc0f3967107a909960118015000e162c13283331462109c311873508a2174c37a853d0859109e2c58015000e00045188265004617c42f594951bc223a425b8add01d6109422284a50112023c52a4333881e103420586c684cb0054003858d0b163772013c58d002a162c01380071bb9009e011802710fa140c43f40278046009c103849b0a7a1e0c2828544804f008c01387850093109425240278b1200040118027085a11442068049117e174a024c015000e162c51840278d62151410282090cb650da011c015000e21a200ac511002a152c00380010d7a1dd43b9858d0ede163c6e985751bb6008c6eb86590ea223dc28e851b11ca2dc46ec8709073e364a011c511000e163c0118adb17fa10dca4a4023800219dc2c780070a2216346e98d9b17ee00542ba85890172008c35786b10d5a50dc1048e090a9259cc2d640238cee008c28d86dc802b14440038e7d2cb6001c00a858f15b500562d581fb2c06001c10081ff000216242c784b71456375c33b9489004650dc21384a2800f00042c6858f000e10cc00a957d004e2ffc2ba965b14f612dc601867700460122013c0070a1a10cc00a80010d7a09943c286150b5607ec11a87ef2c06151435894e7004e188c2f885eb06651fbe3ba858d03de07dc3b7858f093a5aac5bc461584ca10cc00a80070b1a163c2ba8a3d147636aa2f9c51d093b16342c78d9f073e2de2199c0010be62c0a132c049002a23d40004049802a10cc00380010b1a16242c780491b3e2824503857508ca127422885ab0d5a174c0ff86150949012600384330b1e01242d5965b03fe129421b869715cd012600a8433000e16342c7857528ae37ac1908c7e802b163c00a8007086616346f78d9b180e143400086bd0eea07bc0fb876f0a3a2e0409a94b9073e369a00ac0010a1a1bec00a86dd0d5a1ac4357869b0a4e10cc00386bd0eea1dcc2c6876f0b1e01246cd82650ada1fbc33b8c030cb21d4484a8fad11ee046428e88e5099e2c043848889073220ac19947ef9b361dd42c4876f0b1e1e540f383f717b62f9c5ea86edac6e17b61c988f711ca5a32132c0010a1a1bec00a86dd0d5a1ac4357869b0a4e16342c4858f04ca1e5470e8e130232133c444882b066a0f5c70a450988fa11dc815437587260dd2132c433009219dc00a80010a1a1bec36e86b1000e1af43b981f303de1dbc2c7851d04ca2c844f083d7199e35b2132c0010d7a163c5be86ed0cb210f42f640498002143437d80150dba172421980070b1a163c13295630022013c024843108b64d8c24f8ae30cee12dc6f54265800e000428686fb002a1b7435686af0b921624132867714421e52132c58d0b1e37ac32c902b08ee117c75a949720cd00562198007000216342c785b90be217aca4a80151b3637bc6f5865911d240aca4b8264802b00042f59495000e163c00a8c071806196434690ae802b10cc28e84330fde142400085eb292a17c428680070b12163c4b28df7170223a45108959026a114c298801513ee250c2d480eb2cdd259600085f10d7a1dcc0f981ef0ede163c47485310a7214dc3768b21026a27844a183d706aa0f1c6b646ed8ee607cc0f7876f0b1e2d5c5be83dd0cb21bb4ac647ef8a1a10cc003858d0b1e37bc6cf8b210a3a2de2284c8bf000110ce28686fb000e00042c6858f0b1637a43f784330a12300443589218dba22fe2f886c090d71abc3588a6a8a13163c2c58df50b1215c470f85090cee50dc01186dc8a13163c2c58df50a1237c2219c0070b1e162c3f78df5147e29042c68de90a1a1bec0008589086617c42f594951be2161c77688e9144212dc32c84530a622b944fb80eb10d510ce00087ef0a1a1bec36e86b10d5e152c2c6858b0b1e001c6f485890b0e3bb477288bf2aca558c024815d15ca12dc6f886770d1e50dc2198213094922fe2c6858b0b1e001c6f480010d621abc77284530d5a1fbc6fa8a3f1482143437d85891442271c33b849b1be212dc32c8ae513ee21ae117886b0a411fbe2c6858b0b1e001c6f480010b121cc44908579117e23a44b284a3093e084c07587ef286e539c0098e292ac62e324b2c58f0b1628fc5208daa917f000445f88f58be217cc2f58b02917f001c00088f5128655842c6858b0b1e37a42288731147e290400086d51b5622fc2e948f58b1a162c2c780071bd2114400089210af230043988a3f148204d45bd86d51b56174c45f956511ea37c4318868e917f16342c5858f1bd2162451085ad15de185434784a51be203ac45f494380023bcc23e84751cee59cc76849218b1a162c2c78de9121b1cc43b246a79c5e4292319c1b50e7a0f1a286c50d0b16001c2c7863316f6147c35348f58b1e162c25b94bf15c91bb684a84e9205518ce003850d0d4e00042c7858b147e290435e877303de1dbc36c86d70da637d43118da10c661ba447d885311ea0e6c64046e98ada1d4a319c58f0b1637d451f8a410b1a37a46be83db19ea18cc7bb450d800e1434000463385621ba40f3450d8a3a16342c7851b1bda2dfc6cd8c050ade04d428685750b563ba40fd95cd28a114362c78c0516fe1af43b981f303de1dbc6fc89e107ba369224ec7310aea1e5410085aa82170f744f04007800e042c288858d0b16145c6fe410b8b16163408580070a22)) (q (ReplayFast.packedGroup 6 0x21e49198283249d21f63d7869690f30a3c949486b85064a52434c0c304c5219e69582ec837306e4087813e85e30bc4a604009875e002415642a38bd20a8a3f7c0eb0cee128a2a9c2210aa6168a09dd55102751dd619886908ee71be4a4045d58a621ae2212c425047502de05b848308fa4bfa29bcf1708b512f6326853708b502de25e8403016e11f423884852642475498b80532ac223cc2ea85bb0bea4c9c9918e8b248617fc98f823d05be1a8421f9105052a382ca47880111661f0476744bd88fa10c498640b788fa11c4242877300260084ab185b9016e12f443347738fde1dcc23e8471090a21a405bc773298e00dc23e87750862490c98f930d047a0b7c70584070226017c37a87ff016e1eea434d4c729ce140c43493210ede10f498c48698bae539c27c88690ede21ac92248698bae4904434930a90d74c44434c29529225a123f7c773298e17242dd956300221fba433d321262e2d1c98f47ef88fa11c43ba9243262e0b7c705845908621ffc246930d0f7a3b323bac43d26451dce23e843f22091dbe29884dc8e6b4e8427993768e2b1cf4b53455f833a0f5c0e443178abe0c5a37ac29521191ba629896688a5b172426e41ed88921cac0d18e350a5a22740f6887509251b1e02f82810c0e01fc85996108d830114a6a46af87e205543fc40e381c62e242558b6881c712a407146ad840a0f1a353c54f089214b2352c6f306760e2a296c5a32bae14b232dc28505121c32312c7372d1d185625a89048be71e6c6a445f18a66135a2e8d1e709d24d222c4cfc123c1151e2a391b9233611d48d8449b887210fc24d81d1039e596c3be823b29562e3224dc49b2be216222d6c47b08f246622c4c02703d1126e0ed843f0462126c5c645478a8e11dc24194168a8f4f7423e93c8885b11d4216453d9b3a26b2289c5e10bb61794a10450d88ee120c93c4509873a3ff2262cb8f073636d224ec5c10b7218ea24dcc652bca115a24bc3f702c24284229c6ef070d10ce19c8382874b069c0ee42f9aa3a1a4216cc3a505b202747c782f908663dbc1fa8fdf075e30c21d2c2d9013a3e3c17c84331ede40a4070878907ea1e0413b827f1e1a3edc7ef8359075e40bc3b0874b1a290b6617c917d05b10be617c902885b340a422982d905860e94748445381c2114c7db827f2052125c2198c16892f0fd424b445387ea40a42298497a9ba5a8474884712015114e8148f6f08660b0c7ef83f5193a327c3c4878107a20ebc6578f8f069e1d82219cf6101c110b6208946508ee11cc8da4427a0ee109c84c8ead08fa429a213d05d214e118c83b441d8482025c3dd43d58966338a199c4b329190a9608984eb04cb1a8426641af835e04b20fbc5dd052a382cadd8ec083e7131412941ef835608c42bb81e08217155c4834027845e03240f14007844255a2000c5910002001c2c680270b1e14446e1402f998245ba000c10b03ee009c0038001005e55f46cd81ab10d61de42a386dd0b72528c6ac402f8216009c000802f0f621cc42d581fb0a8a1b0435885f12ac6004c28894e6805f009c00380010d7a1dcc2c881f303de1dbc2c7802e83ef009c00385130839042e013800700021af43b9859103e607bc3b7858f0aee15d4017c5110a3a37245f88dbb16ca042c6c340278b161644003802717e600bc00041b3836621e20d0c043034100be2c7858b0b22371435e877503de07dc3b785170a3236fc6e78b69026a1894a5c4027854a16442c580070b1a372c13285791ba2152c017858f1b8a000435e87750ee61dbc28b85190dba373c2938b690b921abc3588ee52946009c3a888f711ca1c241c6839928d6356a013c47d004d0a9600385910b1a162c6e582650af200bc2c78dc50002558c00885170dba172435786b108b23b92132c6c1005e430400086c12ac20792017c8e9000217c42dc8007294600bc00085f10a1100be75a802788ea3a4a00ac7b30f5e1b72003c001000e1c5401380150f5e1b742f58692802b00040038715005e00543ae87b88047008c29040158d82001c00a95ff000217c4ab288670d4d00be013800700021ed43d885a71241005600a8265005e14442f94015800e00bc132858d0b16163c6f4838d0efa1dec2128519002a2e0c35c82a484cb00bc003877d00021af43ba858d03de07dc3b7858f0b1609946f484250a3212945c180eb211603ec5764265805e163c00387b70b1a14446f5868b0f621bec00086bd04ca0d3c7ea402f800e00bc2c6858f0b1637a43da8dec805f144400380010b1a162c38a8dfc804f001c3be877b00021af435986b1004e00bc3da87b1004609963bd87750b1a07bc3b7858f1bde367c6f682651cb6163c2c68d9f071a12741c995951abd09962c6858f07ba0f445ff94271af5079e3a995ad178d00be2c580270b1a001c3bd877d00021ac42c780231bd1009e00387790efa000435880270a8a081c25284310d81009e00380010eba1dcc0f7876f0b1e162c013802f0b0e079c38a87b883cf37d46ea86bd0f6637cc6d0881d1afa1ba447d8853178e0e7c1c98b7b0d4a3582017c5a7000d009e00380010d621df43bd8023884a005601784a4800f000401182650d62001c212807a800f0054003858d0b163774229800104ca1ac42e885cf004e008c00a80070b16079c3c98677092e126c32d8de102c607f40b39443096e) (q (ReplayFast.packedGroup 6 0x26f401285cb0a9e112471d95e710e621c44f68899114a112c4ad95c903520ad401383b51409112e473876b0aa50ed6204840d276a103c9f5852304d2045450b84e709d215fc9f9920d06aa5852134c117022a285c0148017081610342078b57141a14742888a05175a55f449b8151141227fc9a1895a822f452c134811686071034207888484d3245c1348a0f097208a427d854b089626f418183b50e162832134c115142e2b0c13489fe89f7114c225c917004a005c0668a05081a045450b8cab141a06dc4de844b0af6283c11484b9022e1554385444b925e112c50743b5881a103c43d83b4897312e42588a11022f2b0c4ff4115929e283c43a895b137a168c4de8115122e0c244be411589f604544a7873f004a172c206840f0afa197443d811713391b26205849e8b4718bc2298a0d09f6245c188844b142113ee08a887512b6032432e899c822b284c508894f022a2b0c2944115929e283c5098a1110ea256c08a862f141a112e2068ac32c9e27fa08ac94f0e7e0454291857c876b00942e5811785720baa08ac87512b62834502840d081e3b943c2894f141e22744de89090816127c4ff83b5022a08a411389172c2e24da08ac0e50cde159c3ce858b07e60ffc204840f0b46288445288a710e222e446c84930c0a1d44225869d0d921fec4438115278211ac8d4411589f6133c08a81170f910ed64de887512b610342078ee50f0a102c24f89ff01ca28143c4887b13da00942e582b9035616544a78a0f0ace1e742c5889d07e6007c05a81d903b629e40648917140e08a40a985a329a2229445387c910de0ed424592e109d2472a53cc0250b960ae4764899c942719fc7a9494f90ea256c55b8a0d1426284432c894f081610345d6914a929f2844206894f13fd284e43a895b140a2adc506873f0b9e16f4206840f158627fc22485110a36282450986dd097e1b149fc497393ae055449b489d881a103c394897290eb102c43a8aab14f222745fe8a1094f3283c110879d0ae626f4206840f13fe14a42d188a5114e21c43f688d91c7656fc506887b13da157c2388a78955721d450782210f3a15cc0db873f004a102400b840d081e245c06684b50902168c2c188a710f61fb456489ec913b26f4205840d113921d64de840b081a103c55583d713da21ec43a89ff1586284444ec311175a245a43aca0d0ae606dc39f89bd0892526c44e88751c7612b4255891714221614b2e4aab836e1cfc0128409002e10345558a110f6e2e34066965d0d261a540128017081a10245c680cd0b0a1e14206840f0a92110c1824ac38816103449d4aab937a102c2068311122e2aac5d689fe955726f4334879b0ae6103420785912ae6283443d89ed0be623c4b318ac315552d5e2ba8ae487030e0413a4941928221ec49a4b0393c63acc520491d881210345c64915922a3acc48e47a79606295c3d38a5a96071e843d18a52960310345148a4f2c9e296257bc46927d92bb64aa8eb312c12b96206840f1e552b8e25a84ad14452b6eaf880cc84d3245c2568268959302e42af4ac38816103c37186e113ae3acc5044269922e009400b840d2afa11944ad80cd141a02e41344ab78aee18ba555c51b142529e61eb875492e727b4393887b14192446488831f060e244a488c911061a25ca536c639088924ee33b849e925f57c4b2e86a79ad6243a317c1ab2c0515462b68555149d0c0e48b899d060626f2180c95f0602114e204840d09010c6e18789c08603114c0d58a2f035227c41038199063628cc5028551123603244d28301138115463d5822b0e56154450d84b10d4d1546205840d094e19dc317431b955259740648a35134a0c6c5024453940a580c51784531466154451c855b1556246caf88a6c8aa32ac449d8453146608c40f0812f0aa21d9c112840b081e24ba2a8c7a5222228da229cab11276154455b89f124c653a44ed8a0508a61d9c3d586bd0dae28dc77f8a78956f2814b018a2f0a9e1eacb018a2f0e56068c1f78ab1127615441138ac30b1a559c45288970f92562455b82e5123603644e04ac38816103c0aa815714592ade205840d01ae129c2248a1a8aa315445024a7986560cdc6bf89da8aa3580c5178a390aa22aac53c4ab1845a052c0f04aab9472009c4d283db0cba4e7a229d603145e102c206838d073e0e4451b89db2d520cdc3c28453041a129cb278a1a9553281453cca79123529ee19b845294f30c344e04a6d864a28d2497c6bd0dae28dc1cf892f2d0e28b64ed8eb3145918be51a831113810be62db85c30c5e0be2323c6e1073e5924323870894d70e841ce8b60899b536426648ab87a222aa50cc3d7143129568f2934709d24d7a528c6b509b928fe5478c39061a31a251dd3c9244213a4a0548bf87a21d5243cc879202222fa518c5670ac231f2515c155073258a2510c0e50cde29e2503c2ff2c690cbe2f4832e802b1ac400a49f7984e30745c8927f185926a64d489f717be0f746c049f7879e2f724f0c47508c6497a4e3c469269d26b685f8f5b24ce175c932497192e21a347ca4971a78a1a2c9ec496598d6325c93f908892b311f48b0494388ea118c9dd49219a6a34641858d98920b241418483071585241668c831f155523f62568d8a91f723f447d8309060e2b2247dcab1063e348247ac0eb01ce1162479d4a5155123a63518334917f) (ReplayFast.packedGroup 6 0x46444eb91a8876b19fc8a5840b081a2eb41e7821f0a9607b4083891d016a13043f587ed112e213471a8907178e0e4c48a41ed938a009c183898481b303640f6810714921e8c24a8a2f004e1584a9c88a911ca1a4c4c2861d073a1c320f6c0d903da009c2a79539114a225c71a8ac30e5616343d783ef020e286c33e89150dc60ed20f6c0d9004e041c3d28ac3144607b433789c8876b1e8ca9c88a9114a239445c926d0cc20ed2199c4bf28ed045e37086e31459036644281070816103c08b8a3514a6292c4e589250cfa162c0d180d9096a08a45218a971d6622c44f286af0a32251208bc117066623a44a081a30e5616343d383ef020e102c206854f0966167445888ad121222f43308669094e270448980d70cfa08a444e89c30d5e146449849098dc21b8c44e83111211045e3d381170cce07b4474c9c50622247a08bca531496272c2548116910b045419988850cce19bc4e548858f4e07b452589c5061e009a24ac40b081e1b84371888483db12542a784a903d912561f78107129e34fc51943338f4e0fbc0838a1b1446289450f858b0cfa12cc2a6872b122a167437188ad117a19a44df4107881a28dc24a8a570ac2335c083833314b612cc88a88a5114e225c46c897d13f625ac2f988e892fb0ccc24a840d081e21ec4d0857d12f92686207840d10f6293424a8a570666296c2598a370ac244544528871139e335a4b5c49514ae0ccc52d84b3146e158488a88a5112e041c66b840d0f1223a652f8cab149a38d408a8a268667041c66b849514ae28dc2b0840b081a103c5fe8a2709520ccc526887b17f227ec52f879d2c36229c46c88e9128f22fc01348e999ae041c2078333149a2fe452f85cf0b7a172c20485c5081a19745c680c913410cce24a8a570816335c5fe8a27095228dc2b080272a72229443888e8820f335c24a8a57081610344a3857f149a041c5fe964f144d041e4b58947149a041c24a8a570442335c51b856114b612cc19988a510e2273e172897311d2289a4a3c947020e25ac24a8a57146e1584206840f10f60c0c0cc89cf0f4e53fc00349cf93f6251c24a8a5712d6088466b8a370ac2102c5fe8a27095253fcad34947820e125452b896b19ae28dc2b0840d081e009ca9c88a70fda273c2bf887b060627eca8382052a6a54c47b58947025e0e34a9149cf892a295c51b8561016a26f6204840d2c45041e24a8a5712d6088466b8a370ac2102c206840f14be161ca1f897d114a229c5fe88970fda289c3858a4d10f6580c4fd81fb040e157c05a8106933b103420785491dda1502493c409081e4f04279940a8fef488427391fa892b26745618a27146e173c2de840d081e1254b2e89270a2229143fb8ab72afa293436e8449097e4fac9fc8477136b13cc8cf81db241d1fde4ce8a370a22291428e89471586289c0148017081a103c4b58151026a1fdc5ab92df14991fde4ce851d128e25ac10d84952cba10342078a5f0b0a21ec4fd83d7033a1fda493c40d081e249c526887b16ae2adc4fd8a5f12d60f5c0ce8027043e1fde4ce8ac3144e273c07283f30b2228dc28e8511128e29143fb8ab8924f26745618a27146e1024206840f089226d49db4495933a2b0c5138927095a009400b840d081e27b44de93eb089211ac5268495235127b64ce8ac3144e249c25680250812005c20693b50892293455b896b019a02e48c849bd933a28dc2e780290b7a005c27384e90a3a144452284bf149a2d5c56886dd02a248824cec0250812005c206899d14be55f44de80cd1719275e27391b0937b267452f8b57149a296c51b840b081a103c5d68a27095611249f589b5897e1444522499d94b628dc2e785bd0812102c206840f0e7e196436e899d175a289c2559417278e139ca04499d8b9e16f439f86dd146e296c32c891d133a009400b8927019a12dc55b81db2bbd267652d8a37004a005c4be87b116ae55f4b2d8a4d12d603344938555017212dc8d5497d8b9e16f436e897c93071034207966092fb296c51b8409081e297c2b6865928324f54273941e92e7102c20687c88e031e8c380495baab21682134c40b081e1b84134494f8816103c37086e3160525064e48311124524de206840f1281245e3db8694922b102c20789d91d662872484c40b081e2452474ce3b139d239e3718d7f11d21c22134c6e304d12276205840f136a3acc4e148998816103c4c18eb312e9221e205840f0dc21b8c57642f78cde0bda442ca3d1d66277a43accfd114d21ce1ee80268ff71eac3cf8a588f53087c3d48cb88f9303ac253478987a2009a385c44929351ab61c6951b0aa624022d1c5e920d9154e37783848a530ea4a8544fd875e0cd4a2294ce899f163c2c684ce87470fc41f683a28927124c4c444fb8f3a266a27ac3f9004d12e619b838507061e0c3564495956e0332249c65913190186303806088971e0c3b043b58c3a1a42134c9e91d66291a0b7c5cf0b7a172c2e2840b081e054c0b7850f0dfd045e2a795e6804f045c0138115881610345d6402784d2283c2c58117022a285c4de83f3081e27fc294866f01ca009c5068bf915ca0c0c4ad854b140a06640fd82210b3e22a445288a7111621c43e487ed092a124c1da8a0902ae13f40ac893713ae0244a25812f038a11ac27a43b58816103c759851912e5009e134852913fe283c08b8115142e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed603285cf0b7a1b7405c81f5020e1e6403d81a31466159c4af8409076a19743a589a52856460c0648aa8876b28cc17bc02704d322fca669538834728cc0d184090f124df20d1c729081a042c3c493928217159c22f846910ea586a03dc10703ea15b417b807b004e09a44a7879904d258dc2f689e280f7041c03280b903ea0bdc1da8ab70b9e16f436e807b0216009a03dc56d0d8a1e6439484090816103420786e10dc612544ee81a309824ecc03d8914821715b436287992c6e23dc472968d07261f944ef8515021627721dac56d0f32221c4aa86ed004d0bde17b83fd0816103c75981f50ada041c3cc872901720fbc29d8ab712c2163c1da88b90cc2102c206849f12ba19bc4a9453b8816103c75981f50ada041c3628799004e09a4b1b8a4111ee2394b13839d130d0bde1fe81f5020e02e44438ab705ee253a260c40d098255d444b88f127e611d43a844c188d2117ca0b43fd83ea15b408386c50b9e16f403286dd081210341fe93ff27ae11a4a0f43fd881e07d408386c50b9e16f403286dd0812161448e81db0f1247da1dac79911e20ed2085c56d0e521024206840f097e042c9e893f9112e11a44788750876b58dc01342f7804e09a6394822b115507d6032840b081e0bdc7598a47017225b40838a39064607d4527867d120e12fc52c889b112259241da41f580ca28e405c896d0646102c20782f71d66291c2c781f5020e09a41f78ab70a76296451487a30a810c8e2a5862f0aa10bde05c806512da28e417b8a59156e154403280b912da0bdc52c8ab7149e041c1f78a3903ea27a41918a2904d238d444d889107f90c8e2c68269081610342078ac313a6297426087a1117a224c199807b148d0bde03280b912da07d4083826914720fbc205840d0b161e8c2d08a4f0a9a19f452382f7114a22e43308323093e28a2191c54d0cfa291c17b83231149168608387a30b16019405c896d03ea09a41f7862f0a76152c51485418952167445288b90cde274a29dc065017225b4206840f1dca1e1436444c18cde19a45148ac314b90ff619982088647225c71a42f78b42089c28c894883eb103420787250e563b9452741c78b220bda05cc1c707ae1ca403281b703ea161417985cf0b7a1b740838025002e0ff405c8453123a0334191965d0fe228d447c85f288a702d448e40b9838e0f5c0838799033a28cc110899b016a02e21fec7990812103420786c527fe506c9eb875308d613a466388f88413144452341f584121ca40e3c02703ea071c0328a3905e6041c0b783b58a3a2522179c5730ade28e2104c1f5020e102c206840f07fa08243c1878b0a921504103854b05e6071c25383b517a50ff6206840f0ef2169c2a04209881a103c10496030a921e14179854b038e25cc083891d076b02d434a83b50f320c8c3f888f90ea617cc3628a34876b01941f7810704d228a452e85910f42199c46787ed06471304013420984120bce0128017036e033448e420984121654179853b0f2a20dc5e6830485e707ec2d581f5836e01942c381c70812103406cc6cd27224dec233939e817301940db858708a5019608380d915ca152c03282f3064607d405c4323816a009c10f83cf073a337a179c06501b22b942a5830303322d5c08382f3016a009c3d283cf000e261a179c0b901b207d65e9830280cb02e406c8ae50a960c0c103840f17f22d5c1f7810712ce257c0fa8065129507d6205840d095212844ae40658f46167445488b111ca1e8c4438199046a24a41138065074207d43848f7b0d7a13ac4934235840e5612032c58b0816103c03286af15d902e605c840f01b22fe435340b981b20c0c1038b570816103405c84a103db2b8c49184a9123102e6083884d01b22b942a5830303322d5c013821f079e02e4097947312460c7c4c340b9879e087c0f6802501b2005c2078bf9019a2b942a5830303322d5c05c89232856569205cc409081e02e48c441ed81b20c0c0cc8b57020e28cc48d87a30c2a071e1e7802681cb1024206840f27724fd4274921081b307b406c87b1004a005c205840d2afa03942d5965b03fe08d406684a1038e257c4ae890f0aaa112425693ec838f15740e3891b143602e425691aa838f009c1e7855d020e173c2de85cb0b8a0ff40b786ff130624e20b7c7a5073e0c8a072c3b50a960364abe81ed0812103407289cb12a62b0c4df8e3511421fcc01384c1016a2e32072c3b50a960364abe81ed07de041c0728969110e2b0c4ae866f109a1c72072c885076a152c06c81ed034616341f78107004e1e9410f83cf113a2b0c1fe82f3143a38d433780e511421c743fc87f310a61b7c0e38bc70a3a05ba179c7a503461cac2c683ef0dc2241c4508849107e22f417983ba87fb009c1e7821f020e1e940d1840b081e3acc28a89e707fa21443f88849038e38d409a8938913b009c3d283ef081610348a58bad144a19bc38e86e10a22290a442c3b50a9607b4395858d07de041c51a81171586286c71a8849138219bc45e884d8f4a009a1dac54b03da041c205840d0f420ed408b884d0cc2199c24f8a1a822f041c205840f022d21361f7840b081a1c7450d8bad13820c4448d43b5820e1e842a580d92afa07b4395858d07de102c206840f076a221c42688bd0e3a21244ae890700f62582426c40b081a1984333849f12b90ed61da80268f4f) (ReplayFast.packedGroup 6 0x1ec7a9801f158602ec36e80e5004a21ec55b89fd13de1b149d9845f064614742748151242d009603d8f53003e173c2de80bb0dba0bcc0728025020e103420785850216045c23b813327f206348d34133881a103c27389b4822f1024206840f276e4efc3628a4f097e0822085c0bb00f63d4c00f85cf0b7a1b7456181070812117c23181330d8a4f72012c0250812005c20694d3022e5974af8845f019a4652072c07b01760bcc2e785bd0dba3d4c00f8ac300ca041c204840d081e039443d857d1602045c362845f27ad02ee7a9801f1586019401285cb081a103c05d810b01ca21ec2bf95c903da068c06482b483471024206898a81cb27e425489ee817702ec00f8f53004a102400b840d29a60394abe965d019a468422f919481cb007c20480bb01ca117c23193d481cb2b947a9801f158607242548a1f00ca27bc05d807b0052005c206840f27ea039408b84bf06aa068c50e41c99ea62b0c57280bb00f60194014801713f2292451183191306039408b8a4106aa068e28c961502a102ee03d854b0ac2155405d8ae51491063627481db242d045e204840d081e4ee49fa84e727fd007e00f807b00ca1024206840f276a4fac08b8413082a13a49f9920d06aa0d7498b926b27124fc416e880e822f1024206840f276a139c9f5401f80f6019408385cf005216f42048017081a103c00f811710f62d5c55b86dd13fa1b149e4940b09d207d49104117803e3d4c561807b020e173c2de81170dba04cc362818d004a005c0d1965d15b5068e204840f0b0a076c51d418d88120c0417b4133949e11245144117803e042e085857b03463d4a085c0bb004a005c7a9965d2be203344de40bb9ea601ec2a5856f125d007e03d801f0a96045c57282f2803f01ec0328107081a103c099887b13f21e8c2ce88a70fda042c5fc830312ae0664110801f08d657640e49485126a13a4279851913e613d4b17401f881e103443d806517f2255c110830303321cc408387a30b3a229c43787ed1152222c7a9807b003e4e7435e84f7026a24d401285cb0572009400b82eb046a033200fc40f081a21ec4ab801f0812005c4cc962d2cf202ec8b5848b05960722085c10700ca103c206813310f627e43d1807b0b9e16f420486dd133a27f439286c502164f22099cf5315863d4c032810706321e8c2ce88a911ca04cc4f78a1f031a15fc2be80270e660c6c35e96a913b21b8c1c9870886371ccc9ce418d820e1e8c03d85cf0b7a10240c686dd14521b14393810b27ad063603289ef1ea61ebcae14133820e1e8c2ce88a911ca20bc0998f5300ca112424a89f5031a277c18d837312c60dd439987af0ec61af43848393004d0dd6083849500f6293c1ba802686e701941da89f48637277c03289f5020e12543d1857f0afa5854013832b24da0e4c1b9828313090636032844913ea04cc0c6839907fa15fc18d857c87fb01944fa80250812005c20683b5019a588a1dac1a915610e6603289f500f6041c2e785bd07320c6c36e857d149e1b14a084399820e125403d8409081615fc4b18091088a4f0c30e84e72a310c6e39996a8831b1124205840f020e12543d1859d115223940998409031a247c0489405088a15fc30e831b0e1906362248027061a2712099cf5300ca2b0c0998939089224da099c1071ea62b0c18c807b02660e64224818d12290e66205840f2556277a18cca490892288a099c10707321b8c7a9867f00f60194204840b081e1e8c2ce961d10660c644548133105e239447390ad0e12196c41185d909d613cc3e08e8127590c8e206840f27f2117ca05431b804e041c1c6839d1202449c0af8ce8860311ac9e442f78812103c3d342f385e615b4191896c83eb14740a841178ac21554524407b80f628d418d802680f701944f8807b14721ccc3d78027273a1d9435e81a30a96041c3d2806513e21ccc08b857b2d5228cc4ed953907263d920d1c7af004a102400b840d171a033405cc2e50d2901ee013840f081a01944f8887b145e02e408b81070f32173c2de873f0dba01ec0d181f51586286c224895f05ee246c25693f085ef0fb45618a1b0462103c206887b145e156c393858d138219bc45c88f12c1e0f6c4d280c92a96126c08241f592be1024206891d146a009c192891b019226941ed937b2732117c9c841a3817201944f881070f32173c2de873f0dba01ec207840d10f628bc2ad8025002e06dc2c28453123a0334b2e8a350f52009a05cc06513e2041c3cc85cf0b7a1cfc36e807b081e103443d8a2f0ab628cc2be83010e02229c46c88732c1d01ee207840d10f628bc2ad873f081201ec519857d09020c0405a819f10e6001a03dc659146a1cfc207840d10f600942048017171a01ec0db85852cba033203dc40f081a21ec5178659146a2b0c50d8449081219745c689a512be032448d84ad27e61d2c9c44065820e0fbc05c81f50f3201ec4af811700ca2adc517855b0346196451a8ac314361c7433789c0834707d403d80b900ca041c3cc81a308121e249bd41a392be2adc517855b0e52068cac4889711e2251a0d1c45f0f124e62032c07b022e02e408381f50f32173c2de80650dba28cc2b381a30d861afc1da82f70ace162c4af890b0e520fbc1ff840b081a103c32b874b08ea11a4241961b114a0c049c5937f230a225c45c81db2b12180c8f690550b69)) (q (ReplayFast.packedGroup 6 0xe4c0cd870528c62d6a3d3c8110c3a149463887e508c21e9c21347e5840608440cb80db00763e742c98597007e176c4198e3f1cba0a1c27487e50a4120ce01f82030422065c01d85930b2e016c14485210df6536c46187d310be0204481817509d23f2a3abc11102261d5c2349096905b1184824842690230d643c3c77f0f0e1d842309017084d203e7698edd08d23bd23fec5e51ccd1fee72594a11ce51fe6007957e8c9f0a6c32747a9806658fca5b87a88fe751e43d447e58df657cc20b47a98066017413d80808f4f3e64725478988c23e64213476b88c23bac21347699d1a03dc7e347638ec600fc01a8e2a8ec73b4c0188e4a827700fc09d47598e42383a3a9c6a10d461d4c79147578b2e16547cd8f8320b11d4e5c38f028ea3097c82782891c611cae01e8fe48e4b0844101871729ea110c0cb471d8d361a8435194f11f4911ee097803888c311ec230405b80ba017c02d44858d421a8c80d8b871f251186230847908da414a230d06908c2420223dc5950b3252b423d8479090a3a9223dceb708f6420238ac0eb2b021292385c7af0d2915d62ba965a8e133dd457e83d115fd1b9e37394768e030f447b546ff808657ba376d5152b5609c2366c6d90da613ea364c7af0b3e1a52361c30d063e30e2360c6a30bbe1d2c32286cf11aa204c41080088997044c27484ca855717a402084e705551afe12582471326546c49645f382aa055c2f944c1ab961302038c071127d1ab60da8714856b02cc32882b48d4f16f43b2467d845a53ec0ee466981de00aa330c2b11d7a13ea32dc79f0cba0f6c85c46578196030c28a464f80be03ec7b38f008c8f528c2dc95648c5f313c21045c78b8e183c30680750055188e39887608607303c0f58bd685fb19bc17e41eb8f4a0c0c1c986e303d514be052852e8c2b528c43d46118f161df439145f3902201822f8c611267d12fe25f8646802f005c82342f9802e0be22f6c0170d81068600b81a08a17005c28541b3802e06ca1d2c0170749174e00b94a8834f005c0d345cf802e33022e5c017252d171600b959a8b7b005c8c045a1802e45ea2cfc01719e5051600b8144868b005c1a2459d802e188a046c017011915ee00b96528ae3005cb1d4149802e05222a9c0172b2d154600b951c8a83005c3b4425d802e097229dc0172881056e00b815a8a2b005ca21402b802e00aa27dc0170ba507861ee8f1b2b5a078227bc24b048e0ea42a944f582221a8c3fe444f81c2113c10b44c3844213ea260c55b0e1512be0208ea08947029c596449b875229ea24ac6b70be110ce2ee8e7882c3058421944938f563d5a245c0011dc1114e00090128893000472b4415800241ea209c00120e9103e0008f9e881b00047e2440b80023c72204c0011d450ffe000907e87fb000482843cd800241c21dcc00121090ed6000903887330fc47c04377843659fa1bac411220d0dce77c823a86670e7c50a43278b1e514a191c24116150c6614a925086071e9493643018f060e2a17bc0b722e10bce07584a285a3055cafc427d8f6256da134c79d05a108d60008fea843b11b48944209848a0924173897b041228044c7824920d6091412488d324b90826500898f13760f341ed89b703da27420fac7af121907b612582492a3d021e00b823303da021c04695972bc907b600b81052a9a03a4acb41e18eb21dac3ab41c98436524c1dc41a38f463d7a017c017005d06361e383c30c9e407a0bbc05f0c0e0a0419341338c02177413e862a822f07fc10381e0822b3ecc88686ab2281042e2ac85710aca37fa083c221043e087456340bb91f630ea032cc79173a318c93f8c7c804f12dc2558a68802f284c00b401f8bca105a00bc027003e005c08581150176279408380650a36290c4a28a5302b2089c0bd87e3105a593413089ca822b045c00b410b802e147c03b8027003e005c083851b026605dc08a810b144a25144f28a43146a294c6b186e7044e12a42b0859f115220bc140837682ef05dc4a28079124905de03b810a8267005c204840b14da2622013c0170752102c2078eb30176290c032894502ae2624013801f002e146c51a8a530f560c7c38c892512d20454512813302ee01dc25495a88267005c106813282ef08bc0844133aa7600a205dc6a9002d01ee3738332803f009c00f806512560c1c49840658a3e005a00fc0170a36019408581330176007c03d89e4817701ec4f1401f8266041c05d811502ee089c05d8115003e009c1c889d513b2276c4f483d10e5212bc2b18bb082ef089c00f840f004e0e444ea89d913ba276c25784c32a6a277c5fc8954826702ec032810b022a007c0b5840f06d204cc013897f044a0e6c4c4889912f2261c4c084af098654d44c28bf9129504ce01387fb07360194085801f092625e44c3898d146209a2085c0170812102c53640658176007c0b5838d002e009c1c8839b0a3604544bf8065113225e44c386ef02ae042c08bc6a91311042e3d5822500ee12bc2d288a9114e1f9c46c817708861eac11280170812103c0728981131a0f442b187292c0e1d5434493cc820f145c00b40e58f5a3052032c39100c902ee488802680f70e44013401f804e0e4400f8065873625d200fc02707360eb400f40298dde0e22012c79d2acd007ea9d8979066e1ab200bc065020e173c01485bd0812005c205840d081e) (q (ReplayFast.packedGroup 6 0x11ec91284ed23f911ee27084e3240911864d7922a884f1e8c856945914550e8e057805a80e3116422b864d0a8900e601c807086db00e437f436b807217c217fc039140d0aae01c8a50850f00e477842558072125a128c0391b05085e01c82fe842b00e435a4211807250da107c0391175082e01c8aee840700e4b1040638072018a0cdc0390e5d065e01c94ee827300e42a0413380721c42081c03921a1037601c879480b700e410b402d843e0f3c016953080770c1c1848ac48073016c01c847508be41a402d803908ee11d484c8eb68073016c06e86fb007241cc7ce8fbd170e421c1018ee28073037437d803908861f1401d84392076016c081908711de43847e382871cbe536c78f88c30a4a217c2748e608207037437d80390886016c27386a119d6528429280411e3d037602d803908861f142ed85930b2e38047718ef70f210206033957e80b7016c21f803880b7405402d900f08c640b202dd015213240b423e8e948073040c09c808100b60a2c08181331c9600e404082a308d6037481f8e54826704cc081805b071a11842138ddf29ea389c21e847b16bd00e60818197025e00e40818e6b087a392c23a8e588267040c04086fb03361c5c3e290e10ea239142ee81331cd6231416e880904a1066e37d810300b60e343bf878d1ce61c8c21e8e4b03363ef45c38e2b04071c74675419b820639cc72e80dd0d421e9a01cc03902731a5c71341038206016c1c68461084e164c2ca857d027210f47f4820e8273040c02d8081052200cc1c682030b46201c3e98139033605ac72683a283371dfc2c9878d0b3253d4391863915a6421a09cc05b01020a442d1880511a20a8c2f485950b261184213857d0e7e040c1c6877f0f1a16640cd84f3027205aca7a86fb0e4618e43658ad30d3653c483941398b46201c3e985e900661da4726903d1f7a04e476b42038b2a164c23084270afa1cfc081805b01020a440198597206612142f38255100e20143e988d10d961bec38185210f8a05ac21b8e4d200d066e35082aa8207040c3c4812f0ed6066c01c8e951d6e11d4752419b8b2a164c23084270afe016c1c682110b2e1c5c6748520820711842138f990205065e101821100b60e340cb80810e4a53d43e290e11c0e1bec01d872a820711842138f9d00b6020414885930406082c2ca81030bd215fc0db81dd2132203c0ba87572479040e040805b071a3b4c39281750e0902060408e3100b60e342308427042a0844101859903360dac0978175032e0db42188ddf1fe63c5473f81031e323ffc78f436d8df63c443f287c50e2e3cd43a98cea86d7066c37d80811c623afc315836d0f8a1c5c21e8f351e221d4c2738fce833702040cd87c50ec63afc21e8f111e3e11dc1b5476380b60e34761419b80b60e3410885930b2e080c0cd836d81021874097803906d71dac73f405b81020dac1b68f11087a016c73f87a900710db602d808106d639fc718836d0ec61bec390871b00723cd43a984f31f9d1d8e02d808106d639fc1b690b10fe61784797436b80b60db423084270ec60dac85890488fe753d40b584770f223b8a1b5c0330df61c841b547a9825e20b23b1c05b08c2109c3b1812f20911d8e02d8e2706da38ac01c818f0e4253d202dc05b0d2f11842138ddf1c961dac7158697010238c47228763100e0b3c75347638082217cb1f469789e613a47398f9d1cb9016e040836d0d2e1ea43e2803b08c2109c6ef85930b2e016c3b587631c0e1fcc14a85210df63d0a3f9cf1108c2109c2c985970b2a14842be86fb0e361cfc3688f3480b71f1402d836d010205ac0c787631c0e1f9414a8f4121791f9678885db1aaa3c8c7ce8b871e6a1ff478147a99e3e11842138ddf202a17a439090b11dc63eac3c8cd5520e63e745c390870ffa3e8234bd09908c2109c6ef80810d2e39548078f190bd21e443e2803b00b60a5485e8e83100212dcb4947918d2e426472a80811e3210dc81a805f01f6282c1678fe68d2f11842138ddf01021e443bf85930b2e16643d48697088a54f47ec8ad28f5311842138ddf010210dc22f8e4b1e22401c02f80fb1f0e282a3d3c0811c62392c02087fa8ea302043e2875121c11e1e2dd863a8c573c8c7de8ebe8747413481985e90ed10db61b68e3f01023c1c1d18fbb0c560e8c7dd812f0e4a3f6c279828d054518ae09787c50fca083a1d1c461084e10f42188ddf0f8a3efc7e38e8d01ee0c621b6c0811e0e38fc01985930b2e3b2c1b6852102d618ac7dd83a31fb61c1421b8fbf0f0e0a3472647878f9a200414685a28ed300cc76f47058f8a43843f990bc8c571184213843d1bbe00e474643a388c2109c7de8fcb0d4200cc2c9859509ce007c15587a910c21cfca2e87d50b02017c0ed876900f90db67658fbd1f9600cc37d836d0e2e10f47ed8fbb0d42451a1b6c03306d71f1401d82951e8508fe538839d14cd066e0cb852081bb39cc72e84e71c9502063c380810f8a20441ae872481b70e745f04081902218742928c710fca118421380811f323eea040c2030422204430e8c71032e14943f287a71f3a0204a63901a8103036c144861d0a4a05d402d803101021f2c4058dbd06d603742eb83531f5d0376089840702ea036c144805b006208fc01d84610b2602043e587d10faa202c3dd87dd106a23146de946101ba04dc1d1862b06da) (ReplayFast.packedGroup 6 0x12fc5c88d9b184902360c8805100f62c1c60e8225185a0ea461586930c3a0e3461389f7045e021460f84a91a4e1ddc1e88c231142306a03dce390d25014603d82330b261a4c0f5805104f21afc307808d24961c9c2978f208e4f08cc06246bf8b2607ac03d869300a209e4354816b03221bb449383690d7e08ccb0b95851116238c43a821700961c441c146ed8cea438c14092328d4b08cca8a408d848e1a4c03d945f001e006400d808c8a831ebc3b241eb83d60e9c03d41eb80f614741c686930c3a1aa40c880b903d50fee358812c83d714640f58cdd196a15020f5c1eb2bda0fec1838ca9195a326c7da8ca283d724bc0f545419966327c66e854119a9014643994b51372014233ac277051a0a2c875405180a254822c9c09100f502c60588456818b1494138407b818a2f34082870b0cea1bb403d80c5179a238c2c9870a818b03145e6810511c619d403d86ed0b2719d4339878b071623bc352824b1fb2109e31a84fa802b3acc0a8801522d10316349843d01890ace2c38f5d051a22fc897837508c6448a062cec5122e1ad434986310c6a2f34471810500f60fdc182859310e6064413886a50716227c10482b3067213ec32980a90056031421385870ba721ec87a827721cd109e2138bbb0ad2159c5df4427ac8a11e423f93728363247c676407b8eea06c448b86930c3a1dd403d8191164632cc66e8cd91c1a0a0421343ed83220cc20b1c1670ba501ee3ba807b0f5e06c434a407b832224c403d8775032224a418395ed17562c745908ca280f7058c3db8d9b03221dd439389310a221a4c03d843717fa0fb418395ed1946329c65286c5097d058e3ba83ab0d2618d46648209045e148421b8443020a0424062857b02c61b74104872f06cd1dd63d981910c721dd2498c39b071e2c7a497c91f1ed501ee6568cf119f232fc67f82612a9e01ea496c4d5088924a64948cf08f3f051c0a7802a8e4f1e943cf8d0887db0fb45948b1d16622c945998b2b164e163c37087a50cde1c9c4a6492ba732461c2419372925333745988bbd133e3422492c47508fa460a13cc0e1124a0a1413c8e2c924f467466e838f197d05360a69562924b038471e827b1e09248e4918cdd07362cc2491c39d07422c8a0f5ccd91952309c65d8d0304c207aa48fc5612151247688b828925351cbe0a7872e9237153c2b48ba09203159c480491987ee14ec015805b024e0e2a48acc6f072a355a489cb1518d20e44625491198c60e44623490f98c212a4634490d82060542485c5690ac22e721b5c44506d61aea484cc890aba2e8a483c2110db924062b98ba291ef448488b90d51e7a43fa347c7af0d1e1e147fc48f1974e2e541c98b988a9b153460548ef87120d2c1c548e988c6468a473c53b02b60eaa0a2c8ff028a056c597475385121d4a46cc5b70b861b72469d2b7118742ac95348bf86ea44aa45ec47508c64dc245dd2a108d24ab245ac2cb22d50b3645a82cc9173473c96192db0ffa4bb245ac2e1059645b2166d187059a4b22458c6a324f51b365c58b5a85f31ecc17c96590d221c8c33986cc82d31be40b4838906961dca456c45508ae16e400880d487830fdc0b486f900b60f0406e48ab98a231bc1c98c98914305a437c889f866e0e2a44ec2331092548244dc709160902e63d780b891333b5404148939a8a2fa2445c44309a1221e3d4838a910b194c27d487b851a0a0491b487581125642439c5ef295d0236046857b2a99214e3d0870c909b17942f48e33250521260a681448a5f012c297414182ea05022e9c0bf0ba520fe10b80d2906f14941364835874e5652419c39118a120b65d48c6f163632644a88c92902313bc230480f88c213cca844007833a001a403c04d1e9d1fee27484f323651fce10194e68fcb453c8ab84e722a51f163e284ef09e24d2a3e2d34509e64da23dac4ed23c51ea637b86f309f51e5625987948f4f193406e4795896a2b5a3c8c7b50b551e362dc82b68f1313cc27893d48e3f1c4c38f80dc8eff082412e82d28ed7080410981088ec708b40ee475796b204fa3a8c1810312016a0c8c1910ea217bc15d8cc906291cbe0a3857a891f31cc29043db9e423cfa1ecc69917190396169878301c90e0610487af0b7a1d821a3c61707010b5e10487af0b3e1a42169c6d70f5a1d82167c7830ef21c8a161c1d903a6016a15fcf3107b20f6c5d442bd868e13ea0c8c751057a0aec0c882bf05ae48fc15a927124f2117c21e926683230af415d925d24ae0b0c91d8463056a49520c1c1910306016a15ec75108860b4c16782bb062a3e8c15e82b527221fbc9cc9645091e1cba15ec2d3057a0b3c966475380ba180477347518d263e8a39cc45f26f5123e247843727091cbe7b98c608e573b141e44725842e033a38ec3390af51c4608f802a8e0b0fd419e821700551bfe1c486b58ef61e2c34a4697955e0c1c563462bacaa597a2f8c63d1169150637185408b330c841858d248b2f0c2418f8d1a8b2b04b42bd418786960bb20bfc1ad00550526025817f030e085c0a480cd039e018a2c9c20f15e515061308397204113460ff959e894f4f4c21f914288a3114439c84d1094d0526104821700960524066452580de01ac02d44e3840e52aca1786790949132e35084ca87ab12ac1ea44978bca555a242c29b0c023bf223dc4f3113e532c00f446188c2)))) (q (q (ReplayFast.packedGroup 6 0xd8a00ac00700a2245c35a8673068a0e2a003c6930c72001c0a2815f004a1a4c35a838b0c1e1a92003c14500a2249c06380c1041214ec01286b507161a4c3188bcd060a3b1413895e106561b241c683c7019202d40c8843d002a0b9c1ac8357000e093c5dd961f0ba63f8c254858725c6503c9e193212436504427986c0800f3b141e3829f112a0bf42c380072c3e4e5200ac693028a014449380c70182082429d80250d6a0e2c318952f179a0c14138801b09aa032417184a3002a1a5217ec76d05fa36cc6d887991ade36cc6d88be91b2e1ca40ce81350d8a5632003d61f0a2a001c65a879d1b710cae1c396a50a750ace366886a853f203c41640078952001a012c6a900490726465865e804b0514012824b00a20ce4043418789ca20449e840818102213c4618281117d02068978bb5050222ea012c051004a2ff40a286770d261ad43f7808109aa0e240fe871481030de41bd88ef113e597c173402580a2092c04081450672031c2bd80c10a76061c2e686930b8e0cdc19d80c9016a0cac76286b50d920e2412f86350aa213ec34a8797004a0acc1a981c90eca1a543cb8ec5112a2eec39785a50ba624a4452829f1fc51d9621e89368567092c1958081016a014406480c70182051429d8187066e3b1435a86c90712097c19c86930b9a15ec2e38305067618d42a884fb0566009214fc81b10e20a7a159c43d05ce1c9c15941c9912a1b344a284a90b4a229440d8871053e251c6858bc31a4a072459a40079ed62f8c0038d6885fb0c1c3ba8765033a343a012c24f105a2254480880f10d60094452881b10e2243c254894b053f0bf4adf829f088e194a4a5cb0917260724618490f962231540e48b9a901f24044078f6b121e314c6d18b98901f2e8c6348c59033a203a48cc2b105cd1bfe889828d24990926124847308f24d222e6c0510182092c063853b07ee173437f418780a20204125814506f21a4c0c383390aa610dc4d9484f93c2118c146827721e1061e0a2837906fa0144060824b018e03fc07e8875123102060c38145109e041435a869301020e220c3c18700a1173612580ff01fa019c2e6805a9293342c69283d71785005600a8520928f0e741cd8b3a928b22746c88be31ad207245a9489d873a0e6c5b646cd8d9a0e6c1d08db090d731a4648839f16290cbe926832f2681216e147935883cf1e640f345c5ad4a17122e6c1270aa5157e42d865e84934d6c9a0847f26ad051605c869329c221ac2e68051124e03243548b75153e22ac48088f1018e030405a86931d8a009445387ed0abe01ec47f8233088610dc182814504920f244bb45cd80f61aa4028892711fe03040648693087a08cc22190a310ea238c33a889d0b0e173412294a31eb921ae435869329c2014449380c70182032403d843d126e093c762820900a218c4a978443086e0c144718b2f057a00aa49bd33b266e11d499a42bd84120af41e4486b80a2249c349893705c65384064807b088610dc182893112822ff4395886a9283444c1409294927f4d9c9a2847526ad24de34994e100f624da49cc12700b524de22186ec926b22ec95b4931a21e0a04946492f867e0f12494c5d317761cbc692935b0e964d72493cbcd020924464888b12835f14c40d74915a786486c279941091430e6c1c78b40912708242bd488b97da0e5c5e8486b97761cbe2548fe30ba71cbc2e9430390d64d62127c303049d0e4e6298c4107263172442c91516c120ce4198b1a80f702e403d86930e423ae2397c30707ba0f3c68a45d3860e2f041e88bce8607304c1ee83cf18bd093e5d4906f173101ee349805100f6093c7bc87590e420eac39782e329c20d2c10481850c3a03240c8867f01e610dc28c8305010e161c3758bbb0ba6224c43d83028e5f014421e80c90466562c02882e70d32161c159872e86072f5c5d18bc904c20c0a43dc56f0ae637923bac775101f1d9478d821f0ae6575219ec33d078501eeb0b807a8edb1db45ad47b399262c5463c8c69133e2e8a3bac3071a8d1db658a8307166d1d965e4830717451cbe6498ba318d20f7406c42bd85620af41e34727acbe1894a7e46bf8aa2221228ad61f1ed5093e05c824e88d711ac8648469219911ae241846b2265093e349861d0a2a01ec2cd838d00a2064433f80f32c2e02448518631060a0324352843d086e14642c3961f049e0b8c39585d30e4e304c3d586bf2a721db45f04727ac3e166c2c3872722720a0495947278e4e12a47f14727ac3e1eac183953917c212a44548d2911ca57022e9d38122364a740bb92ca849f05ac2e982e70d323d74127808c8d7f2e7c1ee8c868b27542440793cb08c1145628f807a8663145428180748407080c15541eb851a49f2046c375225101460288191011a25bc0f582330122561443a88e301ce22720f5c19103d6164c0c88331122d164e349861d0d5202340288191183a2c1c6168c2b184e159c1cf870120fa306c36f86e31d8a0b5460c4197a27205d490d408d811a065c05c8592832f08dc3db887504be0384a8a957f234a065a2c9c38d00a206444fb822f10ea0234297d57f0d250236046819103d70cc4385408d811a07ac1c6805103220e9c60c8c2d183a30ac02881910a3a309c1158fb5184107ae28f808d817201440c8807b185a0ea46158799160e307404687b70a22308461186c51642) (ReplayFast.packedGroup 6 0x4d9a1cac79d07360e546a6479d96960e3c59e472f952a2a1c1e88a848e5747c40ba911a8e4718e413c470785d6597c19f879c891f4dcc9c48469273109e613c848f11fd09e613c86928c5b1c1c74042bf83b6564a13cc933057e18c431a84370d6a0824073815f0152148413c86570a1e2d1c29886730e1615f213cc0a90d6a001c0668587009a1ebc13c94570c591bb63e291db0f6a47a215fc9331d8a21cc37686350c62064449b8c1d07da1ebc15f8c2d07a2306c40e961929fa057a1f6c3ed0d2902b6056845a857f0afc4fb4715870a0cec2a84279800e084c13c8fc3294e0732389cc57098517462e893608e13081c03a4707a93e231214fc217019908fe11f839b053d189644e8b5285630824312872b056213ea369c27f052e43ba366c147027119d63d18707152d186e636830d18790a2e145829721c9157e2f0855f082d17ce37584588bdb1d2c763415f82be4d246b893408b5b1c2444d8b61079e2d4208dcbe102351596442884f0d99158e0ed80d0885710ac03a40ef894a03bcabf454d8dda19d474d450d94c22a4c1cf8a8689c343a4a70444f806a01f2216c5db0bc24daa081c1032c950fd69ac9113052a49321bbc5252afd042e08585630a990d7e23b937a8237046c6b983d71b710b16658817f078509866a98c6b04c234820f4d465085a07a212ac4b71a75091e279927a840b081425a8ac0840b23f456341e98b5a4f5423e9194838712ac25b8ace836722c49214199a4e6139c93d417d9ea2143208ec0ff232a07048a7411b97c22fb207fc1c3037a47fa04ec205167d024e1858135100d005e2218016811312cc5dd40438366152200bc43f1036005c10480890086164c2a980c9013a146c07e80ff012610e4003807702065134070823b0616350c3c7880709ca40dc83c8377050617ca049c017000e08242c98553019210e407e80ff012603942c3811d04b6046c369830b1a861e3c40386eb026a1594272921a823b02d41af4093802e164c0648439000e01dc1c6871b0e26024c12d861b0e5e0c2c6a1878f0926571a049c0170412164c2a980fd01fe02d4162809282371c8c2308362812711841b24043813a005c0218067012603f407f82470236154c08e82552cc904761d496648237005c02180670b26024a04ec43f002e02d403b881b000e022407f80fd013a07a40cc96650e2a032406088ff06161e3c10485530bda047408d81031f92201c22783f505b23f0c7e884e102fa1a34141819d18b507a61d58199813a082400b881b01fa03fc044800707ee040c2a981e8813b005c40d80fd01fe022400380b500ee22fc46596650b260324104830b0f1e23fc2a980e720020d7c1718199013a11820ccc54b100e05f409a8199033a47148e083c31b590d7e162846106bd232e45f80171036022402185930182128c10486f70aa6560c0b048bf917e0eaa461c03f2aa522fe40d80170e2a0304064838d01fa03fc0038043016a01dc1fb820911ce016c0cc830b0f1e201c2b7817c8f1f2c3c3c78b39060e2d72451c4a919c9164e00381e888c3048c49c41878b26118427881868f1f0c847b447238f1e1e0439148a1968e17243b7464d8d66116a099c6490c9a04cc24e450da4c214348ae46a59efe4fa2047cf97011e1a923d3c4db0a891ace32487a68c5b18b4359487b8a621362438cae9096a12cc548486b85320a2c93b485b845e552a42ac85b24991f5e250849f03fe083466d4017887e005a174cc53061e30c2047cf970fae13bca0e4017971a206c0448439011e011c1228bcd17a607a400b82ea811f2f341048439171a02ec047808917a60ba40f4484f87360e3c5a442e985d2005e34c823b0f0a005a1c8c3911fad20ce3198f088d67228c06e430b8d660c2c1909088905b158448a44e59a862b4c42584e5095234b240dcbcd01750f661ec82ea902315e40f246cd906622121dfc3bf1c6e0d22284c52128d6175475944c5898a2c5c3668c6a898b1424262480f86a60caa403c9211ca5186e172861b0efd1e763ce965e8fdf3c24319965e8d671acc5f5479d8c66400a1f5c3eb1e491e1e2e1878687230c3c617839116111e0e5888c45072231823bacc6f0edb0c3c61f4765922222846a7839516a91cde6d78c0d1712267c702472f9242019238acbcd03d11bae2ce84a48d9b0e7c64a46bf8d660f746a58307192d1ace844830717950c2e844830b17851a969ed84f127a519e619b83c70f06227a32dc7730a4112fe3d284be8b9b156c32d43a584120e922cfc191141511ee01f847a8aeb13cc697432983220ca22b8c737125d1456171880688a319e422844dd8f6215d2257c191095d0fce29885b908b600842dd84dc838f0fcc0e3409f8482027a0d6c1ad0dd51396190885482ef06440bb44a3ad4a15c21fdc2090b3d0d1600383148493064412441cd839a28fa189c87b0ada304217ed61f10f62fea15ec33b06bd0a7e1d08aca8493248c924415f82be11d44e3415fa6a6117c9ad4145805606b415e40e7849224fa05cc313042e1e0434a408584121afa028c90500a2318a03dd39b26e613cc8f7405195160c3461b4025a682477c279935c800f02e400340158d660fea003c693000e08dc43a851d0a36597402886310c6a021422195150212041418288e301ce03242c289171d8a0054339862d0a9201ec4d58f0b2d2a)) (q (ReplayFast.packedGroup 6 0xac235dc2372b150bbe32c92bb05de4baa2d2c5a524a5188e2dc8cf6863346f4903921d063243622d2d29b1d12445a2d0ccef095633820c6c1a9031915a628387f289ff064403d8007216d11ae0de919886d7100c02f9200867b430c05b910a846713b490d407b80f606c4b0b4221912607420d8c0c90b2506b63eb84fe8347081c5ec8b84830b1ccc048c7b10ec1023637f81b080f702443b5807b0b26585c0638091041203042d08233011903667f69260811b21d4424408788d6215203dc07b030a063c28c80910b26531cb0b80c72ac616e4046407b8442001c28f849d00f623d4ac2407b800e147c110849d0b26146403d8185031e0244b0b8087011b0c1406380c1041208cc02d80e90af60b9c15c832d0359021e003851f0f0e08242c98185031e146428e80910bde0b8c1828087067a542c0d180d90ad20234127422181220c1404884450b26147428f851900f608240038185031e08cc02d875f00721aec5d985b70b82170c47a96170aa6068c3dc890709ca201c4168d4283471d9c2d2834f244e04b203dc091060a164c28e857f0b0e1cc40c282331632001c0c7838d0a32147c048805b0ebe0dac30e849d06ee23d42a484db29d20ae41738359074e188c3cb84e5100e0c2c6a1912f00f608843ca81a3050224d21b5c1850466016c074875f0a3a15fc2c387311632063c28c8091088a1aec1b5953d0b8217e43ae88f50a92136ca7482b902d6001c07984e52976232c897829b113225c41ba80830faa231445c847508d23a7c9f748b98822234c45f8f4711710c0e7b6830291df0ba462d48cba43a50549e284f3100d22fe997922d28421ff49ec48a3a81a44e49f1831924e921364269268903316dcab14777a7ce44f493c831928251696398915a8ae312ac6db45398a2614e49ed85df27b114e62eb85d927b9113ea278570870f113c01a881887070e0c1c386172a2902c629c80b083bf17940ef4569861615a46a145718ae213ea0d1c1a318d90f561ea88a31a01068e2d287771152312447281a2916b2a4432c8a948e1308340968668808715243848042859b0b346c6435f924a0d7a458c8b523310d7e1af918a812f4b6c04b9198811b023414088d3254611d4959486ba21611fc884421da2560874891485b88fe11a49084855a256448c23890c6909f0644550472581a2076439246ff923e15b4682454581a2012c2a240f1814603c2145c28b0dfd1df643588548e230c246914485888602e2135c26b09450efe2ed848484f32364b4a827882170efc085417f87860abc0bf45ad80762ab2189c22b1d610bf617e961f062512a62548add095a36fa254c4a9096a2b3a0a1c143027101e62d680790ef90fd65a18d50853b2eec25a877c85270fd414e913b0526439214ec29d052249da382c44509aa02e21a1c343119507de9f1913924ea07dca064485806a1212360ca0311610efe2b4884e815f02bc1df466585961b02330c0c910b518be12587108663003c1984557880618ba196c24b0e0907b60f6866082170cb408585568cc7198c33288b2885310a445f43fb8b861bcc874432f865e0fec9ae413984be038409c48858e460bf2114c2292c55213e2b9884e8efb34c453a8abf079e29fa250c49f09421df444242c58ae20b1413584fa919750a401544b7896e12cc25a8af8917f19a425248b1841238a40d048ab832a005a44ec091002d226e3d8965a9117268c666488583fe16aa0e1c1c315be12b46e0484f8aba37fa40dd13f05024ae23ebc28104ee43920a2d65f0fad01b603680f081670824b2f80b302891fee14d828f21cd1f961a68632890b121448142a7875e0a9a3e2c0c3019600aa366c25f01c21b323cac30b079e1e5494883071a211e5619082e884ab1e5412a47b5840e07fc0ee47af9eee0abc22d425584aa2b542558ad6811302244d444b795ea12dc702466981da19a23d1c91b12111e76b2883aa8ec7161c776818f0ec507460eb81d100b51cd629d838a8e4715bc2b68ba88d6f3ddc35c83c507861adc84947158e6a47c2389c65b0755155e6088557181117de00785f68cfb0e9c00b462599ce33441e88cc485ff097c07081d903a6149417f45d3913a363c1d086248a8b075439242ff83b2074c17f42798a16152205cc2790a3e02e2268d1a52739130e3f287fb139a466a1fdd34109ce4d521d1cacd0ad629da05cc0b90d250be630d8a9282370be408d43938cba1b3a158c25d0ec1036e3d783fb0d2902e613c80b90236082436481e90a3a161a05cc0b904f2082405a887305c61b241588ec509a20be41d180db049e23c44558393033a130c28e8b7481b7036c286c29704fe43b217cc14b05f113461e483c506a253ea1d1c0070746093c49b43a39262174c698830912910ac635a958681730d14176800704f20ac40a595930312060405c42b1868a0bb413c83450a9a1ad4ac38ec5000e082417c8e29016a1b2426894fb0a3a18c431a8519086e0ac42c394a700a2093c07381cd115623c45ba882d0e26391c2a24397a5a6418c974411b829619f206dc11b01b60e5c4458e6f1aad0be606580c302b653b2055c0ab074509e6349863905f209e43db82090e2908fe11f850c85f324cc13c87b704120be438ac8ff0c6a1ad438a869485f309e43db869528ae19cca51815e84f31c8c13c820905f11d3e3a7936d0e9a) (q (ReplayFast.packedGroup 6 0x10fca34843122764f9402f823d243a076c0c0826308d908f616e913b27ca017c01985e3047a190c20283e126b211943ff88130f7a129497280a10ed61eec1d6810d02221d6499184f90692520c1bc92b4894b119440188c9100a211416e913b27ca017c2f193970e96522c25281b707d20c942cf44a5814e0934236d15928f90b7616e939688cb064446f44298cba3df21c9c03d08c611b4a0642db82221a8c5bb4053807a118c23480532789095612a803c8557044435184fc84ab11a40a8c4632789014e01e8463298e49da01ed3ef12860db423c93fb02a259cca0085df00a6484c12a81b7271e1d2ca63946924de00f416e82db04ae4fdc402884507ce0eb421882ab05e61a4c25b42f383de5772161c1d90ad20b0a155c00701922eb431284ab1a0d014ea63926f00a616dc0ed804f20be10fc218818122624f7c13185f700be51f4138923884ab250c1b6847927f659cca0085df02a2013c82f843f0862531ca3485870b0a44c49ef926f0a2216a4291805f04aa4fdc3f980a3293909562ef86a109d60a944448881101223541c988de82a3118c4a1815108520bcc07996732802177ca6390c124de22742db91311d124abc898926f000e0a34a8a823715a5054623189432ce658f4027887d02a2171cabe86f482a359cca00804f20be38a406694e304aa11943d882ab03864fdc28e84eb02a2484a214d6732c790db61b6847d11d10db61b691ac86630064198419f8ab2067a117c475045d0fde1fb8544803b0074214422b8f621dfa093c7b728ad02be09380ae845308ac2cd889500f608a2198c01d066110a60078428893f513c3d742158cee1edc24f84a52912084c07682150c9a141482144c1895613023bfc7311329053e064814e8edb11d4239845f27f9097e637876d192d0386118825f01c2138c366852503de14da3acc10d0226539ca034563a44248c42b184752409158e21e8563087e437a37ac0cf29c609522b1c56301f648822b1d22f0ac6455c02781910862482c37a9471237d158e918847d244114be2fa956480cf019c3bf44b980be3cdcb42436d88e24fba035c25f01c2280c035806f05850b161fb82bf0ac6012c0ed818110d1050e21e80b881a3050c068804b058a050c06742c582860d5c162831d298e006405c94af0b6e09c2162c1cf029607541fb836c829b076c3b34149a89e0b1425c414381760d5c29783f7009605240a68143017105362fa814c8287050c0c04691940655fa297c52f06ae005c36686908a5f005c1ab8a030a5e1a46a6380b887ef0fdc05d821304021ee21fbc7930f021a44070825f07ee110c21e875901711d3eab895b92af10f6e3a7933d26721d2499d414f87b63c844dc814e896b2a6c25684b519c5153e2a7855b19251b5e9e793dd09d6480a316c2b309661312313c5e50d9d11ae23592028743189c1cd83a11ae5189e5a7839d169517a675e87a88a530cec1fd40e381c62b4a1afc35f125512be3a586b8853f146c47f40e58dae172c072418995b208141ce81cc830301ec0c48181053d0a26144807e892f13cc24b443583220a3454c414185220502219c4ab16210abe14a843302ea0aba139c5ef0a5209ca157d47901050a3e0c880fb153109de30084af10021f043ff880b0bd209dc0c894611e4e02f205bd333016e491c1579331051e17740c88435262a4c9c65b8f00886b18b4313932701f610d4886462d8f5a4c22313c62710224c22313c627087e4432313c0b7248e0abc99881910dea205a157c443221a0abc05b9247051a06442f48437264e4c5407d8afa85af177414a862c855f10f498440b7a6660abc05b9176855f212c97782af00f6005c88682970322001c9999327060a1a2c61480c905c60f0c94892f8855f212c977885b05c64b1497c83f9055e189c94542af90b64be442592ef06c63ec43668893221a0a5cac98019055e55fc05d82d7049d224e0a494f890b7212c1b1804d2666033c2b180a9265a11b498e48558a623c22425d327266611d4984884b087a4cc2425c8ab221a0d5c8ec80312666175c4089309264e193c40bc4312629204699987ad88ea4c9a3bfc67d04d91d860c88b628e5b164c18a46b99ca20ebc40b884507cd1a3e3268021055519a616b80ba8c1719a4ab745c7a98e171c176425184a208b429045c782021a3c06480ba88971fbc17343a58ef6112a080c10101921c2c05d4101820217bc176410185da110c080809d0f6a1c2c1d2822d29da5414b1287210c7609642e343a58e160e94306877f0c75172e3d682090b961d821d2c101013a2044385957d04b20e9435c81d70c76182c68e43a58e160e94a85860f0efd0e960f2809d0f6a1c2c03a83a504020b4c1b1872d0f3a18ea396c72106c50b4e3ae875b0dae082c31d41018e1602ec44e810083af08242e582d282030d743b381d70412173c080470b841218d4318870b0e5a13ea385c6730e1521268958281254d20b6a3d885b23fe11b48fc4533a3a611a48e841638412058ca18452ba21643fc3a5910c833f067c295410383b6040a101c53304051d5e35181110ead1f5e03d801702091ee603d80170211089e113895b02f11e5e9508959254d038e03d800701c60e6c425476b8c8a0ab237fd3c7276a11b49e1422f88fe2bda110c61f0d95078e33b870a829f08bc0f18147029e0882158c2090f62) (ReplayFast.packedGroup 6 0x4bfc07d846300fa2b8497e813508f202a453f930301c20e642be413180be181c1408fcc80f300f41a58359016e00340ef838d00f204c421b8f891f1613cc01885df082e215c3de861d25e6017c20f96830cda16c43028ceb1a1a007a098c03d06960d6405b84f3006200342ef841710ae220403c84cb0f7a077c3a586d1003e1bec2d985b1021e5a0c987848322e621cc15d855f08d211fc33f930b2622044e24e8830821f10dc0ef407989f20d2c1ac80b7007a13cc018800d0bbe105c42e88d100f2043c3a588dd038211d41a58359016e00f4279801f0d360034990931f208611a498b4079807a00c400681df0c3a0d2c1ac80b7071a01e4087c34b001a11d497a40798bbe13cc461810f0276105c43087e128ce211c3a586d1003e1b84b2485b30d3e223c446883911c2214c386855f0f4a0b2c1de83e4801b077c30e834b06b202dc455803d06ae0e3497b910b1f523eb4018843d086e1c8498393130bca13cc20b805f10ae1ef4089842309f2003402683f300f1044e27985b10c0a180c675801f0f321d0c5f7400d86960e3401e8359016e077c30e92f71156442c018843d260e10dc989805f296a0aec1f4932b09e6179420b88610faa215c3de881308021c842f7835700f206dc1f994b32586090424c800d021a044c0989329070e3934184887b07cd126604a80a1019a4c6c00396970c7501e627980310bca105c43087e125ee519c461813b265204340b584d929ce1484319827d0f0e07bc003807917390fa627985e5082e218442388570f7a1d340e08e190da2007c09d83e90b621a743d2870f08450f9e476931a877f0eec3a584eb0d423aa40e491710c8a145496043bb85960b84960851522e10956435910083bf0d2c0ef82550776531c981847925fd0eee23f847526410956992932b298e11cc98341df83be0d2c1ac80b7115600f4a63825526090e66298846325f9095624c844483f30134a5680a90d7603320efc34b06b202dc01e84f30a2600fc20888ab088a125c42b886110ba22043f088d103be07e4281817b09aa0954997910b077e4a2212ac0b709e6104412a839908ea44121ccc41108ea0efc45d41f9a65211d498f41df82263df4132947528cd05ee43d80210975055627986a30c4e1d04b35879910423c9437187fd02aa11ec10d8f3b033a077c20082fb223a07e40bd83bb0fc60f9c6a042fb88f61ff410d88211e76067479286a30222090c279803f080207e41dd8645116601641c985fb0731016602c809b0f7507e637183f102aa0444121803f080220ec41e8839105e23940fc88cf28fe42b406f85fb0d0218fc17d8670883b06743aa958f143223e420e805903f112be34380fb0ea6135494d44998bb24bfc8809425006203ec3a984d5250d11be4578f3a88cb208479d442985361d820efc4f303bd0fce97b81bd22e90f9e2fd966287c31a8caaf43938d5e23ac85643238bbe17949bd4321a7624b3c257918c85d33494637830915990ade8c881bd26e506960d2853f0a5a50ba110c1bd006e044435183af1e7204fa0f2c2ab2779077e2f281110d463a1207fd121222e11ec87f401f83be007a053c5d901fd00f61ab88ab007a4374a639203006a029c916921f06b2158c2ec8f8d01f6193c3a9920909aa470a07fc74d09da0b72069c2e30f19029e2f7803d06b20d5c2b1834b048a22ac3908437087a480c86e91d723ea487c22f847708e648548aa9229009a52cc43991cf093e03ec1d780550f0e1274a5184df10621c243754055800e0e0455e8abb0d8a2afa01ec05509060d5c01e805508ea454202ac05506ae00f4a63914e80ab531c1ab847d23f501260f2876701fe29fa01ec03d0bea430201ec04906b20d5c2b1805503220d2c01e85ef296614cc0538645075e1a8c3a585df0012210446388d507c6522c365867f0df618ec2fc832308de483c19086b705d1029e8e48469238d00f6024804d06b20d5c2b180550e9606442ef834b007a14cc12186a304420b8c05385152962034c00385b9036e0adc1d6961507ce30b44d88d071082195431042218d461d2c2ef839323f2471ca2483af00120c8c46388d50442522a1c9c4692392191400488c704671a24a45400990262084351800880930d641ab856300aa1d2c1a594c707aa0f8402487670852061c35b82330d160fcc0038475072508ce11991fa87e736041d783f28093119429884a506b20d5c2b180550e9602a429888310b92410ca5686490b7212f4a5780c90092126425a857d042a222a25ad39d01751296a5680a9009a03342bf846d81d608dc3dc446586960f541f094c706b20d5c2b180550e96064423286450cca0ebc236921908ea47f2236c5630bbe1fdc661868b2d122092232d4c7238e11d48e544298cca0fce8e6847f238d0f861ab834b298e474423a91d4872747ec8e388ab075e435c07d8abe80ab0d5c02a839323da0ea429791ea8393177c0e486ce87ab0b8c3288833056d0ea623a91ee87270d5c1b6c46323dd01561ab805506da47aa02ac35700aa17d48a68471083247b21b6c3570906453216ec6cf2a8a240a12bd117059643e2014d0dd2216452423d912a80270ea4014401187e6558c0088013114108f62f188891102202446a842904ad05461ea8007096900f61b6803d08d20544029c39300a6178c126803d08c659cc0279079282a))))) (q (q (q (ReplayFast.packedGroup 6 0xac003807b0c76542c471879c80570d64455800d048600f408880030062021c04d84370e4203fc21e85ef00520d2c122802b070218c42a394b1089e1cba015c0030502026c21e835911560034121803d0222000c0188087086e1c8407f86310bde00a41a58357048a151c02694b1089e00ac9e492b925d211fc23483af28224fcc55d806b015213a429b8531281500ae231847908ea4efc9eb92a901520dfc035802b0a6d03fe21e85ef2a1603fc140881b08ea4aa207fc19115222a0445a868b04b2151c08093e9019a02541b5409ba98e021c0018359013603fc14d868901c31a4c548409b86b2000c04d803d000e01ec2c980c901c203fe9ed84752829038614d8689174a2c5c09a8c7a813f001c214409ba98e0d642a3408780060d6407d80f52362021c21b804d296a03cca63800301f600f4006811106b24f24a5d908308d24fcc05480cd036e040446184ef09d25044a0585311062115c2be82150265021e00180fb06b250540018359298e03cc28a80fb005200341a592e90d120a6c0798515009a03ec1d793c90d2611a49f980a9019e127c62d4059950a001c62d402986b200a49d3805926fa11d49cd405986b200a49d3843100b2175c21e93a480b30d64014938700060d64014803d006210f49d2864f273500a6a638029016a0d7a014c003007a00a402c8087087a4e8a043c0310bb210c49cc864f270901660148ff71ff60034351803d000600c4088937b06461004279805927460b74481847b0ffa33ac3cc885702e205b44108f3b0ae6107202cc02926f6462c7fd8003001a00f430e94b3259a13cc20086a300620444121847b0ffa125c675801f02e2215c3cc882100b23c9479d819d072500a60438029013e026ca63800d007a1ff49b9409b846a000c006803d026a10f404d9372813f1a2c00180fb007a00340018029010e08d404f8135013610f404385ef005206dc001834b06b20d5c122918301c2043a04fc03d001a000c014808708f203fc1c68437298e06dc2ef86a30062044412187fd1fba460c087936f009a21cc322840300be118c15d807d26e205dc3e587d10f9e02a494d8821013e22cc3ee88c9019a183c7928f3b0dca180c09e865f000e01eca8a83b704d21cfc2d4873681ff11d421e9376810f531c2ef803d01fe13cc9bc803d000600c49b98155010d03fe2ef800d000600f4089937901fe4dcc0aac03d000600c42574113846a026a087d18301a64b1a07fc5df006208d404d808726f1026e2ef86a30062007c24b8ceb0e8a1d0442b82fb10b1021e9b7864f26e500a607f80290c8a021c2ef800d0d4600f400180310222090c4558bb7021e3b1c3ab84f1298e4de404d9376821f00f4455800d000600c4014864501fe2edc04385df0d460444121874908624de49b993770d0e043c275809ba6ea140c0bd937109aa026c94d410f807a000c018800d022222acaaf813f06d21f6ca1e87c12536247431440ff887a17bc014808700060d2c1ac8357048a460c070c04d10e61c8421b937301f61a2c9b7817708c64a6c9b8950b06fe02a40038381019a038423c937700d615f4015c1af0055026e20280a12985021e006847b007900a6006803d08f600f40018031001a0444014813f0fb2208479d83ad298e460c03c92c6805300f41ac835709e213aca63871505b2460c96393752962034c17185b90b7658141614003801a22ac01e83590006452488f802921f60ebc79d882910be125ca63912a805322ac001911f007a0d2c1ac8357010e531c0144087836e06f406990cc8007531c1ac88ab000644842ef800d0d46390c01e834b06ae0e3488b80ff11ee125c3fe803f10ae218442e885904361d1441087e111a23c940aa861d2139000e00688ab007a000c04d86a30bbe1d2c01f810f298e431c0de82e1006e1ae427890f922522154043410f807a026c00686a30e9600fc00188ab021e06dc0e094c7022644a201fc03f09e6007a089c0d321f2095c15591230a621292087c09b0e96000c00688ab007a11eca6382d9021e044c87c8257022b0ebc2374113809a0d2ca5882e300f2034c2dc87f5078e0764a1396050f0a080a087c00d115600f41a5912909e2199487c83d50439026e4558359298e026a069c04d05c658ca04dd12d08ea44fa001c8ab06960d641ab8115021e034c8a08003219e120ca63912c800722ac1ac8e6d1ce200f4006811106960e34089833510562224b3d800321fa52c41ea85f5226a11a4896400382220cd4412881510521f7c165864500061dac09e813f0372026c10d82d0822700344558359075a0ebc03c90fc81a70d5c1ac88ab021e003401e85df0e9600dc069410fa98e3e9a069c74b0bbe0d64455834b022a003401e86650d9e235446d882110be3cec24b83ad01a6531c86340d3915601e4a6390f8806f00dc0de875680f3034ca58400d915600f41a5835903be003403c852b087a02dc880803f09e60cf4368801f10e61bec2d981150576157c23482550cfe044c881407983be10f41208079021e0d2c97d8359016e003497881df0bde0bdca5992c10c8a06441c3948b0d164bfa1c3c8c7101604c494387212a1509061a5800d00f20bdc03c834b007a0d6405b92f1001a001c33f83bf26020eec0ef83810e96043c97d887329664b04322948b118e233440587d302624a1c97d805f0062) (ReplayFast.packedGroup 6 0x2fba04cc3f11ea9021e20184050017021c96740098e96177c35182cb075e191479d8009104a235440a86cb0ed61bec005863b0bf213d201bc02b0052003401b82cb0c8a002404d4037807a003401580290e961a8c02e803f006d017621e8020806f017401b4087a75e4ea442a93ac80bb0084a59834b0fde2e3201bc2d9007a00340018031005200ac04b835925ae00dc8b58ea908e24b54968853100b215fc2c285a72c7a0e9434740598a620084390835906ae02743da81a5050e016c1d585a904a215f40b48101070209ca01bc03d001a000c01880290056025c96b874b00421a8c088824306b221cc15d8037086e1c8402c810103a6076406492d305b203ec54a8af9050218c4062928480b34b3c02f84030e9617bc01892d301f6016403f807d050204d4942950b000e0e0453f405990e60aec02687cb0f9e1eec4648095291603340439448806f177c36781c911aa18f4a248881013d0086006802b0d4600a401e80030062008401b85df0e96531c04b8059007e026402e87570d9e06dc46a80d31042220496b8f3b07a61a240e4863d2892027ea4b80a9168e148c15292d481331d2c2ef86a305960ebc3228f3b0012209446388d5102a197c365876b0c3e002c27a405d807a017409a81b7298e000c015800d0d4600a401b874b00b200fc16c8021009a0d64344829b00f2033405280a3050e2c5c2688b1a80f3001c03d8b1680bb017401e802b298e000c00686a3005200dc3a58059007e00c404b835900f24b5c04c868905362e942688ba881330174a63803d0056000c00686a3005200dc3a58059007e008404c80c90d120a6c07080fb25a5026602e94c7007a00ac2758003001a1a8c01480370e96016401f92d505b200840268099041a027c39240998042531c01e802b001a1a8c01480370e9600fc16c804d058616ec06a40798e960b2c08a405d80420d2c069807905c6063202cc05d00b1025e3a585df09e207043ab405d805200ac01b874b001a1a8c01f803c80b3531c014802b006e0084006803d00b23cec41288c9108620543a585df032211bc0db80d307c64b64322865f061e0aa202cd4c7004200a400683ad075e01e496c4037a98e00ac006803d006e016479d882910be125a02cc00d00561a8c014803d007e0f5c23d403786b214e4010800d00561a8c121803d06ae4f640478f3b1052209c01b87890dae016402e80a901fe2d1c9d8863d0bfe100c2da405d807a000c018800d0222090c9de84050f8e017402f92a709aa4ec202cc35706b21b5c015803d0f1200340478f3b1052218c001800b012a025c04c81d300b24ec42ff8ecd09ea18f42268831277901661a580ff0a064ef424a80a1078e016204cc0d30d6e0a6c5cb4097809a06dc09a80d3019a1adc03d829b161900de01e802b001a00840478f3b10422354412881f10521f7c9ec83590a7201343518029000600c40888037027e1b3c04a81b707ba0334079829b12e20ca2047c029001a0eb41d7805980f24b6a01bd02b204e1a8c01881110fb2235409f813d037239ec367966b036e06ec0b68f3b0e861d1c1ef86fd01a6209496d8815054e0ab433582f08043003401586a3005200f400180310222090c1ac94c70a72008401b81bd00b24f640478221027e4b6c3ec87bd012e4ec4201805f0bfe3b3446088b3091a113434c93bc812f00f401481bd000600c40068111027e1f6c3e6802b07c20da4a1e93c7254e03dc02e8288811f008401e800d000600a401594c706b214e402c83570f121b5c04793b101fe2e32047c539006e01643c486d7011e13ac9ec902b204e06f401881110486100c02f84b90f8e1efc3e1882910ca1f747928f3b1d9a04dc9e386e702b20ec4248817120c9023e04b809910aa4ef202cc037037a044427988c2806f1a8c0188111236e466427980a71186105c01f81bb10ae1d1cac78464804300a4015874b06b2531c29c800d007a0d5c0108059037a0b8401b86b908e215d49e6808f25b221549dd40598e961a8c01f9196804300a4015874b06b2531c29c800d0d46000c01e8059004200fc8b588b1075e1914004846f118e522c34382b680431d2c0188111037a0b8475480370d7215d427892d525ae008423892d080431a8c121853101fe0c8408784f910f6135c01085c908b5043e2ff840309725a1404a88650be2116a07fc50302f50166a638059005200ac3a5800d007a06f42ba82d905c2000c455868901ea0a6c34980e1174a053c614409b918e522a02cc02900560d64a638539001a1a8c01e800304860d5c1c6805909e213cc261919510aa463c2028643013622dc46481910465026e2ff8601231a13548b040598e961a8c018811104861d5c16d86cf05ba04740b688d511ae3a4c747882111923c9479d83b307a601648c98855231e1014321948b11661a1433185fd0c023b6202cc8810d46090c20382652cf6148c784918f0c86522c45986850cc61804193402b86b200aca63854680570d64015941700b2500ca63845f27b901661ac802b282e00a4006834b07aa4bb41d7809b283e11cc9ee843d2992127c02c409b86b200aca0b800301f600a4006834b07aa4bb41d780a9097a0f1402c84370e42021c5428281257e01acabf4087800e1274911823b08b101661ac802b282e000c07d94211a6e0a6c02c402b91560d2c04d85ef0e42)) (q (ReplayFast.packedGroup 6 0xa4107409d8052082a031c02900c5026e014819a812f00a406e405b8052016a04ac27f21e500e601481cf0f3e075401c408f805202ac15c407f800e038a03ec0c9011e01f404a809a80fb023c44e80c901820b8c05a807b000e096488880970aca01f47bb830b0ae6027403f83f9013e3f5c1778c32813f0a5c13f90f4813b001c185857300f61e3c7bb889d287a5384309826f0b82525c3e4809d0e560fe404f82970532450a04fcfd718661e0c2608c66813b000c1a8835d059e0f1203ec89d016a01ec04e807d0bee09b204ec07b0aca001c3b2856d013a1e3a04bc003048a1bbc29d849b06560d443c7830b013a025c2b9856f1bcd0276395824f13520a5c04386592289026e28d8586812b023c00180e4811f01ec47f8007098a023c03d8007098a032404a8097861615cc043409580060964122807b11fe001c26280c905c602d412d80970292025204bc4c511fe0cdc04ac78f0616021c10d86590f36563c1d088ee811f096406080c9000e0c2c171825b012a0b940018529000e01ec3c78245100e04d404b83a50b8a1354047825d056213ec2848652812f00a4003835d05a63e3204ac25900061d9cae2880e811f185c13540878b321dd203fc00700f61e3c10d80170a1a3f5c1c886590f360c5c633407d800e0c2c03d85650ae61e3c10d801700fa14347eb8ccb11dd01f62b283d7072a093a02ed357282207dc381940c80b300a438f40478daa1b6c27d401580b2005c0ca8059087e01f4023805d04fe4a9400a848322c9017603e80151941011e9b5827f2579005602c8879008e01f400b807b01a2017413f934726d610b48f29347041205ac0458d5508d24d7c9a880a90342056c095812908fe0d8c00a851920864d9202ec07d254a017495e407d80b2005c0ca805905060a6494c843f251e017623a830280b33f6402e829900b1017602e8fd921ee09fc02c405d9fb20a5c02cc0031fdd015611793f108ce503a01bc03706c9012633b80ee807f01548f5804923de18748fa8689007e016486a829b01f6038202cc055087e47aa01fc03f23d601561d491f4807f00fc024c43d23e500fe8fa803f06da47b201fd1f5007e453423e91ee807f00fc06080c7009211642dc8418809347d48f7847923ea47bc343803f019202d403d8007113a435435d829b112a31ac5d28c8f03961eaca36403f913a00a48fa91ef020a238c182846308ea47b48f58b67271a191a01ec02900060d74122804d0af6048408f812f01d203f410681ff040e035c03d8007016a051c01e82e302fe531c1c18837007e08d43c7830b100e24dc10d856f0a1a072c477839118861fac1f7819d2bb500fe014800701fa07fc1068383040e20dc01f80eb00f6201c3ca84e50092015423a84e7053e4d8202ac00700aa4d24947868b04c1015603d829e809300a407581ff000e13941068383040e20dc07e804925524b749a5912d050a3d62024c07b08ea0a7c9b6403f900e1e541cb804900aa139c05b881b007d015695093410da63d62024d13726aa4c7c14b803f875e23ba01ec245009a15ec0a38996806f000c1b1402b8bc61da2014c79304261e0410087b90d2a02ea010c6b12cf9003630784e08017140c7234009832249eca0b913f282a4fa434482d68007008421e802b000600f40068029007e01241eb8f3b104620340058009004217bc1ab846b006e52cc00384370e424b6ca8593b102624a9a024c00b00120084024805d010d0126001805f005200ac01f87470e86002c0048021007a00c400688ab009205ac0b8816d087a4f1c07d872100aa4a9c42486c706e2181c03f87cb0f7a202c410909104ce3cec1d881c680ab00fc01085ef005600a401e80030062003408883592a16001c762805910521f7c09f86c514fa2b2c1d583d12d52015202cc0210c1e00ac006803d1e4a0da41374049805600a401e80030062003408881370fb21f6c41087cd1e7601f41d780090042000c07a80fb25ce52cc8d7403f80ba00fc005800900920644010802b0052003401e834b06ae06dc23594b310e6023c96d8f3b055620949de8843093e1e541f1403f8016002402480210bde00ac014803d00060034455803f2966466407a81051116075c02c950b109229ca02cc1010639012600582d90012008401580290006003401e835906ae001c01b803f2966466407a804907022b8453f86d700b22e32043c437276100fe96d83af08de0aec1648873116100de0db846b009a52cc43980cd25b60aec05481e4801700ac014803d000600c400684f30bca3a1a004c00d00561a8c014803d0e96017401f800d005200f4015800b11aa208479d83b11e4a0fc446d87df0f7a00842f780370cfe002400180310222090c04384370e4218eca8585f9012a1a2c8c882b71c064eac9508471026e1084201836f02e2037c43b4095a9661a2c96940878016235401e800d005200ac01085ef006e19fc00480030bbe00c404b86a30486198c2038437010d002e01e800d005200ac01085ef006e19fc00480030bbe1d2c01880970c3a1a8c0888243071a237436786cb09e61bec3d094c70c761274a8585f90c1a021c2298095001618fc34186671c06155c9d540958bbe0ecc32084f48017021c2ef86a3048602640df88270b6a190c005805f048602640df882910c61f1c2109683012a123437084592012) (q (ReplayFast.packedGroup 6 0xc642dc88f502da014c3448c7b026a2e9202cc06300ca01640d8858680b3013c031800b0e62004486085bf0b720c14a23800300f610c4172823b00b2528c1d585210a921be42698bb9012e15ec01b9169066203fc3964065809e511c3b3810b0016018c001838d087a02d4218841111c60c1403282fd0ff607ac2534065800e03cc442806515a6228a032c88500f6001c43f80a1088e08643d980650926559c45387ed10de121c24484b302da2e9463586bf29e5042e0d880628017018c218843d009e511c0018131033a0dcca56876702c604e4085800b22b1058e00380f31146058c569419d8afe00442be4131809e018c03d851b046e238c18287b9014a03a41d58511218204c42db85b90b7e54542bd8339025a1cd43cf877b0bd21614b2d41638ff6058a09cc54f02723232031c43d00c5066e7598e98832b49ec8de927924ae17b4939418d839a24ec43840df86ce00dc06f837b0691062e60f84ab1851060e5188c930ada31e20c0cf092caa597c0d1854282ff10cc58b417b89b600da013c02716d612b4537417780060bb20b8c19114c505b658d8659162d05a68ef816d23b610f40b6816923b505b623a91e682d305a421f90d282d306448f291df0d1a10c48ee82d7298e46ea0b1c0532c81056e0b9969882b31a4c0a7c15b000e10f41c68639029e08fc47f80170172183c00882710a5257840b182eb00d61ad4af8800d05660624086835302b2159c9ca940f0e9650420b1c017071a02e4307825b29fa52c45c6414f871a18e447f814f002e10f405c8011057a19ec8b4415b8c7209220acca6b16360e7c637414f8c720e3400b843d0172092435a814e82ab1b34176414f8d9a00341a882ec828f0fd4489414182ae508a09dc1550d2e2a3a09cc567191104ce19f8036825711fc23a9274824b015437f410d8c360c7c38840ff8496219c17380c706860ae2070d40924f24d6c90f93c7028244f204cc2090aa10046008872c8003000404c40778002598a031c6930175004600881010cd10106317832a804302ac13a401183621f5a005c0c9026500161fd8613017100060008437000a0ed2000c005076a10540ac843108a6038420585dd01fe103403b8001052604ac0088063079a0084005848b021a05d4157923d01e60102031c1390916051c2d18efb00c503fe07f843108a503fe0ac80e10816105414a8125091604e41e682a309de104c07f814e824b0d6c00840e1824a05640028011082a038409d83b5091604e41e686b10a06410c0a7c3fd08d20ffa09dc15901c210540a7840d046a104c24585db02ea13bc0e0813a82b3112400284390769053e1ac8010827313a4a6f890281af3c2c03d82be819f012c09095930272033a020c1b71c5100160ad80050256114c1e680410b720ffc23483fd08fe20c42094041800a0f340ad8453008204ac0a7841307fe11a40b880d707f9053e23f83fe81af0044358812b0dd214c4821883105e615f4282875d01ad01060088005079a1ac40ad8453083604ac22287172d2a0ffc23483fd08fe02a420985310082410a002c15b08a600142748159029e018a0acc48b028f00441aa840e800b001442b87bd028d00162c6858f029e132426380050b5e105a0a7c88310ca051e0c58147029e11220a3c443082904ae0ac8408824b056c22940e186ba0042031c6ab0232133a020c5050eba0382008c15907720ffc20485df02c6004402083cd02b6114c279848b0096076c07e8f0a8083139c27584530916013c21e94c7087e10c40ed8415081611241da80fd052a017c131947c80230ffc1dc804108a600441e690311102235435094c7081651bc11a401182c60564204804108a6013c2c8858d0b1e162c00895630b7e018c6df8ddd1baa134c30540638082114c0b18159081216442c780630a2236ea031d4690a2204c4a7381470a6a049411b80a08083058c1dc83ff02b21024031840b00820f340b4812b08d20ff441885c91c521dba0b4c46907fa14c4a5680ff06e50106020823d2061018e0b1815908120ffc1dc8063089200d40b486f1079905a6095804d0b1a162c23483fd015214c406681f9000e0f2a095c1b703b6122c11a874b0aea103c2ea817680c70564204824502c60ee41ff8169091605b41e68171036e07640e98063046a1d2c2ba840f025606840bbc46907f905c623483fd113a1b020b6d0311102235446e823482d30564204889d01a1058e1ff841302b611fc229415b87fe531c205815b087e11220adc43d082a0a540198431076a062c3f4886c82b30ffc2418453087a10fca6384150892102c21881590a020ed20acc2df1c1505563618c690612347a0a7c5910b1e53120a4c191051a094a0a3c4d729ce15dc714411182221e5a09fc5eb0e2e18ea09ec07b000e3d8c03d800707360e3c5a2413780be0a3a099c19102a104c622e84d6825310dc21e80490909047e30e8014823b001c40341158f36590a089c2292a2d0446088847709064ada088d16708ea458a087c2070162137c2e486ea805300a40c141038052243207ec029030103ee014810281ef00a416940f58052058a062c029018903be01481d081c700a41bb40e18052193206fc02908c10376014813281af00a435940d3805220fa05bc0290ea102ae0148524814f00a414340a58052085a051c02904210286014875e813f) (ReplayFast.packedGroup 6 0x10f40f4872d00a6032c061802e8087053c073402f8d6a17ac38b802f2d2a00140518209088610dc21e80d101ce0d6c1a788e7022e010c03a815b106a5382029c5eb0e2e028c002802f2d2a280c2218437087a010e31882710172000c1738043011a049404081cc805f082401385bd0a81009e05180ba800b028c1048437087a1474017807109021284002957d0f6238a4092964b105a1a9c01381c3026a0c2a002c43d005e01c4240851d0a22028c1048443086e1c5c2f58005027e1b7429381730756014cad78a0303fa024a038c02f087a1c5c2f58181171a036c00286dd0a4e05cc001834505ce5a64319881d0b0900be3968209088610dc21e85eb005e16a40c0810f0c62031405c80790006112a017c5110146082421b843d0e2e17ac0f480a9027255f43d88e290b56391c0fd81ff00e2529c01741398e2e04fc0b981392945028e05180070282060444d4141800e04fa081c373295903eea19913c814701ec0038437087a1c5c2f5950b0c1212740c0823b03d2528c051834f0e25028e02a800700f6039c31686fe800b110c21e87170bd604fc36e85270f6e001405140eb817e0412022c0eb046e01ec07d8103008a4d8a01fc135007d04c65398a8f0ad62a52090c2ed0689027e10480a080f306041a780b8805f1e1c24e85f2805b02ec6358c7b013e31340178c8f0a360454016957d192e1b1403d84c5046e01e411282090242316cb5481a9066e1de43c2873d0786322c2e684bf1852320c2e783c0824300bc647851b022a00b4abe8c970d8a01e403d84c5044a1ca41e8814903cd027e0178c8f0a360454016957d192e1b1403c87a500f6131411286e313d639d409783d10e5a198462d402d80f200bc647851b022a1e9403d84c5174a027c09a87b1029226440168c2918b60b9439980970262059c626402f80f201ec3d58121071a3f5c0178ba52a6a544c62d88a9114a521c44888970282320a017c209032200bc6144121829201e411295390e5a1f5c05a80c9174a04d4090414180f2055c3d5807b2a6a050438c8c5b19161ab47eb41838d1209dc95b412d867204b20b7ceed02de15f20c0c5eb01ee04fa0b8c2e70689012626a804882b7000c17382ed04121b247628639069e0eac0b896a902b505c631c8007140655fc32d4113822604ea0b6c07b000e2d742558b52827f1c5c46c813e82cf2d346ca4153a99202e438287f92969053624788bd0e724e420a4c149002205240a6818302a6059c2b68ad11115059e0a4818302a62b44403415382a631f42aa8c8c82a715b42ad8c76829b001c0a6856d100d0536003825e829305243918b9d0ae631f20a4c54b121605243d18c69029a2a3c0fa8325191d05360038d42829305242ae856f04fa31da0a4cb9d0aaa2e84485827d174505060cf8771028103461c6811b02b1033e12d80e52a1502fe0048444813f001c03c8c6b174a2c8464b408d8c563c2201cc1db0296023401c95f10a421c843494053abe248d42904039813e00e40a5805300960d340ea81db011a052c04f85210b561dec10481cf0f3e02ac39a83aa807308240e781d5017e22743cf8039028602ac4d9409f8362023438d851b071a052c0a6812f15ce2bc44458a651a261584812408d8412076c0e7808d01a202fc04f879e811b144428b80cf071a0644008814b025e0fdc0a9808d029205b4113884e819f052c28b834d019e059c37c83aa819f0324061814b019e1dcc1d541678412195c06180390a1d052627f817081eb059c21540558eda0152068c1fd01e900ce0198148807b00f4068401d8bde542a00dc01b003905e608e8050816702cc15a416f95d609e207ac20d01e905b60c88a9c82c7165c2d64137851a04da07ec04b01f9050e03d83aa827310dca444131a5621bdc37981ec822b045400382f8824322a445387e70fda05e40f881c4822b3254636830f1879042e2ce823a820f110c0a140ff8cb20452030d2a100c24eaa069c6511719028631884268127170c2dd8271110d01be15d82b50581019621e915880c708a40838be88027004c0b2816100bb154c4dc405980de55fa029c8690639013ea55823103de52b40ee4043830224ea005c009087e0412004c43f087a1a4c05d94c700f600240279447001600441b0400b8e5a002421e893d009e511c005807b000e10c4064804315a608ec308862d1a8640044b2404381920aec004843d127a013ca23800b0862060c2c3805c8017002c21e804f298e002411b851b00f6238c3dc804311fe0e0c125871c808724f403d80070e5a1e3c80080c918f62e9464b899f18d5002e02794470022531c11b88e301a643040c286228013013ca23800b00b208ac0318059046e013c21e8009002a2064a8a400980c6013c00580590d7608dc00480430f72238c28d807b000e10f486085b70b7e0644a8a857b031603241d583390d5a0e2c127877b2cb6152c0bf80531f1a201c1858c9502de31aa029c09302fd010e3dc8003000e10f40278209218206442bd85b70b720484a8a8615002a5a64173818a8013018c02c82370a361aec005804f00f610c40048209069a430447183050a2216dc2dc85bb018a528ca75804306020eaa004c053009e511c0318003000e03cc21e84310632228c40384f10011014e0318059046e002c001807b000e03cc21e8431218215dc3dc91590eee)))) (q (q (ReplayFast.packedGroup 6 0x104434980190066013400184430d6a030c003820901a202e4073860f00d6128c13a40198e5a06dc000836705ce00944558018804b00040189439082252ec02a9275032a215406c40018d26001434986350c6218e4762872d006a036c104800100f200cc1718067006e00940a6815f010a0cec19f834111fe093c3e2808b02350096000807900ce1a4c019804d006a001c05480cd00a21a4c3968209004a110c06840018d2618d4318872d006a015415d80070412000c173843d0002015c0288043086e011c0878726808f1cb415d8001006a269c0238f7f08d2505a03cc03506cd010e12391bc806b1cb401a8693000e019c0008079058a08bc054804280f3001c02a82c5281d010e0258007019a052c01c804280cf10f4349405580ea152c349872d000e08240a480310822015423f80a900ce49e4001804d01ce03340688159156210ec2714067829200c423f854b00cd01d63968035806a0bb2033c693281e052414684432279015e93a94111efe486a023c001134e3dfc9f940358d2600ce001844302a600cc21e82090172034c5c680490e0e0282019c44305d6054a00fcc7309b6582ca73400f913a003c00f90e50fae000c03e9112803f007c3eb800f0182031c15d8033006a511c0004035801e227400f824d06ea03ec42a82e68067227489f8009000203ec7bf80d721b1007e44e800f0fae0aec89b801f006600240004033a27e139c940401f849a003c44e8007000a45645d7802c801f00cc0058001006a1f5c06480c700f60aec0078075008e015c0028437297635d4033927924f606640d98659003d019e079828d15f6020c94040578fae0324063807b1771011e03a800f0fae002c06082bb008e015c0028001000e10dc390849d00ce0a3493c80d9168e04aa033d4bb000203cc0a4806700f220c406c8afb0d4901e6079927515f64f8a033c9a7168e486a02bc04700ea003c3eb800b0002227415d828b02920014a5d8079086e019c0cb8175134e14c4081404780ea003c44e800b0576011c14580050002227407085e101e60cbc03c8175086e0202023c0750e4201d40028209001e1f5c44e830511c600cc0058001006a01ec07983ab025a154c02b859f24f249ec93981990cb2011a041d3e109ce4fa2040d1bd15f6481a03cc0f301063f4c3ea91bd24f6218424b407580160004019800f1e9a26b415d80f3017a01d444e892c80eb060c95a400f80661f5c007806f800601f4800400f8016003c3eb80030bde0b8c122889d060a0304064800700fa057c0739337097a0f2412780f70b9612743c3843702161162007c003006622740038297001e4d6c0678659010d00ce00587d701922274003802d00de0a2c019800f052e0b8c00e893701ce033c28d857f1eee26a2037c06f000e00b400580010fae2274146800322b246f406c927901ba0014095949724f620c4291849724e6215c44082a480df001c016800b000200d43eb80c1113a01bc14683570002001c8ac80d924f2037400285e10256525c06b8523069a49cc0cc81b324860464266841680df001c016800b0fae032444e8305051600cc007829705c60d441ae85ef2a16172c1e189a9126d019e00080f3269a009416340658b12201a030c0070059017e3c5807b000e0eac1a782e70c960e2a029c00300120bb2018c001006210fc001843d006700cc14b8299227500ce889829b26b100c6000806500021104455877c80330a340c89159051606b486c800529c244fc1b4837911be0fac882400f92820a5c04a400d866e050a000c001086e0032000c001001b4f143498971005a0a6c14c811f224a019c9a0400180a602ec00688ab224a1c8400294bb27921cb40008003075649841b4828d00661ffc405882100c255fc03791fb02aa17da000c00d074e00344559125031e47ec018816b2756017c390800529764f241c6861d278e014c104819129c24a8400186c90502181c930811503e63d2c17a830d05d2310c3a287410001003622180b92afe0064007934100a60824396800d0bde01e4176400d817255fc00c800f0d6a0034a70860f2682014c104872d067613ec03a807981a2033203ac0d305d501c60a580fc80df0da41bc8f2525fd00a6014801680d31864034405380de498403d8017224a0a34003802d12e201bc93080530bc64f1a029c06f24c201ec00b912501e610d402f805280df1cb444e810500fa000c9a04053886e4eaa023c6a1003d00be2e98c608057446c94e939f00564962013cb99061229da008c7b911c60c142ca4005886e0824002802f00a6009c00885870afe1d6c3ae853108a202740234011886e014c051802f0e2e17ac00886dd103a051418a82e70302000c094405380a6009e013802f000a17ac38b870b02dd014e017800500a601d4038857d295a0404456806f02a101d60178181000a161c3ae83ed005e00142c387170146014c56c81810d321af430e82eb0a96528c04d86df0225014e01781810c621a6405880a3000a110c21e871700a601c403a82eb140603c413880b900f2029c3894075805e00142c3875d07da0602038c02f0d321c5c2bc817329460bac3964053805e060434c80a3000a110c21e87170d7a18742be857f08aa52b422b81010136432c1668019115a1b7c0be8053052209ec49983470221014e08a8c270cea2a02017c0a30176) (q (ReplayFast.packedGroup 6 0x13200dc43d088602e43188519003609bc21e8511000a10dc0108517000e000403e86ed0a12057a00dc5110a2e001c0408000800f0d1402381e30a32001c0248692800f2f3403380b900062f3403380b90d26011c02086770036000421b893b086e529c07680050c6a18c428e816b000e161c25e8763019602cc1734007840e045c17e804b0e76001c015404b840e02b401b80550f4d011e34980230251010601086928047001421b86350c62008400080230006010401b89ab068a05c448c965f028a01160438065060e01aa020c023000a0084288817a8047000c31a8021000a010401b80230ce602640b8833f2d310106001812080471c841d58437122e066a010c07100420d5c0908039008a592a010c443087a02e402080230d6a0082011c071087a008a020c43d00e2008c221843d0172011cabf40218096183c0ea81cf00b2008405280ab008101c6002843d0886052c0c7851f00e2147409480b90c1e54fc05b808f0002036c2c3800705fa020499c408f836a0c6c2c081e8804718e41a280230cee0f62011c34503d22e3404786950ef61edc01183d8811f14c47458f850b92141c26f8b47015a03bc05b8262811b00140c38178800f001c14e4027800e009a036c00700d9022e0038130811308240684063800e018a043c0070319021610487c48107001c09d4081800e062203fc00705d101f600384a880f7001c0b14079800e0bfa03ac007074501ce104811a80df001c397406b800e23ca034c007047d0196003820480c30824473403b800e00ea02fc0072b25017600388fa80af001c48240558412142a028c209034d013600380ba808f001c5014045800e38a2021c007047100fe0038aa4807b001c5464035800e2a0a019c007150d00c60038a84805f001c5514025800e2ad200fc007154d00760038aae8033001c5444013800e2982008c0071565003e0038a94801b001c533400b800e2b2a004cacd000f1f5c0d8800b0fae003444e830511c601ec004800f00060eac3eb8007000a127439682e72d3219e4a1685f72afd003e004872100161f5c006c01509aa00c2005c007005a002c00784b31a85002e44e810500161cb4004889d046e000c47180a50d76137444d87b1018e0824006834f0e361d6c1ad805f002200cc04b400d830a0244adc82e680172274082800b2cb61de43bd82370f22002444e810901d2000c006889d021203a4004830511c6545407c85c1078e023c173872c801b22744718209001201ec1d5838b0672154c396400b801200340038013135200b4001889d046e003c0798019000a10f4426800b0b4a11d4af44019913a00d414d80188027002428d807b07560cdc00e400d803e152c004838d113a01ec079851b001a004c78d83dd000604144288035016a1fc40e5812f0cb2078492e86bd0bce3a248af929e803f004c006801f08da196400784ab0f36002444e8105016a05b4668821b07be03fc18b8d691b121f9401f8d84803f003400784ab0026227408280b5018e11b40b6821b01fe35a444e8105046e238c43a832d003b18cc2c240138026003c44e86bb09562f8a009c00f0956227418786bb17890036006800f113a12ac35d8bf4801b0034021846d1b210036006807b113a003c25586bb16dd003628d800900260f3c2c2801d001a18ca00ec00f113a12ac35d8d768027002444e8105016a087c2a5838d17ca21443f894f30239002e307951480131cb444e8105003e002c34c80130012057a005c013003a1f5c064800b001e001c00480e70b063ddc017401f913a0414004800b003a004c00f8024805f022449b40258b0e039a00fc89d01920572009c89d003e00bc01e802509ee14a400984d5008900960058024808b042c11d86d90c2100f6005807f001d00be005800f00fe009427b85290c6e227400984d502150096007807b000e051c259813d1fad007e005800f00f6001c316401d85ca039403d800b001e001c290842509c9002e44e81050016146c00f889d000e009400e844500e61aec0344025803e0134005851b048a08dc007889d00f6001c0128445000a144408486bb032215ec01e803702c2136c017853d0b121682017c00b113a0094288801f046e1114084803d000a00dc26d800700fa0192012c01f0a2208dc44e8025019252bc2db86bb10ea10ba012c01f009a08dc44e802504b60a82012c01f009a10dc06a801500de018200fc01f046e227418284d501c62274075401f803e0144007889d000e1aec0c8818a803f146c44e810500f6014408e801f11fe227406086bb001201540af401f800e00b4007807b008e1dec3c586f30dde596c00f811509561f5c06480c1004a11b40bf839f005d00960078007005a1f5c004815f00aa011411d843700490156003802d001e116424e9434808f5a940234051913a1532023c89d070a0e240b2812300b9010e00780070ae100d601a9117223211d488f4035a23e4464004847d218900ce28292268063227405f40258ba21a1c52a400f801e1cb200cc019087e00c200cd3a3223a00cc92d85e3004a4e5c09b80188067531c018d3a3004b4e5c23a9378803310c49c14001979a009400c80010d261cb400382ed0d2206b2012c019000200c42088693000e00cc00186910171006600c80750d26052c0a7805503b600e49ab40198d26001439680010062) (ReplayFast.packedGroup 4 0xde4006c0f51f060232005c72d00a60026008800906120c44016830d000e010463040098092110c0088009009a001c00c866f009218d406d800f0056045401987a50c3a1cb408386b51d8a006ca70803d0a520b543708099006201bc199869500ee004c3db88a500e6020c045953880130044183805d0016036c004400b80ba004418380490e5a002c5e68089000a0f6c0038107087a0004010805900f20194027909a80171cfc00883070056002c006851d010601d403180490c3a146401d81790dc258c2006c011060e009c0158049001a01a402e802102d204d402b4011809a1a4c0268015020e013431a802b008e004401a8015003e0e74a70852901b60264012800507b6152c35a8ec50d2a0b543db803f0e02007200ac0350e5a00bc00a84d5002e59940254017874e00bc01a801509aa1cb400b804b800602fc176402f809a00bc011c3a7004500be023802b009a007c0028179070200941c68011005e0eac371851d0626020a023c035008e0c7c02680071a2e12c400040498d260132023c04d0d2600d418f8083008e187401a831f01060134015810d01b601fc3cc82230a2201ea023c51d166900d60248c39006a013402380010099012601a804d024e010461a40478962001c61a4041895a0002007cc6f187e0c34007402b8d52))) (q (ReplayFast.packedGroup 2 0x406f805a801b064c021400b80120014005802b0e5a0134001817705ce219c01c80cb006e0184007801103fe08b40ec80290756457c1be889f0672597c042874f001900460bb80cb00c200e4002805b0002001eb4c8133013d00063398651000e1a5403680010f6e0112007c2070356074c02880af0cfa) (q (ReplayFast.packedGroup 1 0x17c396800900060b9c00280370002008c057400180120014001872d05da0b9c003800900061cb443382e70016246433986950f6e17240028003001a) (ReplayFast.packedGroup 0 0x124026800b00121cb4001886705da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35370 : (runProg 6 (evenMask 217) (s35370,get4 s35370 0) p35370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h84 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z6532 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R (R Z4526 u96 96) u106 106),Z7134,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5179,Z7816,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z5867,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3697,(R (R Z6648 u104 104) u118 118),(R Z165 u36 36)⟩,⟨(R u24 Z976 24),(R Z4768 u84 84),(R Z7290 u118 118),(R u24 Z976 24)⟩,⟨(R u38 Z1942 38),(R Z5299 u84 84),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2860,Z6038,Z2860,Z2860⟩⟩,⟨⟨(R Z400 u88 88),Z3882,Z6808,(R Z400 u88 88)⟩,⟨(R u24 Z1184 24),Z4915,Z7591,(R u24 Z1184 24)⟩,⟨(R Z2214 u44 44),Z5412,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3084,Z6182,Z3084,Z3084⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4228 u84 84) u106 106),(R Z6980 u118 118),(R u108 Z595 108)⟩,⟨Z1376,Z5046,(R Z7701 u94 94),Z1376⟩,⟨(R Z2397 u106 106),Z5706,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3252 127),(R Z6344 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z6558,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4634,(R Z7157 u104 104),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R (R Z5201 u84 84) u106 106),(R Z7852 u118 118),(R Z1788 u36 36)⟩,⟨Z2654,Z5943,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z213 1),Z3741,Z6692,(R u1 Z213 1)⟩,⟨Z1025,Z4797,(R Z7355 u104 104),Z1025⟩,⟨(R Z2025 u104 104),(R Z5319 u87 87),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6074 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R Z6838 u94 94),(R u65 Z441 65)⟩,⟨(R u24 Z1200 24),Z4940,(R Z7614 u104 104),(R u24 Z1200 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5461 u87 87) u96 96),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3117 108),Z6210,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4284,Z7012,(R u15 Z630 15)⟩,⟨Z1414,(R Z5068 u84 84),(R Z7729 u94 94),Z1414⟩,⟨(R Z2477 u44 44),(R Z5739 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),(R Z6424 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,Z6591,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4680,Z7219,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1860 100),(R Z5235 u84 84),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2705 49),(R Z5986 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z276,Z3794,Z6714,Z276⟩,⟨(R u24 Z1079 24),(R Z4851 u96 96),Z7413,(R u24 Z1079 24)⟩,⟨Z2086,Z5351,Z2086,Z2086⟩,⟨Z2968,Z6106,Z2968,Z2968⟩⟩,⟨⟨(R Z485 u26 26),Z4104,Z6873,(R Z485 u26 26)⟩,⟨(R u90 Z1271 90),(R Z4984 u106 106),(R Z7645 u104 104),(R u90 Z1271 90)⟩,⟨Z2342,(R Z5502 u87 87),Z2342,Z2342⟩,⟨Z3182,(R Z6250 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z690,(R (R Z4344 u87 87) u106 106),Z7056,Z690⟩,⟨Z1493,(R Z5090 u87 87),(R Z7748 u104 104),Z1493⟩,⟨(R u113 Z2530 113),(R Z5820 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z6462,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z6619,(R u1 Z104 1)⟩,⟨Z922,(R Z4734 u84 84),(R Z7250 u104 104),Z922⟩,⟨(R u38 Z1926 38),(R (R Z5260 u84 84) u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2806,Z6016,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z317 15),Z3858,Z6748,(R u15 Z317 15)⟩,⟨Z1096,(R Z4888 u106 106),(R Z7468 u104 104),Z1096⟩,⟨Z2141,(R Z5390 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R Z6143 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4168,Z6922,(R u79 Z550 79)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5011 u96 96),(R Z7676 u118 118),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u38 Z2359 38),Z5639,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6286 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z720 u94 94),Z4454,Z7112,(R Z720 u94 94)⟩,⟨(R Z1521 u26 26),Z5136,(R Z7776 u104 104),(R Z1521 u26 26)⟩,⟨(R u49 Z2547 49),(R Z5847 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z6495 u94 94),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z6537,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z4532 u96 96),(R Z7143 u118 118),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R (R Z7821 u104 104) u118 118),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z5879,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3706,Z6658,(R u100 Z174 100)⟩,⟨Z980,(R Z4776 u84 84),(R Z7330 u118 118),Z980⟩,⟨(R u38 Z1949 38),(R Z5303 u84 84),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u24 Z2872 24),Z6052,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z3930 u96 96),Z6814,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1188 24),(R (R Z4922 u84 84) u87 87),Z7596,(R u24 Z1188 24)⟩,⟨(R u108 Z2223 108),Z5417,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),(R Z6190 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4244 u84 84),(R Z6986 u94 94),(R u108 Z604 108)⟩,⟨Z1392,Z5051,(R (R Z7705 u94 94) u104 104),Z1392⟩,⟨Z2401,(R Z5727 u96 96),Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z6405 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R Z6562 u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4648,(R Z7168 u118 118),(R u15 Z767 15)⟩,⟨(R u100 Z1798 100),(R Z5205 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2670 u36 36),Z5958,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z6698,(R u65 Z227 65)⟩,⟨Z1045,(R Z4805 u87 87),Z7361,Z1045⟩,⟨(R u38 Z2032 38),(R Z5323 u87 87),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2930 49),Z6080,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,Z6844,(R u65 Z450 65)⟩,⟨(R u24 Z1208 24),Z4946,(R Z7621 u118 118),(R u24 Z1208 24)⟩,⟨Z2317,(R Z5482 u87 87),Z2317,Z2317⟩,⟨(R u63 Z3128 63),Z6223,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4296,(R Z7016 u104 104),(R u79 Z647 79)⟩,⟨(R u90 Z1424 90),(R Z5072 u84 84),Z7733,(R u90 Z1424 90)⟩,⟨(R u108 Z2493 108),(R Z5743 u96 96),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3273 63),(R Z6441 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z6598,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4696,Z7228,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1873 38),(R Z5241 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2738 113),Z5991,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z287,Z3813,Z6723,Z287⟩,⟨Z1084,(R Z4856 u96 96),(R (R Z7437 u94 94) u104 104),Z1084⟩,⟨Z2105,Z5357,Z2105,Z2105⟩,⟨Z2982,Z6122,Z2982,Z2982⟩⟩,⟨⟨Z496,Z4120,(R Z6883 u118 118),Z496⟩,⟨Z1287,Z4990,(R Z7650 u118 118),Z1287⟩,⟨Z2347,(R Z5506 u87 87),Z2347,Z2347⟩,⟨Z3194,Z6258,Z3194,Z3194⟩⟩,⟨⟨Z695,(R Z4356 u87 87),Z7074,Z695⟩,⟨(R Z1497 u94 94),(R Z5098 u87 87),(R Z7753 u104 104),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),Z5827,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z6470,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z6624 u118 118),(R u65 Z118 65)⟩,⟨Z941,Z4743,Z7256,Z941⟩,⟨(R u38 Z1930 38),(R (R Z5264 u84 84) u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2815 63),(R Z6023 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3863,Z6761,(R u79 Z331 79)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4892,(R Z7473 u104 104),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2145,(R Z5397 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z6155,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4180,(R Z6935 u94 94),(R u79 Z557 79)⟩,⟨Z1341,Z5032,Z7684,Z1341⟩,⟨(R u38 Z2363 38),(R Z5655 u96 96),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6298,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4468,Z7117,(R u15 Z726 15)⟩,⟨(R Z1526 u26 26),(R Z5144 u96 96),(R Z7781 u104 104),(R Z1526 u26 26)⟩,⟨(R u49 Z2551 49),Z5853,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R (R Z6506 u94 94) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z6542 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4544 u96 96),Z7148,(R u79 Z753 79)⟩,⟨Z1712,Z5189,(R Z7829 u104 104),Z1712⟩,⟨(R u113 Z2632 113),Z5895,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3719,Z6664,(R u100 Z185 100)⟩,⟨Z984,(R Z4781 u84 84),Z7334,Z984⟩,⟨Z1984,(R Z5308 u84 84),Z1984,Z1984⟩,⟨(R (R Z2907 u88 88) u118 118),Z6062,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3984 u84 84),Z6819,(R u1 Z414 1)⟩,⟨(R u24 Z1192 24),(R Z4929 u84 84),Z7601,(R u24 Z1192 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5451 u87 87),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3106,Z6196,Z3106,Z3106⟩⟩,⟨⟨Z608,(R Z4256 u87 87),(R Z6994 u104 104),Z608⟩,⟨Z1400,(R Z5057 u84 84),(R (R Z7710 u94 94) u118 118),Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5731 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z6411,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z6567,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z4658 u106 106),(R Z7172 u118 118),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5210 u84 84) u87 87),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2679 100),Z5964,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R Z6704 u118 118),(R u65 Z238 65)⟩,⟨Z1058,(R Z4810 u87 87),(R Z7375 u118 118),Z1058⟩,⟨Z2039,Z5340,Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z6092,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,(R Z4064 u87 87),Z6860,Z460⟩,⟨(R Z1256 u26 26),Z4950,Z7631,(R Z1256 u26 26)⟩,⟨Z2326,(R (R Z5489 u87 87) u106 106),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6230,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4311,(R Z7021 u104 104),(R u79 Z658 79)⟩,⟨Z1453,(R Z5077 u96 96),(R Z7739 u118 118),Z1453⟩,⟨(R u49 Z2515 49),(R Z5748 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),Z6446,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R Z6603 u104 104),(R u65 Z69 65)⟩,⟨(R Z886 u26 26),Z4710,(R Z7236 u118 118),(R Z886 u26 26)⟩,⟨Z1911,(R Z5246 u84 84),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z5996,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3823,Z6731,(R Z297 u102 102)⟩,⟨(R u24 Z1088 24),Z4877,Z7445,(R u24 Z1088 24)⟩,⟨Z2121,(R Z5365 u96 96),Z2121,Z2121⟩,⟨(R Z2991 u26 26),Z6131,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4130 u87 87),(R Z6894 u104 104),(R Z507 u106 106)⟩,⟨(R u90 Z1322 90),Z5001,Z7664,(R u90 Z1322 90)⟩,⟨Z2351,(R Z5604 u96 96),Z2351,Z2351⟩,⟨Z3198,(R Z6266 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z704,(R Z4366 u87 87),Z7097,Z704⟩,⟨Z1504,(R Z5116 u96 96),Z7758,Z1504⟩,⟨(R u113 Z2538 113),Z5834,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,Z6482,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z6631 u104 104),(R u65 Z129 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4749,(R Z7270 u118 118),(R (R Z966 u84 84) u87 87)⟩,⟨(R u38 Z1934 38),(R Z5288 u84 84),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2829,Z6027,Z2829,Z2829⟩⟩,⟨⟨(R Z349 u87 87),Z3873,Z6771,(R Z349 u87 87)⟩,⟨(R u24 Z1132 24),Z4898,(R Z7578 u94 94),(R u24 Z1132 24)⟩,⟨Z2155,(R Z5401 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R Z6162 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z576,(R Z4192 u84 84),Z6961,Z576⟩,⟨Z1356,(R Z5036 u106 106),(R Z7689 u94 94),Z1356⟩,⟨Z2367,(R Z5660 u96 96),Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z6311,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4488 u106 106),(R Z7124 u94 94),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5166,(R (R Z7801 u104 104) u118 118),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z5857,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z6520 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z6547,(R u65 Z24 65)⟩,⟨Z758,(R Z4621 u106 106),(R Z7152 u104 104),Z758⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5195 u84 84),(R Z7838 u118 118),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z5918,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,Z6670,(R u1 Z201 1)⟩,⟨(R u24 Z988 24),(R Z4788 u96 96),(R Z7341 u118 118),(R u24 Z988 24)⟩,⟨Z2016,(R Z5312 u84 84),Z2016,Z2016⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6068,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4020,(R (R Z6832 u94 94) u104 104),(R u1 Z426 1)⟩,⟨(R u24 Z1196 24),(R Z4935 u84 84),Z7609,(R u24 Z1196 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R (R Z5457 u87 87) u96 96) u106 106),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3112,Z6204,Z3112,Z3112⟩⟩,⟨⟨Z618,Z4268,(R Z6999 u118 118),Z618⟩,⟨Z1404,(R (R Z5062 u84 84) u96 96),(R (R (R Z7716 u94 94) u104 104) u118 118),Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5735 u96 96) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z6418,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z6575 u104 104),(R u1 Z41 1)⟩,⟨(R Z810 u96 96),(R Z4672 u106 106),Z7185,(R Z810 u96 96)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5218 u84 84) u87 87),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2690 100),Z5978,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u38 Z262 38),Z3771,(R Z6710 u118 118),(R u38 Z262 38)⟩,⟨(R Z1075 u87 87),(R Z4838 u96 96),(R Z7382 u104 104),(R Z1075 u87 87)⟩,⟨Z2050,Z5347,Z2050,Z2050⟩,⟨(R u113 Z2958 113),Z6098,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z481,Z4092,(R Z6865 u104 104),Z481⟩,⟨(R u90 Z1264 90),(R Z4963 u87 87),(R Z7639 u94 94),(R u90 Z1264 90)⟩,⟨Z2330,(R Z5495 u87 87),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z6242,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z677,(R Z4324 u87 87),(R Z7036 u118 118),Z677⟩,⟨Z1470,Z5083,Z7744,Z1470⟩,⟨(R u113 Z2526 113),(R Z5752 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3316 u96 96),Z6455,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z6608,(R u1 Z89 1)⟩,⟨(R u90 Z907 90),Z4720,(R Z7244 u94 94),(R u90 Z907 90)⟩,⟨(R Z1920 u102 102),(R Z5254 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2767 38),(R Z6004 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3847,(R Z6741 u104 104),(R u15 Z308 15)⟩,⟨(R u24 Z1092 24),Z4881,Z7450,(R u24 Z1092 24)⟩,⟨(R Z2131 u106 106),(R Z5369 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3006 90),Z6138,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4146 u96 96),Z6902,(R u15 Z531 15)⟩,⟨(R u90 Z1329 90),(R Z5007 u96 96),(R Z7670 u104 104),(R u90 Z1329 90)⟩,⟨Z2355,(R Z5625 u106 106),Z2355,Z2355⟩,⟨Z3203,Z6278,Z3203,Z3203⟩⟩,⟨⟨Z712,Z4440,Z7106,Z712⟩,⟨Z1514,(R Z5127 u96 96),(R Z7766 u118 118),Z1514⟩,⟨(R u49 Z2543 49),(R Z5841 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,Z6490,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3689,(R Z6642 u104 104),Z158⟩,⟨Z972,(R Z4761 u106 106),(R (R Z7276 u104 104) u118 118),Z972⟩,⟨(R u38 Z1938 38),(R (R Z5294 u84 84) u106 106),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2846 127),Z6032,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3878,Z6783,(R u24 Z369 24)⟩,⟨Z1142,Z4902,(R Z7587 u94 94),Z1142⟩,⟨Z2189,Z5406,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6168,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4208 u84 84),Z6972,(R Z588 u44 44)⟩,⟨Z1369,Z5042,(R Z7694 u94 94),Z1369⟩,⟨Z2384,(R Z5689 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z6334,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4500,Z7129,(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),(R Z5173 u106 106),Z7807,(R u24 Z1617 24)⟩,⟨Z2594,Z5862,Z2594,Z2594⟩,⟨Z3463,(R (R Z6526 u94 94) u118 118),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z6534,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R (R Z4527 u96 96) u106 106),(R Z7135 u118 118),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5180,(R Z7817 u118 118),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2606 49),Z5869,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3699,(R Z6650 u104 104),(R Z166 u36 36)⟩,⟨(R u24 Z977 24),(R (R Z4769 u84 84) u87 87),(R Z7292 u118 118),(R u24 Z977 24)⟩,⟨(R u38 Z1943 38),(R Z5300 u84 84),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2862,Z6040,Z2862,Z2862⟩⟩,⟨⟨(R Z401 u104 104),Z3883,Z6810,(R Z401 u104 104)⟩,⟨(R u24 Z1185 24),Z4917,Z7593,(R u24 Z1185 24)⟩,⟨(R u108 Z2217 108),Z5413,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3086,Z6184,Z3086,Z3086⟩⟩,⟨⟨Z599,(R Z4232 u84 84),(R Z6982 u94 94),Z599⟩,⟨Z1388,Z5047,(R Z7702 u94 94),Z1388⟩,⟨(R Z2398 u102 102),Z5707,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),Z6346,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z6559,(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4636,Z7159,(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),(R Z5202 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,(R Z5947 u118 118),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z6694 u118 118),(R u65 Z221 65)⟩,⟨Z1037,(R Z4800 u87 87),Z7358,Z1037⟩,⟨(R Z2027 u104 104),(R (R Z5320 u87 87) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6075 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4036,Z6840,(R u65 Z446 65)⟩,⟨(R u24 Z1201 24),(R Z4941 u96 96),(R Z7615 u104 104),(R u24 Z1201 24)⟩,⟨Z2295,(R (R Z5462 u87 87) u96 96),Z2295,Z2295⟩,⟨Z3119,Z6212,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R Z4286 u106 106),Z7013,(R u15 Z634 15)⟩,⟨(R Z1415 u26 26),(R Z5069 u84 84),(R (R Z7730 u94 94) u118 118),(R Z1415 u26 26)⟩,⟨Z2478,(R Z5740 u96 96),Z2478,Z2478⟩,⟨(R u63 Z3270 63),Z6426,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R Z6594 u118 118),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4684,(R Z7220 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5236 u84 84) u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2706 49),(R Z5987 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z281,Z3799,Z6718,Z281⟩,⟨(R u24 Z1080 24),(R (R Z4852 u96 96) u106 106),(R Z7421 u118 118),(R u24 Z1080 24)⟩,⟨Z2095,(R Z5352 u96 96),Z2095,Z2095⟩,⟨Z2976,Z6108,Z2976,Z2976⟩⟩,⟨⟨Z486,Z4106,Z6878,Z486⟩,⟨Z1273,Z4987,Z7646,Z1273⟩,⟨Z2343,(R Z5503 u87 87),Z2343,Z2343⟩,⟨Z3184,Z6254,Z3184,Z3184⟩⟩,⟨⟨Z691,(R Z4348 u87 87),(R Z7066 u118 118),Z691⟩,⟨(R Z1494 u94 94),(R (R Z5091 u87 87) u96 96),(R Z7750 u104 104),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),Z5823,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R Z6466 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z6620,(R u65 Z115 65)⟩,⟨Z934,Z4735,Z7253,Z934⟩,⟨(R u38 Z1927 38),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2808 63),Z6018,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3859,Z6752,(R u15 Z318 15)⟩,⟨Z1108,Z4889,(R Z7470 u104 104),Z1108⟩,⟨Z2142,Z5393,Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z6144 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4172,(R Z6925 u104 104),(R u79 Z551 79)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5029 u106 106),Z7677,(R (R u90 Z1337 90) u94 94)⟩,⟨Z2360,Z5640,Z2360,Z2360⟩,⟨(R Z3226 u94 94),(R Z6288 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),Z4456,Z7114,(R Z721 u94 94)⟩,⟨(R Z1522 u26 26),(R Z5140 u96 96),(R Z7778 u104 104),(R Z1522 u26 26)⟩,⟨(R u49 Z2548 49),(R Z5848 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z6496 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,Z6538,(R u1 Z14 1)⟩,⟨(R u79 Z750 79),(R Z4534 u96 96),Z7144,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R Z7822 u104 104),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z5886,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3710,Z6660,(R u100 Z176 100)⟩,⟨(R u24 Z981 24),(R (R Z4777 u84 84) u106 106),Z7331,(R u24 Z981 24)⟩,⟨(R u38 Z1950 38),(R Z5304 u84 84),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u24 Z2875 24),Z6054,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z3946 u106 106),(R Z6816 u118 118),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1189 24),(R Z4924 u84 84),Z7597,(R u24 Z1189 24)⟩,⟨(R u108 Z2224 108),(R (R Z5443 u87 87) u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3095 u44 44),(R Z6192 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z605,(R Z4248 u84 84),(R (R Z6990 u94 94) u118 118),Z605⟩,⟨Z1393,Z5052,(R Z7706 u94 94),Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5728 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6407 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R Z6563 u118 118),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z4650 u106 106),Z7169,(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),(R Z5206 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2671 u36 36),Z5960,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z6700,(R u65 Z232 65)⟩,⟨Z1046,(R (R Z4806 u87 87) u106 106),(R Z7363 u104 104),Z1046⟩,⟨(R u38 Z2033 38),(R Z5324 u87 87),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2932 49),Z6087,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4056 u84 84),(R Z6846 u118 118),(R u65 Z452 65)⟩,⟨Z1235,Z4947,(R Z7628 u118 118),Z1235⟩,⟨Z2318,(R Z5484 u87 87),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6226 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4306,(R Z7018 u104 104),(R u79 Z648 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5073 u87 87),(R Z7734 u104 104),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2504 u104 104),(R Z5744 u96 96),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6442 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,Z6599,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4700,Z7230,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1874 38),(R Z5243 u84 84),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2739 113),Z5992,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z290,Z3814,(R Z6724 u104 104),Z290⟩,⟨Z1085,(R Z4857 u96 96),(R Z7440 u94 94),Z1085⟩,⟨Z2107,Z5358,Z2107,Z2107⟩,⟨(R Z2987 u26 26),Z6124,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4124 u84 84),Z6884,(R u90 Z497 90)⟩,⟨(R u90 Z1316 90),(R Z4991 u96 96),Z7651,(R u90 Z1316 90)⟩,⟨Z2348,(R Z5507 u87 87),Z2348,Z2348⟩,⟨Z3195,Z6260,Z3195,Z3195⟩⟩,⟨⟨Z696,(R Z4360 u87 87),(R Z7075 u104 104),Z696⟩,⟨Z1499,(R Z5099 u87 87),Z7755,Z1499⟩,⟨(R u113 Z2535 113),Z5828,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,Z6472,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z6626,(R u65 Z126 65)⟩,⟨Z963,(R Z4744 u106 106),(R Z7265 u104 104),Z963⟩,⟨(R u38 Z1931 38),(R (R Z5265 u84 84) u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2821 63),(R Z6024 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,Z6767,(R u79 Z335 79)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4893,(R Z7484 u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2146,(R Z5398 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6156,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z565,Z4184,Z6936,Z565⟩,⟨Z1343,Z5033,(R Z7685 u118 118),Z1343⟩,⟨Z2364,(R (R Z5656 u96 96) u106 106),Z2364,Z2364⟩,⟨(R u63 Z3232 63),Z6302,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4470 u96 96),(R Z7118 u94 94),(R u15 Z727 15)⟩,⟨Z1553,(R Z5145 u96 96),(R Z7797 u104 104),Z1553⟩,⟨(R u113 Z2569 113),Z5854,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,(R (R Z6507 u94 94) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z6543 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R Z4548 u96 96),Z7149,(R u79 Z754 79)⟩,⟨(R u38 Z1729 38),Z5191,(R (R Z7830 u104 104) u118 118),(R u38 Z1729 38)⟩,⟨(R u113 Z2633 113),Z5903,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3722,(R Z6666 u118 118),(R Z188 u84 84)⟩,⟨Z985,(R Z4782 u84 84),Z7335,Z985⟩,⟨Z2001,(R Z5309 u84 84),Z2001,Z2001⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6063,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3992 u87 87),(R Z6822 u104 104),(R u1 Z415 1)⟩,⟨(R u24 Z1193 24),(R (R Z4930 u84 84) u106 106),(R Z7603 u118 118),(R u24 Z1193 24)⟩,⟨(R u108 Z2274 108),(R Z5452 u87 87),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3107 108),Z6199,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4262,Z6995,(R u108 Z610 108)⟩,⟨Z1401,(R (R Z5058 u84 84) u87 87),(R Z7711 u94 94),Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5732 u96 96) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z6412,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z6568,(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R Z4660 u106 106),Z7176,(R u79 Z789 79)⟩,⟨(R u100 Z1847 100),(R (R (R Z5211 u84 84) u87 87) u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2681 100),Z5966,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,Z6706,(R u65 Z239 65)⟩,⟨(R Z1070 u87 87),(R Z4811 u87 87),(R Z7379 u104 104),(R Z1070 u87 87)⟩,⟨(R u38 Z2044 38),(R Z5341 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2947 113),(R Z6094 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z463,Z4072,(R Z6861 u118 118),Z463⟩,⟨(R Z1259 u26 26),Z4951,(R Z7632 u118 118),(R Z1259 u26 26)⟩,⟨Z2327,(R (R Z5490 u87 87) u106 106),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6231,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4312,Z7026,(R u79 Z659 79)⟩,⟨Z1454,Z5080,Z7740,Z1454⟩,⟨(R u49 Z2518 49),(R Z5749 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z6450 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R Z6604 u104 104),(R u65 Z70 65)⟩,⟨Z887,Z4712,(R Z7238 u94 94),Z887⟩,⟨Z1912,(R (R Z5247 u84 84) u96 96),Z1912,Z1912⟩,⟨(R Z2750 u118 118),Z5998,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3830,Z6736,(R Z298 u102 102)⟩,⟨(R u24 Z1089 24),Z4878,(R Z7446 u104 104),(R u24 Z1089 24)⟩,⟨Z2122,(R (R Z5366 u96 96) u106 106),Z2122,Z2122⟩,⟨(R u90 Z2995 90),Z6132,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z512,(R Z4132 u87 87),Z6895,Z512⟩,⟨(R u90 Z1323 90),(R Z5004 u96 96),(R Z7665 u118 118),(R u90 Z1323 90)⟩,⟨Z2352,(R Z5605 u96 96),Z2352,Z2352⟩,⟨Z3200,(R Z6268 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z706,(R Z4368 u87 87),Z7099,Z706⟩,⟨Z1508,(R Z5120 u106 106),Z7763,Z1508⟩,⟨(R u113 Z2540 113),(R Z5838 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z6486 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R Z6632 u104 104),(R u65 Z130 65)⟩,⟨(R Z967 u84 84),(R Z4751 u84 84),(R Z7272 u104 104),(R Z967 u84 84)⟩,⟨(R u38 Z1935 38),(R Z5289 u84 84),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2834 127),Z6028,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3874,(R Z6772 u104 104),Z353⟩,⟨(R u24 Z1133 24),Z4899,(R Z7579 u94 94),(R u24 Z1133 24)⟩,⟨Z2156,(R Z5402 u106 106),Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R Z6163 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z577,(R (R Z4196 u84 84) u87 87),Z6962,Z577⟩,⟨Z1363,(R Z5038 u106 106),(R (R Z7690 u94 94) u104 104),Z1363⟩,⟨(R u38 Z2368 38),(R Z5661 u96 96),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3239 63),Z6316,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4492,(R Z7125 u94 94),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5168,(R Z7802 u104 104),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2576 113),Z5858,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,(R Z6522 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6548,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4624 u106 106),(R Z7154 u104 104),(R u15 Z759 15)⟩,⟨Z1765,(R Z5196 u84 84),Z7839,Z1765⟩,⟨Z2645,Z5923,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z206 1),Z3737,Z6672,(R u1 Z206 1)⟩,⟨(R u24 Z989 24),Z4791,(R Z7343 u94 94),(R u24 Z989 24)⟩,⟨Z2019,(R Z5314 u87 87),Z2019,Z2019⟩,⟨Z2912,Z6070,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),(R Z4024 u106 106),(R Z6835 u94 94),(R u65 Z434 65)⟩,⟨(R u24 Z1197 24),(R Z4936 u84 84),(R Z7610 u118 118),(R u24 Z1197 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5458 u87 87) u96 96),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3113 108),(R Z6206 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4270 u96 96),Z7000,(R u15 Z620 15)⟩,⟨Z1411,(R Z5065 u84 84),(R (R Z7717 u94 94) u104 104),Z1411⟩,⟨Z2454,(R (R Z5736 u96 96) u106 106),Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z6420,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z6576 u104 104),(R u1 Z42 1)⟩,⟨Z811,Z4674,(R Z7191 u94 94),Z811⟩,⟨(R u100 Z1854 100),(R (R Z5219 u84 84) u87 87),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2695 u84 84),Z5980,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u38 Z267 38),Z3773,(R Z6711 u118 118),(R u38 Z267 38)⟩,⟨Z1076,(R Z4842 u106 106),(R Z7393 u118 118),Z1076⟩,⟨(R Z2055 u36 36),Z5348,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2961,Z6099,Z2961,Z2961⟩⟩,⟨⟨(R Z482 u26 26),(R Z4096 u106 106),(R Z6866 u104 104),(R Z482 u26 26)⟩,⟨(R u90 Z1265 90),(R Z4964 u87 87),(R (R Z7641 u94 94) u118 118),(R u90 Z1265 90)⟩,⟨Z2331,(R Z5496 u87 87),Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z6244,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z683,(R (R Z4326 u87 87) u96 96),Z7041,Z683⟩,⟨Z1471,Z5085,Z7745,Z1471⟩,⟨(R u113 Z2527 113),(R Z5817 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z6456,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,Z6615,(R u1 Z90 1)⟩,⟨(R u90 Z908 90),Z4724,(R Z7245 u94 94),(R u90 Z908 90)⟩,⟨(R Z1922 u102 102),(R Z5255 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2769 38),Z6006,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,Z6742,(R u15 Z309 15)⟩,⟨Z1093,(R Z4883 u106 106),(R Z7451 u118 118),Z1093⟩,⟨(R Z2133 u106 106),(R Z5370 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u90 Z3009 90),Z6139,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4148 u96 96),Z6907,(R u79 Z539 79)⟩,⟨(R u90 Z1330 90),(R Z5008 u96 96),(R (R Z7671 u104 104) u118 118),(R u90 Z1330 90)⟩,⟨(R u38 Z2356 38),Z5628,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3209,Z6280,Z3209,Z3209⟩⟩,⟨⟨Z715,(R Z4444 u106 106),Z7108,Z715⟩,⟨Z1515,Z5132,Z7767,Z1515⟩,⟨(R u49 Z2544 49),(R Z5842 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,Z6492,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z162,Z3690,(R Z6643 u104 104),Z162⟩,⟨Z973,Z4762,(R Z7277 u104 104),Z973⟩,⟨(R u38 Z1939 38),(R (R Z5295 u84 84) u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2849 127),Z6034,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3879,(R Z6791 u118 118),(R u24 Z372 24)⟩,⟨Z1148,Z4905,Z7588,Z1148⟩,⟨Z2203,Z5408,Z2203,Z2203⟩,⟨Z3071,Z6170,Z3071,Z3071⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4210 u84 84) u96 96),Z6974,(R Z590 u44 44)⟩,⟨Z1370,Z5043,(R (R Z7695 u94 94) u118 118),Z1370⟩,⟨Z2390,Z5693,Z2390,Z2390⟩,⟨(R u127 Z3249 127),Z6336,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4508,(R Z7130 u104 104),(R u79 Z742 79)⟩,⟨(R u24 Z1620 24),(R Z5174 u106 106),Z7812,(R u24 Z1620 24)⟩,⟨(R u49 Z2595 49),Z5863,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R (R Z6527 u94 94) u118 118),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z6535,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R (R Z4528 u96 96) u106 106),Z7136,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5181,(R Z7819 u104 104),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z5870,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3703,(R Z6651 u104 104),(R Z167 u36 36)⟩,⟨Z978,(R Z4772 u84 84),Z7297,Z978⟩,⟨(R u38 Z1944 38),(R Z5301 u84 84),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2870,Z6042,Z2870,Z2870⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3885,(R Z6811 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1186 24),Z4920,Z7594,(R u24 Z1186 24)⟩,⟨(R u108 Z2218 108),Z5414,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3089,Z6186,Z3089,Z3089⟩⟩,⟨⟨(R u108 Z601 108),(R Z4236 u84 84),(R Z6984 u94 94),(R u108 Z601 108)⟩,⟨Z1389,Z5048,(R (R Z7703 u94 94) u118 118),Z1389⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5725 u96 96) u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),Z6402,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,Z6560,(R u65 Z30 65)⟩,⟨(R u15 Z764 15),Z4640,Z7162,(R u15 Z764 15)⟩,⟨(R u100 Z1796 100),(R Z5203 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2668 u36 36),Z5955,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z6695 u118 118),(R u65 Z225 65)⟩,⟨Z1038,(R Z4801 u87 87),Z7359,Z1038⟩,⟨(R Z2028 u104 104),(R Z5321 u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6076 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4040,(R Z6841 u104 104),(R u65 Z447 65)⟩,⟨(R u24 Z1202 24),Z4944,(R (R Z7616 u104 104) u118 118),(R u24 Z1202 24)⟩,⟨Z2300,(R (R Z5463 u87 87) u96 96),Z2300,Z2300⟩,⟨Z3124,Z6220,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4288 u106 106),(R Z7014 u118 118),(R u79 Z645 79)⟩,⟨(R Z1420 u26 26),(R Z5070 u84 84),(R Z7731 u94 94),(R Z1420 u26 26)⟩,⟨(R Z2479 u44 44),(R Z5741 u96 96),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3271 63),Z6428,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R Z6595 u118 118),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4688,Z7223,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5239 u84 84),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2707 49),(R Z5988 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3800,(R Z6720 u94 94),Z284⟩,⟨Z1081,(R Z4853 u96 96),Z7422,Z1081⟩,⟨Z2099,Z5355,Z2099,Z2099⟩,⟨Z2977,Z6110,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z488 90),Z4112,(R Z6879 u118 118),(R u90 Z488 90)⟩,⟨Z1277,Z4988,Z7648,Z1277⟩,⟨Z2344,(R Z5504 u87 87),Z2344,Z2344⟩,⟨Z3188,Z6255,Z3188,Z3188⟩⟩,⟨⟨Z693,(R Z4352 u87 87),Z7070,Z693⟩,⟨(R Z1495 u94 94),(R Z5094 u87 87),(R Z7751 u104 104),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),Z5824,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z6467 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z6622 u118 118),(R u65 Z116 65)⟩,⟨Z935,(R Z4736 u87 87),Z7254,Z935⟩,⟨(R u38 Z1928 38),(R (R Z5262 u84 84) u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2811 63),Z6019,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R Z6757 u104 104),(R u15 Z320 15)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4890,(R Z7471 u104 104),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2143,Z5394,Z2143,Z2143⟩,⟨(R u63 Z3036 63),Z6146,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4174,Z6929,(R u79 Z555 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5030,Z7682,(R (R u90 Z1339 90) u94 94)⟩,⟨Z2361,Z5643,Z2361,Z2361⟩,⟨(R (R Z3227 u94 94) u118 118),Z6290,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z722 u94 94),Z4460,Z7115,(R Z722 u94 94)⟩,⟨(R Z1523 u26 26),(R (R Z5141 u96 96) u106 106),(R Z7779 u104 104),(R Z1523 u26 26)⟩,⟨(R u49 Z2549 49),(R Z5849 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,(R Z6500 u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z6539,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4536 u96 96),(R Z7145 u104 104),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5187,(R Z7827 u104 104),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z5890,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z178,Z3716,Z6662,Z178⟩,⟨(R u24 Z982 24),(R Z4778 u84 84),(R Z7332 u94 94),(R u24 Z982 24)⟩,⟨Z1977,(R Z5306 u84 84),Z1977,Z1977⟩,⟨(R u24 Z2878 24),Z6056,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z406,Z3959,Z6817,Z406⟩,⟨(R u24 Z1190 24),(R Z4925 u84 84),(R Z7598 u104 104),(R u24 Z1190 24)⟩,⟨Z2229,(R (R Z5447 u87 87) u106 106),Z2229,Z2229⟩,⟨(R Z3096 u44 44),Z6194,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4252 u84 84),Z6992,(R u108 Z606 108)⟩,⟨Z1394,Z5053,(R Z7708 u94 94),Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5729 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6408 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z6564 u118 118),Z35⟩,⟨(R u79 Z785 79),(R Z4652 u106 106),(R Z7170 u118 118),(R u79 Z785 79)⟩,⟨Z1808,(R Z5207 u84 84),Z1808,Z1808⟩,⟨(R Z2673 u36 36),Z5962,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z6702 u118 118),(R u65 Z233 65)⟩,⟨Z1048,(R Z4807 u87 87),(R Z7370 u104 104),Z1048⟩,⟨(R u38 Z2034 38),(R Z5325 u87 87),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2940 113),Z6088,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z4058,Z6847,Z455⟩,⟨Z1247,Z4948,Z7629,Z1247⟩,⟨Z2319,(R Z5485 u87 87),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6227 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4308,(R Z7019 u104 104),(R u79 Z656 79)⟩,⟨Z1447,Z5075,Z7735,Z1447⟩,⟨(R u49 Z2509 49),(R Z5746 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z6443 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,Z6600,(R u65 Z67 65)⟩,⟨Z864,Z4704,(R Z7231 u104 104),Z864⟩,⟨Z1887,(R Z5244 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2743 113),Z5994,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3816,(R Z6729 u118 118),(R Z295 u102 102)⟩,⟨Z1086,(R Z4858 u96 96),(R (R Z7442 u94 94) u118 118),Z1086⟩,⟨Z2108,Z5360,Z2108,Z2108⟩,⟨(R Z2989 u26 26),(R Z6126 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),Z4126,(R Z6890 u94 94),(R u90 Z499 90)⟩,⟨(R u90 Z1317 90),Z4997,(R Z7653 u104 104),(R u90 Z1317 90)⟩,⟨Z2349,(R Z5587 u96 96),Z2349,Z2349⟩,⟨Z3196,Z6262,Z3196,Z3196⟩⟩,⟨⟨Z697,(R Z4362 u87 87),Z7078,Z697⟩,⟨Z1502,(R Z5100 u87 87),Z7756,Z1502⟩,⟨(R u113 Z2536 113),Z5832,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,Z6478,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z6628,(R u65 Z127 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4747,Z7268,(R (R Z964 u84 84) u87 87)⟩,⟨(R u38 Z1932 38),(R (R Z5266 u84 84) u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2823 63),Z6025,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R Z6768 u94 94),(R u79 Z341 79)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4894,(R Z7488 u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2153,(R Z5399 u106 106),Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z6158,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,Z4188,(R Z6939 u104 104),Z567⟩,⟨Z1349,Z5034,(R Z7687 u118 118),Z1349⟩,⟨(R u38 Z2365 38),(R Z5657 u96 96),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3233 63),(R Z6306 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4472 u96 96),(R Z7120 u94 94),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5146 u96 96),(R Z7799 u104 104),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z5855,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R Z6510 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R Z6544 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R Z4550 u96 96),(R Z7150 u118 118),(R u79 Z755 79)⟩,⟨(R u38 Z1730 38),Z5192,(R Z7831 u104 104),(R u38 Z1730 38)⟩,⟨(R u113 Z2634 113),(R Z5911 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3724,(R Z6667 u118 118),Z194⟩,⟨Z986,(R Z4783 u84 84),(R Z7336 u104 104),Z986⟩,⟨Z2002,(R Z5310 u84 84),Z2002,Z2002⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6064,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4000,Z6826,(R u1 Z421 1)⟩,⟨(R u24 Z1194 24),(R Z4933 u84 84),Z7604,(R u24 Z1194 24)⟩,⟨(R u108 Z2275 108),(R Z5453 u87 87),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3109 108),Z6200,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4264,Z6997,(R u108 Z611 108)⟩,⟨Z1402,(R Z5060 u84 84),(R (R Z7714 u94 94) u104 104),Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5733 u96 96) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z6414,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,Z6572,(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R Z4664 u106 106),(R Z7181 u104 104),(R u79 Z791 79)⟩,⟨(R u100 Z1848 100),(R (R Z5214 u84 84) u87 87),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2685 100),Z5968,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z247,Z3767,Z6707,Z247⟩,⟨(R Z1072 u87 87),(R Z4812 u87 87),(R Z7380 u104 104),(R Z1072 u87 87)⟩,⟨(R u38 Z2045 38),Z5344,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2952 113),(R Z6095 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,Z4076,Z6862,Z472⟩,⟨(R Z1260 u26 26),(R (R Z4955 u87 87) u96 96),(R Z7633 u94 94),(R Z1260 u26 26)⟩,⟨Z2328,(R (R Z5491 u87 87) u106 106),Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z6232,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4320 u87 87),(R Z7032 u118 118),(R u79 Z660 79)⟩,⟨Z1455,(R Z5081 u106 106),(R Z7741 u104 104),Z1455⟩,⟨(R u49 Z2524 49),(R Z5750 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R Z6452 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z6606,(R u65 Z71 65)⟩,⟨(R Z888 u26 26),Z4714,(R Z7240 u94 94),(R Z888 u26 26)⟩,⟨(R Z1918 u102 102),(R Z5250 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2756 38),Z6000,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R Z299 u102 102),Z3842,(R Z6737 u94 94),(R Z299 u102 102)⟩,⟨(R u24 Z1090 24),Z4879,Z7447,(R u24 Z1090 24)⟩,⟨Z2125,(R Z5367 u96 96),Z2125,Z2125⟩,⟨(R u90 Z2998 90),Z6134,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4140,(R Z6899 u118 118),(R u15 Z518 15)⟩,⟨(R u90 Z1324 90),(R (R Z5005 u96 96) u106 106),(R Z7667 u104 104),(R u90 Z1324 90)⟩,⟨(R u38 Z2353 38),(R Z5606 u96 96),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3201,Z6270,Z3201,Z3201⟩⟩,⟨⟨Z708,Z4424,(R Z7100 u104 104),Z708⟩,⟨Z1509,Z5121,(R Z7764 u118 118),Z1509⟩,⟨Z2541,(R Z5839 u106 106),Z2541,Z2541⟩,⟨Z3359,(R Z6487 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z6639 u104 104),Z139⟩,⟨(R Z969 u87 87),Z4756,(R Z7274 u104 104),(R Z969 u87 87)⟩,⟨(R u38 Z1936 38),(R (R Z5292 u84 84) u106 106),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2837 127),Z6030,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3875,Z6775,(R u24 Z365 24)⟩,⟨(R u24 Z1136 24),Z4900,(R (R Z7581 u94 94) u104 104),(R u24 Z1136 24)⟩,⟨(R Z2158 u44 44),Z5404,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6164 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R Z4204 u84 84),(R Z6969 u118 118),Z579⟩,⟨Z1364,(R Z5039 u106 106),(R Z7691 u94 94),Z1364⟩,⟨Z2377,(R Z5662 u96 96),Z2377,Z2377⟩,⟨(R u63 Z3242 63),(R Z6322 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4496,(R (R Z7126 u94 94) u118 118),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5171,Z7804,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2577 113),Z5859,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3460,(R Z6523 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z6555,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4628,(R Z7155 u104 104),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R (R Z5197 u84 84) u96 96),Z7850,(R Z1786 u36 36)⟩,⟨Z2647,Z5931,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z207 1),Z3738,Z6690,(R u1 Z207 1)⟩,⟨Z990,Z4795,(R Z7349 u94 94),Z990⟩,⟨Z2022,(R Z5315 u87 87),Z2022,Z2022⟩,⟨(R u49 Z2914 49),Z6071,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4028,(R Z6836 u94 94),(R u65 Z437 65)⟩,⟨(R u24 Z1198 24),(R Z4937 u87 87),Z7611,(R u24 Z1198 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5459 u87 87) u96 96),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3115,(R Z6207 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),(R Z4272 u96 96),(R Z7009 u104 104),(R u15 Z621 15)⟩,⟨Z1412,(R (R Z5066 u84 84) u106 106),(R Z7722 u94 94),Z1412⟩,⟨(R Z2475 u44 44),(R (R Z5737 u96 96) u106 106),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6422 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z6580,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4676,(R Z7195 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5220 u84 84) u87 87),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2700,Z5982,Z2700,Z2700⟩⟩,⟨⟨Z268,Z3774,(R Z6712 u118 118),Z268⟩,⟨(R u24 Z1077 24),Z4847,(R Z7395 u118 118),(R u24 Z1077 24)⟩,⟨Z2083,Z5349,Z2083,Z2083⟩,⟨Z2965,Z6102,Z2965,Z2965⟩⟩,⟨⟨(R Z483 u26 26),Z4098,(R (R Z6867 u104 104) u118 118),(R Z483 u26 26)⟩,⟨(R u90 Z1267 90),Z4979,(R Z7642 u94 94),(R u90 Z1267 90)⟩,⟨Z2338,(R Z5499 u87 87),Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z6246,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R (R Z4328 u87 87) u96 96),(R Z7046 u104 104),Z688⟩,⟨Z1473,Z5086,(R Z7746 u118 118),Z1473⟩,⟨(R u113 Z2528 113),(R Z5818 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z6458,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z6616,(R u1 Z91 1)⟩,⟨(R Z913 u84 84),Z4728,(R (R Z7246 u94 94) u118 118),(R Z913 u84 84)⟩,⟨Z1923,(R Z5256 u84 84),Z1923,Z1923⟩,⟨(R u38 Z2773 38),Z6008,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3849,(R Z6746 u118 118),(R u15 Z314 15)⟩,⟨Z1094,(R Z4885 u106 106),Z7452,Z1094⟩,⟨(R Z2134 u106 106),(R Z5371 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),Z6140,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4160,(R Z6910 u104 104),(R u79 Z543 79)⟩,⟨(R u90 Z1334 90),(R Z5009 u96 96),(R Z7672 u104 104),(R u90 Z1334 90)⟩,⟨(R u38 Z2357 38),(R Z5634 u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,Z6282,Z3215,Z3215⟩⟩,⟨⟨(R Z718 u94 94),Z4448,Z7109,(R Z718 u94 94)⟩,⟨Z1516,Z5134,(R Z7768 u118 118),Z1516⟩,⟨(R u49 Z2545 49),(R Z5843 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R Z6493 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3691,(R (R Z6646 u104 104) u118 118),(R Z163 u36 36)⟩,⟨Z974,Z4766,Z7287,Z974⟩,⟨(R u38 Z1940 38),(R (R Z5297 u84 84) u106 106),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2855 u87 87),Z6035,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z380,Z3880,Z6792,Z380⟩,⟨Z1155,Z4909,Z7589,Z1155⟩,⟨Z2204,Z5409,Z2204,Z2204⟩,⟨Z3073,Z6172,Z3073,Z3073⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4212 u84 84) u96 96),(R Z6975 u104 104),(R Z591 u44 44)⟩,⟨Z1371,Z5044,(R Z7696 u94 94),Z1371⟩,⟨(R (R Z2395 u102 102) u106 106),Z5694,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),Z6338,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4512,Z7131,(R u79 Z743 79)⟩,⟨Z1629,(R Z5177 u106 106),(R Z7813 u118 118),Z1629⟩,⟨(R u49 Z2596 49),Z5864,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R (R Z6528 u94 94) u118 118),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z6536,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4530 u96 96),(R Z7138 u104 104),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5182,(R Z7820 u104 104),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z5872,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z172,Z3704,(R Z6652 u104 104),Z172⟩,⟨Z979,(R (R Z4773 u84 84) u96 96),Z7322,Z979⟩,⟨(R u38 Z1946 38),(R Z5302 u84 84),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2871,Z6050,Z2871,Z2871⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3886,Z6812,(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1187 24),(R Z4921 u84 84),(R Z7595 u118 118),(R u24 Z1187 24)⟩,⟨(R u108 Z2219 108),Z5416,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),Z6188,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z602,(R Z4240 u84 84),(R (R Z6985 u94 94) u104 104),Z602⟩,⟨Z1390,Z5050,(R Z7704 u94 94),Z1390⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5726 u96 96),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),Z6404,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,(R Z6561 u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),Z4644,Z7167,(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),(R Z5204 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2669,Z5956,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R Z6696 u118 118),(R u65 Z226 65)⟩,⟨Z1044,(R (R Z4802 u87 87) u96 96),(R Z7360 u118 118),Z1044⟩,⟨Z2029,(R Z5322 u87 87),Z2029,Z2029⟩,⟨(R u49 Z2929 49),Z6078,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4044,Z6842,(R u65 Z449 65)⟩,⟨(R u24 Z1205 24),(R Z4945 u106 106),(R Z7617 u104 104),(R u24 Z1205 24)⟩,⟨Z2314,(R (R Z5481 u87 87) u106 106),Z2314,Z2314⟩,⟨(R u63 Z3127 63),Z6222,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4292,Z7015,(R u79 Z646 79)⟩,⟨(R u90 Z1423 90),(R Z5071 u84 84),(R (R Z7732 u94 94) u118 118),(R u90 Z1423 90)⟩,⟨(R u108 Z2492 108),(R Z5742 u96 96),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3272 63),Z6438,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3604,(R Z6596 u118 118),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4692,Z7226,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5240 u84 84) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z5990,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z285,Z3810,Z6721,Z285⟩,⟨Z1083,(R Z4855 u96 96),(R Z7434 u94 94),Z1083⟩,⟨Z2104,(R Z5356 u106 106),Z2104,Z2104⟩,⟨Z2979,Z6118,Z2979,Z2979⟩⟩,⟨⟨(R u90 Z491 90),Z4116,(R Z6881 u118 118),(R u90 Z491 90)⟩,⟨Z1280,Z4989,Z7649,Z1280⟩,⟨Z2345,(R Z5505 u87 87),Z2345,Z2345⟩,⟨Z3190,Z6256,Z3190,Z3190⟩⟩,⟨⟨Z694,(R Z4354 u87 87),Z7072,Z694⟩,⟨(R Z1496 u94 94),(R Z5097 u87 87),(R (R Z7752 u104 104) u118 118),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),Z5826,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z6468 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R Z6623 u118 118),(R u65 Z117 65)⟩,⟨Z940,(R Z4740 u96 96),(R Z7255 u118 118),Z940⟩,⟨(R u38 Z1929 38),(R (R Z5263 u84 84) u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2814 63),(R Z6022 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,Z6760,(R u79 Z328 79)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4891,(R (R Z7472 u104 104) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2144,Z5396,Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z6154,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4176,(R Z6930 u118 118),(R u79 Z556 79)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5031,(R Z7683 u118 118),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u38 Z2362 38),Z5647,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6292,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z723 u94 94),Z4464,(R Z7116 u118 118),(R Z723 u94 94)⟩,⟨(R Z1525 u26 26),(R Z5142 u96 96),(R (R Z7780 u104 104) u118 118),(R Z1525 u26 26)⟩,⟨(R u49 Z2550 49),(R Z5851 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z6504 u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z6540,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z4540 u96 96),Z7146,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R (R Z7828 u104 104) u118 118),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z5891,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3718,Z6663,(R u100 Z180 100)⟩,⟨(R u24 Z983 24),(R Z4780 u84 84),Z7333,(R u24 Z983 24)⟩,⟨Z1978,(R Z5307 u84 84),Z1978,Z1978⟩,⟨(R (R Z2906 u104 104) u118 118),Z6061,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3980,(R Z6818 u94 94),(R u1 Z411 1)⟩,⟨(R u24 Z1191 24),(R (R Z4926 u84 84) u96 96),Z7599,(R u24 Z1191 24)⟩,⟨Z2241,(R Z5450 u87 87),Z2241,Z2241⟩,⟨(R Z3097 u44 44),Z6195,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4254 u87 87),Z6993,(R u108 Z607 108)⟩,⟨Z1399,Z5054,(R Z7709 u94 94),Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5730 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6410,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z6566,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R Z4656 u106 106),Z7171,(R u79 Z786 79)⟩,⟨Z1817,(R (R Z5209 u84 84) u87 87),Z1817,Z1817⟩,⟨Z2678,Z5963,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z6703 u118 118),(R u65 Z237 65)⟩,⟨Z1057,(R Z4809 u87 87),Z7374,Z1057⟩,⟨Z2038,(R Z5326 u87 87),Z2038,Z2038⟩,⟨(R u113 Z2943 113),Z6091,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z4060,(R Z6856 u104 104),Z459⟩,⟨Z1248,Z4949,(R Z7630 u118 118),Z1248⟩,⟨Z2321,(R Z5486 u87 87),Z2321,Z2321⟩,⟨(R u127 Z3152 127),(R Z6228 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4310,(R (R Z7020 u104 104) u118 118),(R u79 Z657 79)⟩,⟨Z1452,Z5076,Z7737,Z1452⟩,⟨(R u49 Z2511 49),(R Z5747 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z6444 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R Z6602 u104 104),(R u65 Z68 65)⟩,⟨(R Z885 u26 26),Z4708,Z7235,(R Z885 u26 26)⟩,⟨Z1891,(R Z5245 u84 84),Z1891,Z1891⟩,⟨(R u113 Z2744 113),Z5995,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3820,Z6730,(R Z296 u102 102)⟩,⟨(R u24 Z1087 24),(R Z4876 u106 106),Z7444,(R u24 Z1087 24)⟩,⟨Z2109,Z5362,Z2109,Z2109⟩,⟨(R Z2990 u26 26),Z6130,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z4128,Z6891,(R u90 Z502 90)⟩,⟨(R u90 Z1318 90),Z5000,(R Z7660 u104 104),(R u90 Z1318 90)⟩,⟨(R u38 Z2350 38),(R (R Z5601 u96 96) u106 106),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3197,Z6264,Z3197,Z3197⟩⟩,⟨⟨Z702,(R Z4364 u87 87),(R Z7080 u118 118),Z702⟩,⟨Z1503,(R Z5101 u87 87),(R Z7757 u118 118),Z1503⟩,⟨(R u113 Z2537 113),Z5833,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,Z6480,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R Z6630 u104 104),(R u65 Z128 65)⟩,⟨(R (R Z965 u84 84) u87 87),Z4748,Z7269,(R (R Z965 u84 84) u87 87)⟩,⟨(R u38 Z1933 38),(R (R Z5267 u84 84) u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2826 63),Z6026,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,Z6769,(R u79 Z344 79)⟩,⟨(R u24 Z1130 24),Z4895,Z7577,(R u24 Z1130 24)⟩,⟨Z2154,(R Z5400 u106 106),Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z6159,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z568,(R Z4190 u84 84),(R Z6944 u118 118),Z568⟩,⟨Z1355,Z5035,(R Z7688 u94 94),Z1355⟩,⟨(R u38 Z2366 38),(R Z5659 u96 96),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3235 63),Z6310,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4484,(R (R Z7121 u94 94) u104 104),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5147 u96 96),(R Z7800 u104 104),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2571 113),Z5856,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3454,(R Z6512 u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,Z6546,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z4552 u96 96),Z7151,(R u79 Z757 79)⟩,⟨(R Z1736 u36 36),(R (R Z5193 u84 84) u87 87),(R (R Z7832 u104 104) u118 118),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),Z5915,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R Z6668 u118 118),(R u1 Z200 1)⟩,⟨(R u24 Z987 24),(R Z4784 u87 87),Z7340,(R u24 Z987 24)⟩,⟨Z2015,(R Z5311 u84 84),Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u104 104),Z6067,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4008 u96 96),(R Z6829 u94 94),(R u1 Z424 1)⟩,⟨(R u24 Z1195 24),(R Z4934 u84 84),(R Z7605 u104 104),(R u24 Z1195 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5456 u87 87) u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3111 108),Z6202,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z612,Z4266,Z6998,Z612⟩,⟨Z1403,(R Z5061 u84 84),(R (R Z7715 u94 94) u104 104),Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5734 u96 96) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z6416,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z6574 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R Z4668 u106 106),Z7184,(R u79 Z793 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5215 u84 84) u87 87) u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2687 100),Z5970,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u38 Z251 38),Z3769,Z6708,(R u38 Z251 38)⟩,⟨Z1074,Z4834,(R (R Z7381 u104 104) u118 118),Z1074⟩,⟨(R u38 Z2046 38),(R Z5345 u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2955 113),(R Z6096 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4080 u96 96),(R Z6863 u104 104),(R Z480 u26 26)⟩,⟨(R u90 Z1262 90),(R Z4962 u87 87),(R (R Z7636 u94 94) u104 104),(R u90 Z1262 90)⟩,⟨Z2329,(R (R Z5492 u87 87) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z6234,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4322 u87 87),(R Z7034 u118 118),Z671⟩,⟨Z1465,Z5082,Z7742,Z1465⟩,⟨(R u113 Z2525 113),(R Z5751 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z6454,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z6607,Z88⟩,⟨(R Z889 u26 26),Z4716,(R (R Z7241 u94 94) u104 104),(R Z889 u26 26)⟩,⟨(R Z1919 u102 102),(R Z5253 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2761 38),(R Z6003 u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z300,Z3845,Z6738,Z300⟩,⟨(R u24 Z1091 24),Z4880,Z7449,(R u24 Z1091 24)⟩,⟨(R Z2130 u106 106),(R Z5368 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3004 90),Z6136,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4144,Z6900,(R u15 Z519 15)⟩,⟨(R u90 Z1328 90),(R Z5006 u96 96),(R Z7669 u104 104),(R u90 Z1328 90)⟩,⟨Z2354,(R Z5607 u96 96),Z2354,Z2354⟩,⟨Z3202,Z6272,Z3202,Z3202⟩⟩,⟨⟨Z710,(R Z4428 u96 96),(R Z7105 u118 118),Z710⟩,⟨Z1510,Z5123,Z7765,Z1510⟩,⟨(R u49 Z2542 49),(R Z5840 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R Z6488 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3688,(R Z6640 u104 104),Z141⟩,⟨(R u24 Z971 24),(R Z4757 u96 96),(R Z7275 u104 104),(R u24 Z971 24)⟩,⟨(R u38 Z1937 38),(R (R Z5293 u84 84) u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2840 127),Z6031,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,Z3876,Z6776,Z366⟩,⟨Z1141,Z4901,(R (R Z7586 u94 94) u118 118),Z1141⟩,⟨(R Z2162 u44 44),Z5405,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3062 127),Z6166,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4206 u84 84),Z6970,(R Z587 u44 44)⟩,⟨Z1366,(R Z5041 u106 106),(R Z7693 u94 94),Z1366⟩,⟨Z2378,Z5686,Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z6326,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4498,(R Z7127 u94 94),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5172 u106 106),Z7805,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u118 118),Z5861,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3462,(R (R Z6525 u94 94) u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,Z6556,(R u65 Z27 65)⟩,⟨(R u15 Z761 15),Z4632,(R (R Z7156 u104 104) u118 118),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R Z5200 u84 84),(R Z7851 u118 118),(R Z1787 u36 36)⟩,⟨Z2652,Z5939,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z211 1),Z3739,Z6691,(R u1 Z211 1)⟩,⟨Z1023,Z4796,(R (R Z7351 u94 94) u118 118),Z1023⟩,⟨(R Z2024 u104 104),(R (R Z5316 u87 87) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),Z6072,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R (R Z6837 u94 94) u118 118),(R u65 Z440 65)⟩,⟨(R u24 Z1199 24),Z4939,(R Z7612 u104 104),(R u24 Z1199 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5460 u87 87) u96 96),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3116 108),(R Z6208 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4282,Z7010,(R u15 Z622 15)⟩,⟨Z1413,(R Z5067 u84 84),(R (R Z7728 u94 94) u118 118),Z1413⟩,⟨(R Z2476 u44 44),(R Z5738 u96 96),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3268 63),(R Z6423 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z6590,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4678,(R Z7200 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5221 u84 84) u87 87),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2701 49),Z5984,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z275,Z3793,Z6713,Z275⟩,⟨(R u24 Z1078 24),Z4848,(R Z7397 u118 118),(R u24 Z1078 24)⟩,⟨Z2084,Z5350,Z2084,Z2084⟩,⟨Z2966,Z6104,Z2966,Z2966⟩⟩,⟨⟨(R Z484 u26 26),Z4100,(R Z6868 u104 104),(R Z484 u26 26)⟩,⟨(R u90 Z1268 90),(R Z4980 u96 96),Z7644,(R u90 Z1268 90)⟩,⟨Z2339,(R Z5501 u87 87),Z2339,Z2339⟩,⟨Z3177,Z6248,Z3177,Z3177⟩⟩,⟨⟨Z689,(R Z4340 u87 87),Z7052,Z689⟩,⟨Z1490,Z5087,Z7747,Z1490⟩,⟨(R u113 Z2529 113),(R Z5819 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,Z6460,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z6618,(R u1 Z92 1)⟩,⟨Z917,Z4732,Z7249,Z917⟩,⟨(R u38 Z1925 38),(R Z5257 u84 84),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2775,Z6014,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z315 15),Z3854,Z6747,(R u15 Z315 15)⟩,⟨Z1095,(R Z4886 u106 106),(R Z7466 u118 118),Z1095⟩,⟨Z2135,(R Z5372 u96 96),Z2135,Z2135⟩,⟨Z3018,(R Z6142 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z544 79),(R Z4164 u106 106),(R Z6915 u118 118),(R u79 Z544 79)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5010 u96 96),Z7675,(R (R u90 Z1335 90) u94 94)⟩,⟨Z2358,Z5638,Z2358,Z2358⟩,⟨(R Z3224 u118 118),Z6284,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z719,Z4452,(R Z7111 u104 104),Z719⟩,⟨Z1520,Z5135,Z7773,Z1520⟩,⟨(R u49 Z2546 49),(R Z5846 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R Z6494 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3696,(R (R Z6647 u104 104) u118 118),(R Z164 u36 36)⟩,⟨(R u24 Z975 24),Z4767,(R Z7288 u118 118),(R u24 Z975 24)⟩,⟨(R u38 Z1941 38),(R Z5298 u84 84),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2859,Z6036,Z2859,Z2859⟩⟩,⟨⟨Z390,Z3881,(R Z6807 u94 94),Z390⟩,⟨(R u24 Z1183 24),(R Z4910 u96 96),(R Z7590 u104 104),(R u24 Z1183 24)⟩,⟨(R Z2212 u44 44),Z5410,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3082,Z6174,Z3082,Z3082⟩⟩,⟨⟨Z593,(R Z4224 u84 84),Z6979,Z593⟩,⟨Z1375,Z5045,(R Z7697 u94 94),Z1375⟩,⟨(R (R Z2396 u102 102) u106 106),Z5704,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R Z6342 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4524 u96 96),Z7133,(R u79 Z744 79)⟩,⟨Z1659,Z5178,Z7814,Z1659⟩,⟨(R u49 Z2597 49),Z5865,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R Z6530 u94 94),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35370 ok35370)
