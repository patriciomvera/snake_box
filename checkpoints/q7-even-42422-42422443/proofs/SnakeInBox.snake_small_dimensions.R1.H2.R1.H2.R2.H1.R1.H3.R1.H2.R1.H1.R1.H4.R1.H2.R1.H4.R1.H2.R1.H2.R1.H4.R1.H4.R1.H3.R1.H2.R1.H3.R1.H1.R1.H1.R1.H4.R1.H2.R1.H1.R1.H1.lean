import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s27816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 57349) (lf 57349)) (node (lf 1826977) (lf 918833285130780712) (lf 1826977) (lf 1826977)) (node (lf 119310502125705) (lf 7248273468) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194667) (lf 891794095449096212) (lf 7584194667) (lf 7584194667))) (node (node (lf 22541666230281) (lf 734172510832263184) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 138550143057966) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 9002641686692668473352) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908754100) (lf 909817291930681380) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892706443) (lf 138553498820732) (lf 13892706443) (lf 13892706443)) (node (lf 64324987297813) (lf 13691191372) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 909801898767892488) (lf 123709622509769) (lf 123709622509769)) (node (lf 909407) (lf 990885383758381098) (lf 909407) (lf 909407))) (node (node (lf 48929945329673) (lf 13422362648) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 882782499154460684) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 972854491232043020) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 120952453726268) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3178845) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 981886979388424232) (lf 319523) (lf 319523)) (node (lf 129206509478091) (lf 108858027147334) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194343) (lf 747687703466000420) (lf 16175194343) (lf 16175194343))) (node (node (lf 109960827576452) (lf 810737553593761820) (lf 109960827576452) (lf 109960827576452)) (node (lf 11142328850567594852390) (lf 1008926175378751540) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 738665111048454152) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528305946681) (lf 801731997163995174) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 720655664502898824) (lf 8855256889685120040976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 981897976518230094) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 666609716033650700) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050849) (lf 882803390747803698) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698127515) (lf 123159664312344) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 909808494965243924) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 972854491232206860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 1098986069003206724) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 123159127375912) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 120952655151184) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 7969795170742057713700) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 123157383241780) (lf 13624369291) (lf 13624369291)) (node (lf 92484965266054652776169490) (lf 8855355991966666555450) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970752647314) (lf 7305676339897124077576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315707) (lf 882796793678037030) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 8043744265628499492880) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 1835128) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 6789149493632830849036) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326217) (lf 7453367412465659838520) (lf 3326217) (lf 3326217))) (node (node (lf 85837127537679366701088780) (lf 95667980976156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834058006599) (lf 990882084351082532) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 738671709997269012) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 990910671452045392) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 1135039055815114792) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 1099000919389798492) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315699) (lf 945846087204700196) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 1080976073842098252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864371) (lf 15034024008) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 909801896486076424) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 828755797172748330) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 810733704834072708) (lf 131948911853592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 801715506838388744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 7305712370893166362636) (lf 778327) (lf 778327)) (node (lf 3195157) (lf 990893080339775544) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489035404) (lf 15033663516) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 97862910869554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16108011748) (lf 7305739396888977145876) (lf 16108011748) (lf 16108011748)) (lf 3293509)))) (node (node (node (node (lf 90119) (lf 3293523) (lf 90119) (lf 90119)) (node (lf 1237135) (lf 123157382332456) (lf 1237135) (lf 1237135)) (node (lf 13490495625) (lf 134155384815676) (lf 13490495625) (lf 13490495625)) (node (lf 7584194637) (lf 990873288056635412) (lf 7584194637) (lf 7584194637))) (node (node (lf 79791760533807327459983364) (lf 837759150552727568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4093992973) (lf 109963242962996) (lf 4093992973) (lf 4093992973)) (node (lf 1071978770998050958) (lf 666607515668217864) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 90167201890340) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 85771570872336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99517816152213) (lf 1008926176989364300) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866687688) (lf 1098953083654373384) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105583) (lf 882803388063383602) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210772) (lf 123158993141784) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11658900734477227950108) (lf 76972189941772) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892581) (lf 882782498147827724) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 118754504278076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 927851479636181032) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 1004423676470984774) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 9002758795676143108132) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 13087506460) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 1008918478931460150) (lf 11745452175) (lf 11745452175)) (node (lf 12396716465226405969936) (lf 9002749773083725561864) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13872528070710259286072) (lf 7969822193439333613606) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3422724115) (lf 1008916277358034960) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1080977168320561230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 6125057699778824273932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105569) (lf 1098976173398556722) (lf 2105569) (lf 2105569))) (node (node (lf 14698111115) (lf 138553498501144) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512800755778) (lf 1004423673115541524) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693605) (lf 972854492574449676) (lf 7315693605) (lf 7315693605)) (node (lf 3440941) (lf 1098986069003436100) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 56627600613383) (lf 14362001448) (lf 56627600613383) (lf 56627600613383)) (node (lf 59928551710733) (lf 134148203995216) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255348851) (lf 7231952429390097743908) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946296333) (lf 13087752250) (lf 1946296333) (lf 1946296333)) (node (lf 102816619602099) (lf 131953878499386) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254343) (lf 9002776794681489833992) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298289549712696230074) (lf 945847186716491814) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139004497941) (lf 123154966970384) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136297) (lf 1008926177660452950) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 9002758782482003574796) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326221) (lf 882806689282687032) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736230924) (lf 100066027552796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821732469624815622) (lf 1098968476817285156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 747678907372978196) (lf 1958119) (lf 1958119)) (node (lf 3359035) (lf 1098999263142838352) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 1333096278779019272) (lf 100067235512366) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 990904631520952460) (lf 6051162634893771505672) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867123) (lf 1098968476816998436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 918820095354028164) (lf 1835171) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 29140480991253) (lf 8043744296414825070664) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 990866690986704904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754468946140) (lf 990885382684377130) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5838675991) (lf 123156979630104) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 891787499385962504) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 9002812825677532119052) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 972885277557686332) (lf 3375385) (lf 3375385))) (node (node (lf 778273) (lf 1008926173768138780) (lf 778273) (lf 778273)) (node (lf 40136939708425) (lf 97863783407666) (lf 40136939708425) (lf 40136939708425)) (node (lf 16107995336) (lf 828743702544842772) (lf 16107995336) (lf 16107995336)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 927841584031383592) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 945863680263340100) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211051) (lf 972858890620960788) (lf 7584211051) (lf 7584211051))) (node (node (lf 79791760605869320014209028) (lf 123156242235408) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315365925) (lf 113261777895476) (lf 7315365925) (lf 7315365925)) (node (lf 62127843434573) (lf 6125057697579801018376) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880279) (lf 972867686713983012) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389073414974177288) (lf 9664004112) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025317) (lf 117661569302606) (lf 134702591025317) (lf 134702591025317)) (node (lf 104575551798932480008470554) (lf 1098953083654602760) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056415) (lf 945853783786094642) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 123159127375896) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 122604942622732) (lf 1515681) (lf 1515681)) (node (lf 1876131) (lf 9002893890470824935436) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 891820483728162884) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (node (lf 3557105701) (lf 927853678659469352) (lf 3557105701) (lf 3557105701)) (node (lf 8634004080183119200394) (lf 122609103142986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7305676355290286866468) (lf 1974385) (lf 1974385))) (node (node (lf 80396297311661228071944203) (lf 918841538044854318) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403384971407) (lf 117659958689846) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 7231871349203642138632) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 91264834306086) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 113259361976336) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 7231862344203410636812) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 990889781804892210) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 819740897712603164) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 90166329311268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2007269) (lf 6125057704176870785044) (lf 2007269) (lf 2007269)) (node (lf 3408175) (lf 972886378411655238) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 983080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625501773) (lf 1098993765584724050) (lf 59929625501773) (lf 59929625501773)) (node (lf 7718199347) (lf 7969822192339821985828) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000833945388945089052676) (lf 13423370312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133603213615283) (lf 1135009369001230394) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 828737102253850632) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926889558125) (lf 8117540261217354580006) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182836931262867980292) (lf 10469212184) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279119897) (lf 1135030266030424154) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053652125) (lf 7231889365801174908940) (lf 139103053652125) (lf 139103053652125)) (node (lf 3457297) (lf 7969903268128231079992) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 1008916278163341340) (lf 88521223348365) (lf 88521223348365)) (node (lf 113812943986823) (lf 1098969576328912934) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 7969759133148945661972) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 1098997064119713880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 3154468875) (lf 113261375242286) (lf 3154468875) (lf 3154468875)) (node (lf 120960037978252) (lf 6789032397843495747592) (lf 120960037978252) (lf 120960037978252)) (node (lf 13724936103172250681396) (lf 8117450188125295378468) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301739535) (lf 16107724912) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 123158725066824) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 7453367386077380771848) (lf 1777753) (lf 1777753)) (node (lf 1056887) (lf 882798992701292586) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 123157382332440) (lf 12282159239) (lf 12282159239)) (node (lf 137451504287914) (lf 972852292678778888) (lf 137451504287914) (lf 137451504287914)) (node (lf 1153045214564942040) (lf 7453313345080875483148) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490073) (lf 108857020432444) (lf 3490073) (lf 3490073))) (node (node (lf 188431) (lf 1134992876326813724) (lf 188431) (lf 188431)) (node (lf 48933703852101) (lf 108858027065404) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742763) (lf 909808493555843092) (lf 7315742763) (lf 7315742763)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 1319057) (lf 1135007169977434152) (lf 1319057) (lf 1319057)) (node (lf 99740291179273090748661770) (lf 107759388057668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960527) (lf 6272640672762163413028) (lf 7449960527) (lf 7449960527))) (node (node (lf 900799099506311300) (lf 102265520603160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351139264657915916) (lf 131953475846196) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 62127843434513) (lf 738665109706276872) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577650871) (lf 765703200144965670) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 98965710602256) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 13825409102) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139091) (lf 6789068428839538032652) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 1098976173398392882) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 1835032) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 801722103908155412) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 909804095912099852) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 9002920942854914785348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513826) (lf 112158239719464) (lf 125356406513826) (lf 125356406513826)) (node (lf 44535388921925) (lf 1098989367538212938) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662171728) (lf 765702103854563364) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13624254603) (lf 918833290969448500) (lf 13624254603) (lf 13624254603)) (node (lf 1974447) (lf 12214796342) (lf 1974447) (lf 1974447)) (node (lf 133605092909203) (lf 747672312182259720) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599019) (lf 1098969576328626214) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 15033565200) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 131956025983066) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718491165) (lf 7969732107153134878732) (lf 68725718491165) (lf 68725718491165)) (node (lf 3350935) (lf 972878680487854136) (lf 3350935) (lf 3350935))) (node (node (lf 51129237020685) (lf 981870486713860124) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412634141899923931268) (lf 90166329475108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 738671706776043540) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 8117540281008563880010) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583015338118) (lf 131956428636200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 1098997064119607384) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 882795691481989156) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720901) (lf 13691805772) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 8043708267617806041160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 828737105475076104) (lf 135804250415303) (lf 135804250415303)) (node (lf 68726792364093) (lf 801734199408476202) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 810733704834072708) (lf 112155286634520) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 630578720997998600) (lf 1531963) (lf 1531963)) (node (lf 1135028616763637916) (lf 765688909715030028) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3424531) (lf 990893079265935416) (lf 3424531) (lf 3424531))) (node (node (lf 720662262378037388) (lf 113260167282716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118211393151111) (lf 93465736896554) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 801722104780570644) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 22541129293831) (lf 3441023) (lf 22541129293831) (lf 22541129293831)) (node (lf 837765199679471754) (lf 119858445107246) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028331806791) (lf 7453115184498247565320) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576181) (lf 891802893421166628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956871) (lf 981902379597906006) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 117661435084876) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426767385) (lf 9002893888271801679880) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007727) (lf 93465736773674) (lf 1007727) (lf 1007727))) (node (node (lf 13745439023113) (lf 100063611633688) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064504349) (lf 1098953083654496264) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564909216) (lf 828739304498331660) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440925) (lf 990902974870536252) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 11677319208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502125765) (lf 118753631862844) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 81371108704276) (lf 16846250187) (lf 16846250187)) (lf 3490127))))) (node (node (node (node (node (lf 90117) (lf 3195219) (lf 90117) (lf 90117)) (node (lf 1269911) (lf 927840484519739432) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 7248535612) (lf 13490512009) (lf 13490512009)) (node (lf 7315742797) (lf 891794097328144404) (lf 7315742797) (lf 7315742797))) (node (node (lf 40133852274697) (lf 89619861667856) (lf 40133852274697) (lf 40133852274697)) (node (lf 4093992997) (lf 123156980236334) (lf 4093992997) (lf 4093992997)) (node (lf 131405532717199) (lf 6051198663690790535176) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706416615604) (lf 945846087204864036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745222791) (lf 900799095143333904) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 138552156323916) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 945830694042075144) (lf 123159866687688) (lf 123159866687688)) (node (lf 115457138689183988937637950) (lf 1098971775352274986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846101) (lf 123158724673560) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 1004410478438940684) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 76973062193164) (lf 843811) (lf 843811)) (node (lf 3408159) (lf 7248412732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3244381) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 123157785034792) (lf 352291) (lf 352291)) (node (lf 113813212455051) (lf 945864779774967878) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194319) (lf 7969741127546529169444) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1080987067951743028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226540220488) (lf 7969732104954111623176) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13872528070710259515448) (lf 828753594928267302) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1204243) (lf 102264245534736) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1080987069696573518) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 7969660049559096819724) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 891810588123512882) (lf 2105597) (lf 2105597))) (node (node (lf 12550627475) (lf 123159932780568) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 81370236452884) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 990868890010124300) (lf 1876069) (lf 1876069)) (node (lf 3522857) (lf 8117540277710028996676) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 1080977167783411752) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 122610311200848) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105585) (lf 801730900873592868) (lf 2105585) (lf 2105585))) (node (node (lf 13624500363) (lf 837769597188259894) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319406406334308386) (lf 927843785873408058) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8929206034056095482002) (lf 765686708812726280) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250203) (lf 891803991053746214) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 1008923973939544080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 16913268860) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 747674507984289804) (lf 123709890977949) (lf 123709890977949)) (node (lf 3391755) (lf 882806687403638840) (lf 3391755) (lf 3391755))) (node (node (lf 85837127663781805736280084) (lf 1008901984511967260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 1004423674189283364) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798663) (lf 9002749779680795328532) (lf 7986798663) (lf 7986798663)) (node (lf 3473719) (lf 118754504278096) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 138546787581992) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793849485) (lf 134148204101727) (lf 121509793849485) (lf 121509793849485)) (node (lf 16309182643) (lf 972867685371576356) (lf 16309182643) (lf 16309182643))) (node (node (lf 7526974222789667537028) (lf 13826023502) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538661834789) (lf 131954818023496) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164759) (lf 74772159889416) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719069) (lf 882798990016872490) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 98966516703364) (lf 8053391384) (lf 98966516703364) (lf 98966516703364)) (node (lf 94905178124558541550600218) (lf 74771019038728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 801717704855011340) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 891820483057057852) (lf 3277077) (lf 3277077))) (node (node (lf 270363) (lf 131951865233436) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 972875382422962226) (lf 1646665) (lf 1646665)) (node (lf 131956832239816) (lf 7453313349478921994260) (lf 131956832239816) (lf 131956832239816)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3342675) (lf 155655) (lf 155655)) (node (lf 999887088542466190) (lf 1080962874132037672) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14564270217) (lf 891820484734795844) (lf 14564270217) (lf 14564270217)) (node (lf 8389501005) (lf 81371108868116) (lf 8389501005) (lf 8389501005))) (node (node (lf 79791760605864921497911300) (lf 9663963152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365931) (lf 1008916279773954100) (lf 7315365931) (lf 7315365931)) (node (lf 1071978770998018190) (lf 7305577260705321746440) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 1098968476817162276) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 1008892088101863440) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 1080987069562355788) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034163400) (lf 945830695786921992) (lf 15034163400) (lf 15034163400)) (node (lf 2105567) (lf 891810587452342322) (lf 2105567) (lf 2105567))) (node (node (lf 84628054252196339615170568) (lf 112158239719448) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516155) (lf 945832893937762316) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 7969876222341210996748) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 1098997064119550012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 13422362664) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 108858899685446) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 6789167521225479897124) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885804043) (lf 123156242333724) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 918834387595395126) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 6272640657369000624136) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125068344) (lf 828753598149492774) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5570207763) (lf 7600977371862391160848) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1135020364117508174) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 6272631652368769122316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 945853785531105330) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 138546787581976) (lf 14698373275) (lf 14698373275)) (node (lf 11953832472922519257092) (lf 81371108728852) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852564549) (lf 9002983962463372509196) (lf 7852564549) (lf 7852564549)) (node (lf 3506477) (lf 972886377069412422) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137479) (lf 14630469672) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132727140421) (lf 972892974609006674) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679251) (lf 7305739405685070168100) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 123157785894970) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617462112403) (lf 123157785542714) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003847) (lf 801715504489578504) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 972868784883367974) (lf 2072701) (lf 2072701))) (node (node (lf 83417800140907063963435012) (lf 1135030261064368144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 1080987070233444438) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218701) (lf 6567806579146423091212) (lf 139103322218701) (lf 139103322218701)) (node (lf 3375377) (lf 9002893914660080746552) (lf 3375377) (lf 3375377))) (node (node (lf 86322065875085) (lf 1008908581581832220) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 91265841102886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023655) (lf 747678909252026388) (lf 2023655) (lf 2023655)) (node (lf 3391803) (lf 134148204101712) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 1333096278779002888) (lf 109962840309806) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 112713499443340) (lf 6124949611188743929864) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528306159669) (lf 7453367401470543560740) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 918820095555379332) (lf 1835203) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987412517) (lf 1008923977697640520) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 74774038937608) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105000128732) (lf 93465736609834) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5838921751) (lf 819754091852234776) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 909801897895477256) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 828739301277106188) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 990899676335603772) (lf 3408153) (lf 3408153))) (node (node (lf 221207) (lf 1080987066341130268) (lf 221207) (lf 221207)) (node (lf 48933703852103) (lf 101161445752888) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 9002839851673342902292) (lf 1925227) (lf 1925227)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 963870381587218472) (lf 10805813393) (lf 10805813393)) (node (lf 50032947060747) (lf 972885278027612228) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211047) (lf 9002983966861419020308) (lf 7584211047) (lf 7584211047))) (node (node (lf 110510650499207) (lf 89620666875928) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315169293) (lf 1008919578308886580) (lf 7315169293) (lf 7315169293)) (node (lf 44535523155985) (lf 6272631650169745866760) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 9002983975657512042532) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728588) (lf 123154966315024) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 134702591025301) (lf 119860592590926) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357961242) (lf 6124985642184786214924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 972875381952970802) (lf 2023663) (lf 2023663))) (node (node (lf 1946378251) (lf 1135020364117164056) (lf 1946378251) (lf 1946378251)) (node (lf 2105529) (lf 1098955282677751820) (lf 2105529) (lf 2105529)) (node (lf 1925351) (lf 891789697402585100) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 7969885260326791331908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 2751766533) (lf 13690830888) (lf 2751766533) (lf 2751766533)) (node (lf 8634058123378647646346) (lf 1004423676739420234) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856946257) (lf 765702101975515172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 119858981978166) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512453668770955282) (lf 747672310303211528) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615675) (lf 972868784883204134) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 1008919575892967440) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 14362280022) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 7305649320498383061004) (lf 68725718605901) (lf 68725718605901)) (node (lf 3285391) (lf 1098976173398786098) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 918820090991149084) (lf 33537051025421) (lf 33537051025421)) (node (lf 112713432342661) (lf 882795693293994020) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876165) (lf 6272631656766815633428) (lf 1876165) (lf 1876165)) (node (lf 3440943) (lf 1098987168515063878) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 16912449576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140365) (lf 1099000918718709842) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577896691) (lf 8117396144929766834212) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 123158725419080) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816619585683) (lf 112163608428616) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 7231952413996934955016) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366109) (lf 972868786225610790) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931263069331460) (lf 123155771523096) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279021593) (lf 131956428701808) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520908) (lf 7305676342096147333132) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3490065) (lf 909828287046959160) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682645) (lf 112160655638556) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023060679) (lf 891806191083634730) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 765693307761541140) (lf 16040911015) (lf 16040911015)) (lf 3326269))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1008919577906233390) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 630578718649188360) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316468) (lf 882795694166409252) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154239499) (lf 1597560) (lf 3154239499) (lf 3154239499)) (node (lf 64325524332597) (lf 1135030264822464584) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882121) (lf 882780299124572168) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056879) (lf 9002893906963499352106) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 918834384642424856) (lf 14429642887) (lf 14429642887)) (node (lf 137451504287898) (lf 990866691188293640) (lf 137451504287898) (lf 137451504287898)) (node (lf 1013431976714764448) (lf 828739302619283468) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522841) (lf 108858899480636) (lf 3522841) (lf 3522841))) (node (node (lf 778263) (lf 810743593928343592) (lf 778263) (lf 778263)) (node (lf 44535120437257) (lf 122609103093820) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 81369229656084) (lf 7181262891) (lf 7181262891)) (lf 3195211)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 15100813457) (lf 918836583665713192) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233316286277107722) (lf 122608700719172) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927759) (lf 747687702123823140) (lf 7449927759) (lf 7449927759))) (node (node (lf 900799099506311300) (lf 1335320) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351139265865875468) (lf 12080578612) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 62127843418185) (lf 7231862342004387381256) (lf 62127843418185) (lf 62127843418185)) (node (lf 1112522164304265398) (lf 7969759143044550311974) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88520417976457) (lf 1008905282241593360) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002839869819446395028) (lf 138552290541646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138003542139083) (lf 666609714691473420) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 7305793456577180106802) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 16107044888) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 828743701672427540) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 909804097791148044) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 972885277557784644) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 1135019264605519912) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 1099000918181838922) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323242064) (lf 6789203550022498926628) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476787339) (lf 918841538447507508) (lf 11476787339) (lf 11476787339)) (node (lf 1974417) (lf 138550679928886) (lf 1974417) (lf 1974417)) (node (lf 1089990970954113218) (lf 9002758780282980319240) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599003) (lf 7453367402570055188518) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 131951059927056) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 14630715482) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1567320846287716428) (lf 738667311950757900) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3178761) (lf 990893079265771576) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569877) (lf 123155771621404) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026930679425286276) (lf 945846088077295652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 7231862348601457147924) (lf 15369543845) (lf 15369543845)) (node (lf 3309875) (lf 972888577434910794) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981061849222) (lf 15033368616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 120953527591004) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 891802890870947876) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787525) (lf 981896882039767116) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 1008919579651063880) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 9002839845076273135624) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419804) (lf 828755793951522858) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771907383428) (lf 113254932480024) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 666607518017028104) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232406172) (lf 9002776796880513089548) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3490067) (lf 101162318168120) (lf 3490067) (lf 3490067))) (node (node (lf 990879889489084564) (lf 1008919576698273820) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489772093634) (lf 1098971775352168490) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128777) (lf 9002812830075578630164) (lf 16175128777) (lf 16175128777)) (lf 3195205))) (node (node (node (lf 22541666164743) (lf 3473791) (lf 22541666164743) (lf 22541666164743)) (node (lf 1053944579064422562) (lf 15033810990) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523106831) (lf 630578719991365640) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664461493) (lf 909817290051633188) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745239183) (lf 123159664943190) (lf 11745239183) (lf 11745239183)) (node (lf 33538661720085) (lf 119860458373196) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549304248486510664) (lf 891787498379329544) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1007711) (lf 1098971775352045610) (lf 1007711) (lf 1007711))) (node (node (lf 48929945346069) (lf 1135007169977434136) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094124061) (lf 666609717040283660) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 882782497342455820) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 111057922768956) (lf 3473693) (lf 3473693))) (node (node (lf 1319067) (lf 123156979630120) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 122610042732604) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 1098959680723976212) (lf 16846250155) (lf 16846250155)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (node (lf 1269903) (lf 12080021544) (lf 1269903) (lf 1269903)) (node (lf 14564270277) (lf 14966161468) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930637) (lf 909808493958610964) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 40134926016521) (lf 810737552788455440) (lf 40134926016521) (lf 40134926016521)) (node (lf 2885984269) (lf 1135030263077634094) (lf 2885984269) (lf 2885984269)) (node (lf 1071978770998051014) (lf 6124985639985762959368) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908639412) (lf 972867685371740196) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892706439) (lf 9663873040) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740181) (lf 8043744298613848326220) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034163414) (lf 972852292208951304) (lf 15034163414) (lf 15034163414)) (node (lf 2105595) (lf 828760191998033970) (lf 2105595) (lf 2105595))) (node (node (lf 48932092846089) (lf 927853678659469336) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570810909) (lf 891789698409218060) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 1098955282677465100) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 134148203872316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3277149) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 1080966172666970152) (lf 417827) (lf 417827)) (node (lf 129207314784459) (lf 972886377539240006) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 8117315080136474017828) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 837759151358033948) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 1135030263480287284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396576851988690042896) (lf 8117306057544056471560) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 113643749955258445950812216) (lf 7231952430489609371686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1543675923) (lf 7527172381168909221904) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 123159127720014) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407790235) (lf 666609717912698892) (lf 138003407790235) (lf 138003407790235)) (node (lf 17248952545) (lf 891810590002561074) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 131956428636184) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 945837291984273428) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 76973062357004) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 972885278900027460) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 30239321546759) (lf 113257751363624) (lf 30239321546759) (lf 30239321546759)) (node (lf 42336231399437) (lf 7248535632) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 9002812838871671652388) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 119859250413626) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 7969759126551875895304) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 909818389563260966) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 1008926172962832400) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 16107110512) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766861) (lf 747674509326467084) (lf 139103053766861) (lf 139103053766861)) (node (lf 3440907) (lf 7969876246530466807864) (lf 3440907) (lf 3440907))) (node (node (lf 85837127663781805736280076) (lf 98966515908636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 90167201751076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 6789149498030877360148) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 1098997064119550032) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 98967723868206) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121509793800333) (lf 134155384815724) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 990882084149493796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918813498284261508) (lf 14362894422) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834773) (lf 13422755912) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 945830694041911304) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975708) (lf 93463857561642) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 138546786926616) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 74773166522376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843423) (lf 7748434228663000907788) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 909834881834975292) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 10469965852) (lf 270359) (lf 270359)) (node (lf 44535120453701) (lf 1004423675128807474) (lf 44535120453701) (lf 44535120453701)) (node (lf 15436906696) (lf 828743700665794580) (lf 15436906696) (lf 15436906696)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 1135006070465789992) (lf 2214830105) (lf 2214830105)) (node (lf 972888033719779464) (lf 909834883244310596) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824881924623630630988) (lf 1098959680724140052) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 79791760605869319544422404) (lf 10939924496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315218445) (lf 112162266251316) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 666607517010395144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 945846088949710884) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361882121) (lf 9297861653864642740240) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 123158993502284) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 972852293551194120) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 909824986230259762) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 13825064984) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 1004423672578670604) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 8117450174931155845132) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 120953527566396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 123158724673576) (lf 1466531) (lf 1466531)) (node (lf 8634058124478226456770) (lf 1098987168514957382) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 765702100633337892) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033287691) (lf 102265520603176) (lf 5033287691) (lf 5033287691)) (node (lf 11745419407) (lf 113261912113206) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668972421186) (lf 6567788562548890320904) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 9002839861568947552294) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 112159850332176) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 119861129461846) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 6789140486433576091660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 972875383295377458) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 783712100156768284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681079912863791333380) (lf 81371108990996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 990868891083964428) (lf 7852564517) (lf 7852564517)) (node (lf 3522861) (lf 108858899562566) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 1835048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 1004423677276291154) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 7453313358275015016484) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167521805) (lf 102265521111098) (lf 5167521805) (lf 5167521805)) (node (lf 133602945179827) (lf 1135030263882940474) (lf 133602945179827) (lf 133602945179827)) (node (lf 47834326425623) (lf 801715507710803976) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084845) (lf 91266713518118) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931263069331474) (lf 1080943083460100112) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 31339638497305) (lf 123159664590934) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890863261) (lf 6789167508031340363788) (lf 123709890863261) (lf 123709890863261)) (node (lf 3408145) (lf 7969885253729721565240) (lf 3408145) (lf 3408145))) (node (node (lf 121506572230805) (lf 837755300651417628) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 1004423674323501094) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892551) (lf 6789167512429386874900) (lf 1892551) (lf 1892551)) (node (lf 3440955) (lf 990910672525819992) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 112161863598126) (lf 1400875) (lf 1400875)) (node (lf 120960038027404) (lf 6272523563778688778248) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867109) (lf 882795692287361060) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1008926176720928840) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 1098953083654209544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754468896988) (lf 1098971775351881770) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12282159251) (lf 918833285130780696) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 74773166686216) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345474265) (lf 7231952416195958210572) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424537) (lf 107759387836476) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 123155772276764) (lf 221199) (lf 221199)) (node (lf 44535120453641) (lf 107756703440956) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 882786895388966932) (lf 7449976939) (lf 7449976939)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 1319069) (lf 123157516566568) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385855918146) (lf 990899676537126980) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211023) (lf 990873289130475540) (lf 7584211023) (lf 7584211023))) (node (node (lf 110510650499205) (lf 98966985670680) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315365901) (lf 117659824472116) (lf 7315365901) (lf 7315365901)) (node (lf 62127843434569) (lf 6567779555349635563528) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781975) (lf 990882085223497764) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512728584) (lf 95667175669776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134702322458773) (lf 15034073166) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608357357895706) (lf 6272559594774731063308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 990889780730888242) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 14362001432) (lf 3959660571) (lf 3959660571)) (node (lf 17181376672) (lf 738671709124853780) (lf 17181376672) (lf 17181376672)) (node (lf 1990887) (lf 891789699281633292) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 909834882237677636) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3506535) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 123158993141800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 111057922941002) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186193) (lf 7969759141945038684196) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10403029131) (lf 13087653934) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 15033876534) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438020456222074355730) (lf 7969741112153366380552) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 990883183661121574) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 117657408552976) (lf 12013707411) (lf 12013707411)) (node (lf 828762948696850582) (lf 138552827412566) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398229021) (lf 7453223273088327909388) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293443) (lf 882806686598266936) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 927827290380107804) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878649893058) (lf 891802892548751396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876133) (lf 6567779561946705330196) (lf 1876133) (lf 1876133)) (node (lf 3457327) (lf 990902974870585418) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 1080981565829988392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162573) (lf 118754504335448) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846332147) (lf 828752498637864996) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787531) (lf 927853686511222860) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 1008918480139419720) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415315) (lf 828737103596027912) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366077) (lf 1098969576329019430) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99516339626131) (lf 98959536488472) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 1135039062526099568) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197264028) (lf 765688907835981836) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3522833) (lf 945857082321141816) (lf 3522833) (lf 3522833))) (node (node (lf 121506840682637) (lf 1008918477186629660) (lf 121506840682637) (lf 121506840682637)) (node (lf 118210990497927) (lf 909820589593149482) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 801722101559345172) (lf 16577781959) (lf 16577781959)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 927837188803641390) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139655) (lf 7231754255613330292744) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101522781798452) (lf 9002893903664964468772) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 16912769148) (lf 5301985295) (lf 5301985295)) (node (lf 31339638464533) (lf 113263388508236) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 7969876220142187741192) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056863) (lf 891806191956049962) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 12214255640) (lf 14429905047) (lf 14429905047)) (node (lf 137451504222362) (lf 1004423672310235144) (lf 137451504222362) (lf 137451504222362)) (node (lf 9445746397716005191840) (lf 7969822179145682452492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375389) (lf 1098987168514752572) (lf 3375389) (lf 3375389))) (node (node (lf 516111) (lf 918829986595848232) (lf 516111) (lf 516111)) (node (lf 48933166948361) (lf 6375997500) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 945837291111677972) (lf 16040943819) (lf 16040943819)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 1843361) (lf 927843783054671912) (lf 1843361) (lf 1843361)) (node (lf 99740291233317385788735498) (lf 1098986069003329604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 7231871364596804927524) (lf 7449731119) (lf 7449731119))) (node (node (lf 109960357789828) (lf 1597464) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 7305649318299359805448) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528440393817) (lf 765703203366191142) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9731940489) (lf 100065222246416) (lf 9731940489) (lf 9731940489)) (node (lf 1098977826827436180) (lf 8043744299713359953998) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510733373595) (lf 7231790286609372577804) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 882803388868755506) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 983064) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 81370236289044) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 9002920912068589207564) (lf 1990851) (lf 1990851)) (node (lf 3375401) (lf 990899676335702084) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 13825065000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162635) (lf 115455096930384) (lf 59928820162635) (lf 59928820162635)) (node (lf 1657395039200723024) (lf 801730897652367396) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13624270987) (lf 963869287243235380) (lf 13624270987) (lf 13624270987)) (node (lf 16107552912) (lf 123157517107254) (lf 16107552912) (lf 16107552912)) (node (lf 981902380672499858) (lf 765686707470549000) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980598971) (lf 882796791798988838) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 9664659472) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 138553095848026) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839492372788972978204) (lf 9002749775282748817420) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3211529) (lf 101162318004280) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569869) (lf 1080949679992406044) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026932878448541828) (lf 972867685841567780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 738671708118220820) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 990902975944425546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 138553498501160) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625468941) (lf 122610311331932) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880243) (lf 909817289648865316) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479126669) (lf 123158993854540) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538930286643) (lf 117661166649416) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415255) (lf 882780298319200264) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658419772) (lf 7231952432688632627242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 98966516703378) (lf 327704) (lf 98966516703378) (lf 98966516703378)) (node (lf 32439015923739) (lf 738665112055087112) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 801717703512834060) (lf 1826911) (lf 1826911)) (node (lf 3522835) (lf 1098979471933440056) (lf 3522835) (lf 3522835))) (node (node (lf 990879889489084556) (lf 117658213859356) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486430125394151096454) (lf 97860763222066) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175112393) (lf 828743699323617300) (lf 16175112393) (lf 16175112393)) (lf 3227973))) (node (node (node (lf 40133852209159) (lf 3506559) (lf 40133852209159) (lf 40133852209159)) (node (lf 1053937981793255562) (lf 131953073193006) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929465358) (lf 7969624018563054534664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554908754148) (lf 7969903257133114802212) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892722831) (lf 123159665205334) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299813) (lf 15034056780) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549287205854838808) (lf 7969885227341442498568) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 974959) (lf 8117540263416377835562) (lf 974959) (lf 974959))) (node (node (lf 18143619751945) (lf 12482723864) (lf 18143619751945) (lf 18143619751945)) (node (lf 8389107771) (lf 738667311078342668) (lf 8389107771) (lf 8389107771)) (node (lf 942181) (lf 909804095509331980) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 1098989367538040892) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 1080959575597105192) (lf 1319063) (lf 1319063)) (node (lf 110514274869385) (lf 120952655151164) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 882786896194338836) (lf 15772246187) (lf 15772246187)) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3277139) (lf 286725) (lf 286725)) (node (lf 1826971) (lf 981883680853491752) (lf 1826971) (lf 1826971)) (node (lf 119310502109321) (lf 134148203995196) (lf 119310502109321) (lf 119310502109321)) (node (lf 8389533805) (lf 909808495837659156) (lf 8389533805) (lf 8389533805))) (node (node (lf 40134926082057) (lf 819744752043212816) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315218469) (lf 7600959377255090946100) (lf 7315218469) (lf 7315218469)) (node (lf 999912930287337614) (lf 6789068426640514777096) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147495) (lf 990882084149657636) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892968591) (lf 123154966183952) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025331) (lf 1008923977966075980) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564376776) (lf 74774039101448) (lf 14564376776) (lf 14564376776)) (node (lf 2105591) (lf 9002839868166017318962) (lf 2105591) (lf 2105591))) (node (node (lf 84628054144109948558278664) (lf 13690830872) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8389107741) (lf 909804096918732812) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 7453367388276404027404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 990910671452045372) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 918844280247222312) (lf 1351843) (lf 1351843)) (node (lf 120410282221707) (lf 990900776048754758) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943791) (lf 747687705345048612) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 918841536836894748) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 112162400469046) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 738665112927502344) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543863466033208) (lf 828753596270444582) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812111379) (lf 109960827043856) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1135030265225117774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 9002677717688710758412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 972875381953134642) (lf 2105585) (lf 2105585))) (node (node (lf 12550627467) (lf 15033368600) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 972858889748545556) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1098955282677628940) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 990899677409542212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 1135020364117164072) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625469003) (lf 14966161488) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986913395) (lf 828752495416639524) (lf 7986913395) (lf 7986913395))) (node (node (lf 1946263563) (lf 123157517459510) (lf 1946263563) (lf 1946263563)) (node (lf 92487031319405306755432466) (lf 15033909306) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 765686710691774472) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 909818391442309158) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496403) (lf 1080987065535823888) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772715033) (lf 138554572243056) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733389981) (lf 747674511205515276) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490059) (lf 8117450199120411656248) (lf 3490059) (lf 3490059))) (node (node (lf 85837127663780156267462668) (lf 1008905283046899740) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 90167202013220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012120989734) (lf 747678906030800916) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3522871) (lf 120953527566416) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 1333096278779019300) (lf 1008905284254859310) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 120960038027460) (lf 5460866824533992112136) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 90167201726500) (lf 2007157) (lf 2007157))) (node (node (lf 918820095555379338) (lf 14631329882) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325524299827) (lf 138551887888456) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061571270) (lf 972852292208787464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754468946164) (lf 972870983906459690) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3691192343) (lf 11677319192) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 882780300131205128) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 801717706734059532) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 107757508788284) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 138548935098396) (lf 270351) (lf 270351)) (node (lf 48933166964805) (lf 97863783145522) (lf 48933166964805) (lf 48933166964805)) (node (lf 16108011720) (lf 8117396136133673811988) (lf 16108011720) (lf 16108011720)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 918834384642424872) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 107758515519556) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 945837292856688660) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869320014209030) (lf 13087408144) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4093943821) (lf 1008918478797242420) (lf 4093943821) (lf 4093943821)) (node (lf 44535523156041) (lf 666607518889443336) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986667575) (lf 8117540260117842952228) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 918813493921382416) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973625493) (lf 1135030265090900044) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398278219) (lf 990866692060708872) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 97861904072754) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107194376) (lf 981897974504865816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516143) (lf 76973062479884) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 882782500026875916) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 134148204101692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1080973869248479272) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 111057050402890) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 7231889378995314442276) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 15033720872) (lf 5033517067) (lf 5033517067)) (node (lf 16040452263) (lf 1008919578443104310) (lf 16040452263) (lf 16040452263)) (node (lf 12470404365078690807826) (lf 747672308961034248) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615723) (lf 882796790993616934) (lf 8389615723) (lf 8389615723))) (node (node (lf 82814444134824463330082835) (lf 1008918476381323280) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 15034138710) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 738667308729532428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 9002983983354093436978) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 810733698323644444) (lf 1286173) (lf 1286173)) (node (lf 11953940559313576148996) (lf 1098959680724262932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778560549) (lf 1098955282677858316) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 8117540278809540624454) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3342709) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 16107044904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 115455969452114) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255332435) (lf 828752496758816804) (lf 8255332435) (lf 8255332435))) (node (node (lf 5167620109) (lf 13423108168) (lf 5167620109) (lf 5167620109)) (node (lf 102816485367955) (lf 9298239979323086733370) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 9002812823478508863496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084797) (lf 1098969576328790054) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182836929063844724740) (lf 9298239956233342550032) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119913) (lf 123159933026394) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 765688906493804556) (lf 139103322218653) (lf 139103322218653)) (node (lf 3440913) (lf 909828285167910968) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230797) (lf 109961632350236) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 91266713640998) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892519) (lf 765693304540315668) (lf 1892519) (lf 1892519)) (node (lf 3473723) (lf 9003002018643323879512) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 3959808043) (lf 1008918478394589230) (lf 3959808043) (lf 3959808043)) (node (lf 990904631520952460) (lf 6567671468958578475016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867061) (lf 7969876235535350530084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 16107044931) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 1080987069293920328) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 7305793433487435923464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 882798990822244394) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 12080021528) (lf 14429642899) (lf 14429642899)) (node (lf 102816283967642) (lf 945830694914506760) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890961569) (lf 7305739392490930634764) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473689) (lf 1098986069003108412) (lf 3473689) (lf 3473689))) (node (node (lf 778267) (lf 1135030261869674524) (lf 778267) (lf 778267)) (node (lf 48933166964745) (lf 107758515421244) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 891794094777925652) (lf 7315742795) (lf 7315742795)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 100063611633704) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 1004423676336767044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 1098959680724369428) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174032212100) (lf 100066497314840) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351139265865924644) (lf 15033860148) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 44535523123217) (lf 6789140484234552836104) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577781943) (lf 1098968476817391652) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512712200) (lf 1008901983706660880) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1098979476296319140) (lf 131955220676686) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510733439179) (lf 6567707499954620760076) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058960071049438) (lf 97863783120946) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 6107144219) (lf 14630469656) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 747678908379611156) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 9002902897670079692812) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 909834884116725828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3539303) (lf 4630618117) (lf 4630618117)) (node (lf 98967120789636) (lf 1080976068271767592) (lf 98967120789636) (lf 98967120789636)) (node (lf 1679437) (lf 122609103372362) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723052) (lf 8117333094534983532580) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476770955) (lf 837768497676632116) (lf 11476770955) (lf 11476770955)) (node (lf 1433745) (lf 131953610063926) (lf 1433745) (lf 1433745)) (node (lf 133605361377491) (lf 8117315064743311228936) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 91266713354278) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 119856431841296) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 15034171482) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605853) (lf 738667310071709708) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 101160438956088) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 10469310492) (lf 33537050976269) (lf 33537050976269)) (node (lf 918844288368394372) (lf 909817291058266148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443547845) (lf 6789140490831622602772) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 111057922818122) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652258) (lf 119854821228584) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468997) (lf 122610042896472) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662547) (lf 9002839860469435924516) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093899) (lf 13691543628) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061900174174208146) (lf 113263120072776) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748119) (lf 7969822176946659196936) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329235005) (lf 801734196187250730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516339626117) (lf 100059182333976) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416630964) (lf 138553498501240) (lf 12416630964) (lf 12416630964)) (node (lf 1135030266232520860) (lf 7969759128750899150860) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3358995) (lf 972878680488017976) (lf 3358995) (lf 3358995))) (node (node (lf 121506572181645) (lf 9298077833243826683932) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 93464864358442) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 801722102901522452) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167022219) (lf 117659421818926) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523139599) (lf 7305541231908302716936) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724936103172250566708) (lf 7969885242734605287460) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956875) (lf 16913031292) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 1008919579919499340) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426882073) (lf 882780301003620360) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007735) (lf 972870983906623530) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 123157516566552) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124085) (lf 74774039224328) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564941984) (lf 8117396131735627300876) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 111056043720764) (lf 3391773) (lf 3391773))) (node (node (lf 778255) (lf 927837185984806952) (lf 778255) (lf 778255)) (node (lf 48933703852041) (lf 122609640030268) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943787) (lf 972858889278554132) (lf 16040943787) (lf 16040943787)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 12482723880) (lf 303139) (lf 303139)) (node (lf 120410416455883) (lf 909835982755938374) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 7305658340891777351716) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960827576454) (lf 89620666974236) (lf 109960827576454) (lf 109960827576454)) (node (lf 11142112669538808283150) (lf 1008923976355463220) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843418129) (lf 7453223270889304653832) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926621122649) (lf 9002776811174164250662) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10805715085) (lf 1008906381753237520) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296204436) (lf 1008923978100293710) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138003542139035) (lf 7305577262904345001996) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050865) (lf 7969876243231931924530) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 16912449560) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 891794096455729172) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 945832893065330700) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 107759387934788) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682161262724) (lf 981897974504865832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 118753631862864) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657395039200706640) (lf 801730898994544676) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 11476885643) (lf 981883685752750132) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1135007169977974838) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 7231889363602151653384) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315739) (lf 7969876236634862157862) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 138548129792016) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 16107962480) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 6272640659568023879692) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293449) (lf 1098979471933276216) (lf 3293449) (lf 3293449))) (node (node (lf 85835946946058649289785356) (lf 85769960357916) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 1004421475165995044) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 7969732111551181389844) (lf 7449927751) (lf 7449927751)) (node (lf 3408183) (lf 1098989367538319434) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 131949449314344) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 1098999263142862940) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315731) (lf 90165322678308) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479093893) (lf 123158994116684) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579237) (lf 119860189937736) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 891787497708158984) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 8117396148228301717546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 98966046916740) (lf 15032713240) (lf 98966046916740) (lf 98966046916740)) (node (lf 67623924949035) (lf 747672311309844488) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 7231925394598193938444) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 972878681830260792) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 119857237147676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466154191170060422) (lf 97862910705714) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131956832239816) (lf 7231952420594004721684) (lf 131956832239816) (lf 131956832239816)) (lf 3260741))) (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (node (lf 1053944578863022218) (lf 11677925422) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 630578721870413832) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513980596) (lf 8117477209723059650596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222795) (lf 131956429054064) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 131955086458956) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691900403601495359512) (lf 909801896888844296) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 974943) (lf 972870985248866346) (lf 974943) (lf 974943))) (node (node (lf 31337759285257) (lf 123157785034776) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 801717703714160652) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 76971183144972) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 118753162035260) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 819754091852234792) (lf 1319055) (lf 1319055)) (node (lf 14564270279) (lf 122610311200828) (lf 14564270279) (lf 14564270279)) (node (lf 1126030764498567338) (lf 882786898073387028) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p27816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9426144bd874a12f212ac22904a90f7e1d083de89df15a427744ed8ad213b2275c56909d50b6611682d885af08b416b428184560a021f0c3a107c10f761d083dc87b70e841ed4431874610c2219c3a3086513061d284c089cf15a427344e98ad213a22bac5650ae914be2b3852e8a57159c29545298ace14a2296c5670a5938ee1d18e3a8ae715942b945718aca15c22bbc5650aed040e1d081028c5708ac31543158b720c5211ec2270479407e2b4901e83c308b40f0500b8452402a0acc041218e0562880c129058a42340a8476d90b21db20dfc20f01921a140f681bea1ff173c12d47838f0607e287ec03b075d43ee0a890f9a13e0eba87bc5b10bc2165433f479f90b21e7a3e0c8590f8143d60cf81d8a1e719cc878c3af21df1f8442650ed82524352875c2a9017609f2874c7770f39439e3b2884c85671c5c159820a820701c42ec83e081ff040c07f8028875f0e5c1d744bf874a12fa872c2270b9e3fac008825a8eff1f5c3bf50e38d7a0dc2870c27506e10eee02283baa1bf173c2f2461f8c42187c2d0485790b2215a86ec5cf0bc1436e03290d98082025a86bc44308b6367284ec5bb213943561cb803b029e427c1d744bf8cc6050425f50d394a22674040893ca1a30e8c2fe85a0a19f011c05050238096408a866c04300ca025a1dec0510779432e09b84c0a19301040ad90c7803a025a862c5690aca14120d3c2d9005209cc0d38374a1871c2437450c180ca096a85fc5d70ba61c5a162c225058942f61d28137097d42ee35e8372a09f1c7c82750b98e460e5285bc3a5097d1cfe413873ea16b010404e4ff78452173c12b47af9fee1eba859c0ef054942c635e8374a15f067c0ee462b8bfa030c13f46278c56189c2d045798e4a15e2856c4f915d542ae27b84f515e142a6854818503023462854cd7502fe348a853c037214b169c1d847e1904e1f8211ec5bb00a208f23b2c8270ec9428e32186410e2d08de0248236a1430e5c22c81b9204a412c84fc7e30ecf1f543b3509d80a208ea84dc5930b2a1b2284cc58b0b1a1b227f0c5d91fc1425e10482b48913159407e8488a12b1ca410e8394a1271ca42bb50878e461ba218ac227062a421a848c397089a169c1d6508f8c9a04a40a782c5211b1ee43af50858e524212845c181029d1ee643087b8a113181c3048b0ea10f013411e50858aca08742bc508381fa0482752cea504c6098470e4ea59d4a097c7245081a10216b42d48fa8a10339cc2d28e74a0ff41fc7cf85ab1f9541fe2d285a71f4141f60a084c2864f0e34193507b8e7a1f6a83cc033075941de1958fe0a0eb3e6c22b8fc0a0e73e6c22d8da0a0e302e4217506f83420674217506d8ad23f9c014819b04151dde43a87ae8d6f21a43bb40eb8d721adc2d040e781ce004c075425984520962835c0b908613f861148fe09b3336647cf90611f2936666cc8445088636926cccfb708b63662834c25f1d1133fe6798d07088633fa833c5b10bc141960f68112a0c71aec2a486e8a0c311242218d889c6f15ac0838e36a0bf02e4219505d99e6341c22d8c7aa0b7416c7cf84591b49416e22b845d1b1141666d18fc708b63e7282bc5b520ab012411d5053808e3ffc01450518d8a413e30f8716a09b159c363871683c3198c0a082d483bf077c0fd81e0a0970bb40948150a093171402f83c8a08f022c3c7c78f0e7b218c39e50459ca23d7c1488f38a087047404b50419e7216d472882911ebd40fe10d8729201940f635e8716a077203443a8768a0731cb43ec50378da619d281ac03f023a0392819c0e10396074410550318fba20e64288838a05f18c415e502d8b22162c13e502b8daa19d2399c733109619d2814c69902ea0ce23f8c7f110c21f62813c01b0026026a812c5ab00760ec2811c465077940860958150a03f1a640ba84ea8f231e443b1c83b0ec5407602583b8a03705a43449019831a1aa480bc7711052217280ac40b013d404e1c681670d160ca4808c6a9201f1ef443a885282c716d411c415d82c600540ae40a1816e038204fc0a10022027a806c5650af1401e1d19006a017173c198806d04b540267ff8158a00f17f40618430a00b0e7c20283ba9ff71b141b84007800e00147fd5003816e0a9c13e500182b200847ff811f01c13ffe099813104153ff6272869a9c6f18b424446ed851638da1dbc39f076d1bae37587050dd93fee32682c48f3715ac24447398e721e6a3f6c8270fd93fe615382bc9fef21d441e4ff590c21fc23f2c39f07791cb639687e49fe70e7c2dd83bc9fdb0e7c7f648078e5e1fca3f3c733100d1cbe39787e69fe3089c18782369fdf0e7c1dd4fed8b6e0ef211dc22704751e5e43087969fd7089c2da823a847f089c11f4fe9844e16d411f475190861d427f3c16f02e600a27f2c17102da00a27f1c6bb034214aa7f0c07104b507d60fa81ed0d660d8c36f8fdf8f9221d44324fdd860a04d416a46858192043a340c6850b1a1a02782c1fd0406077271dc19d034210ca170c45b1ec90b7e0ff820503b90b7616e8f0505c239a416f8f1885bb38ec17982dd05de3912783c705033e0dca170c2e105ee38f2782cf051c773c1c17382fd1c753c1e72b82e31e0d3c167238f0505d63cfa7edc49515ed3f6624e848f12653f5e24d849115b53f4e0258fd29fab011c0b043ab872e0eaa7e9c4610779) (ReplayFast.packedGroup 6 0x46a6041818c83d707ac1b151a78d621b7a8d2c0410131468e0b68334a34305d4276519f864e1f1c41a41f584de07d28cec3a5074614a2213c427035214b28cdc41f232d46468c8818ca333069410551978e0a1c248cac52d232708143cd487190e2071289bc1950d6644dc0e251918eda1d6a8c7c04701c14636102852ca317077c16f81dd231604828a4c2172291462e020809322c146267ff815ea30f01048308028a30b01048c1d061012d3ad66748eb504be39928c0c5fd0f3545fe6758eb704be399a859c197216545f635b81c4a2f701040af517983560dca8bbc58b0b361a0a8bac5b9047144ee13e82790bfa44ea816cfe90472004c816517387a2122a8b8c2871dc945be35c827e9d0f0a44743516d8a0212ea8b5c5b10d0545a62a58576a2cf085c2a69148822b08440408114a2cb45041d7454f8e42153a8b1c0d920d9452e0ca914aa2c3066c0ce8028a2970dfc8a5515f82ce06323c0c7510f01457641e863aa2b71c1c38686e8a2b31a4438b51578d820dcc32ec65d0e2d455630e82a2a2a7085485751518d8a0dd28a7c0ef022545360ca914b8d660d8a8a4c7250aed451e2db8feea28b020c08a43b780960eda8a1c7210a9644328a0c7950fc5145635a84110a2944fe7f2833aa09f413c089513d8d8e14ba89dc1ab0a5944e635b8782a26f1b7c438c77f10e144d61498d54a267066435a8362a263355c1498efea25f066428a512d80ca0962832d065038944ae2e78258a25305a40c65127834214b2892c5d907bd448e1028120a243065c29b911f8d62145288ec6f90c6d446e20f8e36a20f20f43bb87c9220e0a8a0fac6b30dbe07d443287770545446610b854d0aed18fe1e684868c7318fc3798638a22f150c2bb510b8dbe1be431d454f8a9e442a88ac043047d444e2d885e4a22306540e2510f817203a2886c21b0aed442e10b8576a213418404e510783da0d8a882c6150c7943062e790c0a1ff17342f250b3a1660712879c115209e18f2859c7510ef5429e3f387dea14b20ec41950a1842e4032849c7e10f09423e0268fe8a11711c4235841f0aad41e604080c9022d4186030806304151cd639a8784a0b707e44185059822618ec827c755108d412e311848aa06f00fc07090338036025a80dc5ab21e5404e1e684eca007010c7f450018282198c16b41a7845a069a43fc047200121f6023903290f708a487f4879844a423a43bc4f7203521d6017908a90e70d2c80948698b4a40da433d05b20b11a16107868490c7116c85348618d72413a42cc38f216521462b2909290970e5c8524843872e41e2414c03b2141209e21e9060903f00ec82547d78456400a160c22505810a8e1c782a2883b0e6c20e43c387320f0a1e4c39907910ca61c6832884a30884128424f8442093a126c2210499094e1108252854b0e3c152429f871e0a7a20cc39b08310c961c6832485430e3c1504235843e08d2163c225058d0b0e11282c2875b0e5c1d644b180760eaa1d4c39707510ec61cb83b0873b0e7425843c587320f121e3c399078d0f2e1cc83ca895b0e7425644b5873a12d2257c39d095d14462af85108a2b157c28a447d8ac611f23aec7d70eb91d1e3eb87468f8f1f5c3e347b78fae1eda3d6c7d70f591e8e3eb87a28ee71f5c3b947558fae1d520fcc82903f104be414812e816320a4058477d90521df23fcc8290ff11f56414881e8ea720a43a9477190521dc2007c7d5001d1f4e3ea87d28f2b1f543ca47498faa1d223a0c7d50e811cd641387349013209c404478990861e22420c84310811ed642187b48f43210c3d0482b90b220aa3abc8590ead204642c88108e6f21a439b483b90d2219a40dc86910351f2e43487ca8f4f21a43d3482d90ea20b23acc8750eb11d1643a8744903321d440c480d90ea20323e4c8750f911ef643a87bc906f20ec42548259076209240bc83b102d208e42888228fff21443ff47f590a21fd240ac86310291ff643187fc8b0f21842c3472b90c21caa400c86110011c0e43d8702906b21fc381483390ee1c0a418c87d0e0520be43c8702905b21cc38145c7906e171a415c8310b8d1e2e41a85c68f1320cc2e345879056161a3c3c82f0b0d1e16416858683f31e240fc47818f0e07e23aec78b03f11d6e3c281f88eb31e040fc412f8eb604ba3abc759025d1d1e3ae812e8e8b1d5c09740b18e8e02c23a1c74501611cde3a180b0801f1cdc00747358e6a003a398c731001d1cae395800ea207013c3f2436587160d921b0c38b06c10d8e1c583628a27157c28944cf8ac2133a268c56109a13f6e24d8fda882f0e6c20b441b8736106a20ac39b082912ce1ce84b2a1d708ac87543bb873e0eea2bcc5650af1430e38790c2a18308a48605023873e408a1dec39f0779434611590d0a1970e9486550778bb241da11bc227046d41be1d1906ea0e30e8c838507d8cc641f282fc3a320bd40961cb902482c7089c0b1506b874641aa824c399209140761cf901ca00b16cc8024fe38a923f8a7f8c04d1fe108e61138238891b15ac2464279845609e213ec22b04f909ee115827a9fa70e8c7e943b9873e0ee2293c5670a4d0ed61cf83b4886b0e8c21a442f874610ba216c3a308593f761168fdc890f15ac24344858ad61212245c56b091512ee1d284ba84b708a412d42578452095a13fc22b04fd0b5611682d48987)) (q (ReplayFast.packedGroup 6 0x474e34891d2a22f085c88b51b58a8e46d2870c6c521c1218e1cb886290a30864428530580863faa981c0fd20953f8e2b38fe2a60300f41d6510f8096118488752ff8b564bf61fa83aea5f7145c21952f98b3e16747f3802907aa13b28c5c213231542d603384012169468634c91a0a5ef16c420590dea5eb17242e58716a5e719641838682a4c7173c93140458b660112978c68b064d45262a19148a5df085c2b952ed85ea0be46544f938d7e4bb267eccfd07e60fb47c94cfd99fa0f9467a52ed834212dc2a3852aa5d717d421a52e980d6082a7eccfd9125e125c57b52e7a5ce251c24d892ea5cf128424e8b0aa5cb084c07c820aa5c70c140ed52e18cba0b5a96fc56b01fa082a96ed2dd08ae110c7bc52dd9ed6111c7b252db8bfa030c2a8854908654b6631285a0a33714fc20f919b25af15dc0fd81ff0a5a1c3c3cd52d5843a15ca969c0c10a3a10ca968c0b704fd4b3e384870f0dc946662b39198a59b084c06e9082a59708541ca43bd8b760ef2964c64d058919fe32c867e901b203442952c780020eba94ec491148116e62dc929ca42f00bc90b52c58dce155a94cc2ff25314b0e1f18feea583010c11d52778f7208942c382c70bd649da95fc03f023a026a94cc1bb0dae4a6295ec31104794aee01c814ea5731f7441c860ca56f0c1494352b58f2e1cea959c305026a4ac6023815ea2cb00f48b252af816e09f23c7c0590f1d49fe93f8970a55b0194821c03f208531960258fee9813319463086d9181147b602491eca557013411d52a98042004c0ad48358a6e2cda3bfc77f10694a9e23a929aa54b0104863815ea5471da40c64bcd979a040c61452a18cb204d418682d6a53f215c417529d862208e294dc05f0b8a0f1a94cc64b21ce408294bc7f524ad21de1a98876a52b110c2f788050fce1fd43ef841b0006212a949c5ef088e143c20a47338e661f7a92ad2550fc54a462b28b42a51f030c2fe8434a51b006c070528b8ace15ac217842d0026162c3f252898ad2159c83e5287826a057a942c14f21cf439c33a49a392a6268c29b89a8a2ab03d48aa52838ad22652940c4fd102b20543ed47358256192c39a527f89ee2a7a93ec5690ace49ee09b84bca49f193409483af0fb21f8c3ef87b90ece493a83ec3a520f949e61808234a41f1b1c0d58374800f16ac424884d0f721f8400383aea24b01c4892503d8e3e40f2891c1fb224525269078948a4ef0d6413f527580be093a8cfc68b233d193e1428cc686c3193c328836087bb17341ee52738b3609fa938c8010ebd49be1478cea901320243dd526d85fe06dc810526b8d76149a934c6950b41499e2c98258a4cb17f42195263854e0962930c01304f9497e2a981a10ab549762a9855b034214ba92bc0a90bde495a92dc2ff205606dc42687652041496635e86e6a4af112420c52558ece053a929c67b0dcd46f634c91bc82c3011c0b0802101d1494628b90caa49f20dc926c2c7103e0dfc33a524b838a1aa442b8778a4934834418520788c6481a923c047248b04dc0ad52438b16166c33e52418b6219f2846c1290076053c84682c48e731ce43f1523f886e03a291ec72b0ebd48ee3cb824ea473102c2835237802a0084072523580360392815c64b205548ce2c685950bc948c62dd9054900f201c20c522f80223fba916c23522820eb2915d07b075d48a601983af20f6022a913c4c5216d1fb63f68784a44b004411d52238f821d6a8ddc1692376488680b8188a43f145c25d521d80b6023290dc03902fe098c3c752198b3619fa8b2d1650469485e02d817f011926264c48b06a42b17cc20c4989961a13dc4c45213a1ce21d2908c39d0fd71f9c3f5520f89ee250a906c56301ea07e256dcfd915b6124c494520b80ce0272904c1850119440e2d99102a40f145c82f520580ce0f7a901c4050bcd480628b8552a3ff16dc81151fd880a0ed28fdc6570cf947e620291f78b660ed28fac1410cc60b62022c409008a0ee280ec5b3080a40728f9c5b323e3012c3f25005809e40128f7c61705421ede3db8834a3db16e411d51eb84f609e48f4c58b002608ea8f3c04d1fd547960a790e70ce5478e05b8278a3c3016c1e447918072053c3c88234a3bf134c1ff85cd07bd4776328812d0739476e09b815ea3af10248eb51d98c9a19ca8ebc5b30775475632b90ca8c77185c31d44cf89ee133a8e9c4b909dd1976330865ca3a31acc36f51cf9bca3d741808e4ea39b080c29751cb81ba084c0ee51c98062098c2d682f70f1f02343c78234a38f06ac363852aa38b03dc07c8028a2d31c848b451c3843a21422bac2170ae9470610d900c8d1f1a3c0b58328a29b0e1c137914c899f05a434484cea37f1f043e651ad8b5e0eba89bc37f226d414e05b822b20a542b629b8b42a11342245aa860b161542ae27b8b2e969b214c0ca837f0d6646b24d0cb4d134e260c27989a0969b42ac8568b4ca37b05d427751bb8d121a9209fc19b03b104ee09f813b04152c964a48493164946e60cf820aa2e704143119172a36f067c1ba51b583421094296515f8106457a8c0c27d0c4a46028d9cb531292126459251b18c5a041c24551af809e057a8d6c7c906c52bc64a48b25092e2bc2213c427035644ec1ba515d840a43ac1ba45e9905a45722f3c5e70b1217a2832c20f0ea61df483247818f02044a8d5c03f01c1) (ReplayFast.packedGroup 6 0xf46de50f18b5600ec8788676a53b296494e8a34a7db4fb45165131a262500aa09d1351df1504610d90829443065c0ca8a208ba7174c12b4eb39d66339c12f8e62a81f3a8c668825f1c8d503619d82d8a26b50341439134a81b34dc1468e32a8170a3c6ac54098b6a4e3a755ceab1caa50246534eab9d56502412e8cb89d57336412f8eaaa813098c1308e26a80f39546bc82851dc1501614682951c5931b6a028c6ca26344c471a828d1a7141a676690691a0d501614682931925361e4138455089a361aa01ceff1b520a14748540181f6048290ac0af242934fe14782831a7d4ffe10c90b89d5b098c12f8eac9c530984714418f831e1c3c38a87132145387e02c805b1c3d4ff609590d4a7b30c7c9ec8316831f063c9c753fb99fe10e42268d009d8f10e476353f98ba6096273dce89088639ea9fbc5d3055e09629fac72d254d08d612f8234a7e7193433a53eb889a4ec27ebc00b21a928be32586749453097c9f54a27944e28bc2488a289d4f335c728825f1d5138867eb8ad499ab3414742825f1d9532ce66a8e2119663282710c26104c6388266acea71c9e097c66a53f18c4a417c7d54cb384ba32ca9f7c49514614fb64af84f914b531b6636828718d1193e63f864f194d08d602c8234a2630a1c89853eb80b216a411a50479b7e05fc72842358062411c11a53e99ce63bc41418f6ca7cf0a0c7c4534d845a4d329e0c03b2035198e33193c0a7cb16a411a53e38b4e420276ec05927613b0e76e82871c9113d602d80591d8513ce27984f4a7c335e421f8f528f9f1f3c3da9154a7bf360c77582851ccd4f766d28f8305123be2572c017004603a227ac98109ea2b927ebcfd715dd4eee9dd8998a7b713b44d053d9826a056a9e3c329278e0a8298ed31d0c6d4f5e4208636a7ab06046ee53d3883e121a855d0ab13314f4606a80db1fc94f3e0fe820902413de67bc844b08763d927bccf7908723daa9e6c54b08e1457e27c915e84a3017c12853cb8d12416a7efcfdf22954f26099815a94e703c40778a72a78f1ed43e153c589262c8a9e1c2fb1c194d369a68028a783050426053a385924e8c1b941e583ca40329a4c05f26914efe01f8098a77b19bc49f53bb968213e457053778e1e1c4c9bb534d8e2a04e49a653b99e520b8c74553b79cbe3c3c1758f8496a72d4c4d284f716953eae07e848681f303e403944f589ee2b72279c4f309ea13e459944f389e6267267eccfd1a0a3e6c1f48faaa76b16c49c65383a6ea267a702ce051c16110c6fe46aba7061aaa9d9c5390a6e2c229d8c5a726414ebe05a80b304154eb602580e0a75700440098108a75317dc13e53a7817e082a9d2c1cb01d14e8e1018338a743004400d80e89fbf3f7c8e8539f8c1606bc06780e71b494e7602480a0a7371c3c38486e6a733090c3475397a01e39fa9c8c4b70cc948862ca859b0c5d14562b185150d6a4e428bcc1670d16488219bc2d122f105c619c833702e20962984c37126120dca9cac229045a0cda9c9c5f7255d4e4640d8832a71f17242f0538d8b92177a96cc62925b14e2e1688372a6373dec98d8f6ca713006401280e8a70f15348865385808e056a9c1c3a50742139a9c0c22d074a198c2d046f185fe3a4a355cfe709d91a9e35586f10d4d4dfe084820aa6fb19bc529535789da4d5c273537b817609f29bcd0b70a5d4dde297820309dd4dd6337896ea6e719bc50250a5a14a469a0e3c0cf038d4dc641d91a6a24f15248935221a4421a92537ca6f092629ca9b7c021003a04228cfc167233d4db610e936b8a0215e29b4c2c920514d9e0ba833ca6cb08748b4536393c6052454c4a1382ce05a450953618422244a9afc14903114d760fd852aa6b72d1427c8ae2a6b3084c96f503ba076063280bc1670696405c73f535782de13021e0c4f902d20f02978c16725e144461bd911087830f04268c68909a14d562a0852c838f05240e35353807a0ec29a8cfff02ed4d3e345834b0d514d3609e820aa6971a2c0b39018a02f405c0c653498b8a0f2a9a3c175067549d601e8234a4a7007404c50118b8a49d2438d0110d1d07960fe84ec83c707f480641c9832e21c48d341c7838e078c0e4418f8e1e1c24929418b831e07940c5534580020eb2846c3230c9a4232279c4f313294d0e800833ca68339cc69d84451d014cfe57f860716054cf62a286e48f5b1eb44234e719ce23a0473984411d294cee0388258a673181c3048a3aa66f0164990533580de136c1ef53338e3219bc35253318026006c04e532f8d16059c82d532d80ca018c19e528d80224a32911c68f02d6488a995c44310854ca627b9128a64f016c99053258042038273fc68b0d5139c673f8e71088e39aa73fc44308ae39fa990c0332641424e8499024a647100c03383dca643022c83d8842a63f118c835529fa53e1aa298ec857107d35f66be84431af534d669a8e6b089234c269ac45b088634d298dc4451b054c6605b80e482c3075c0b0523da47a054298bcfa91f7e11146d75315807e0392989c21303b14c4651b860b14c14c3e01d864d20354c363268129058d4c2e09492c8a61302fc13e51bb89ee46ea83cc20f20f14be634892f8a0570bfc815525b8b4a496a90dc2f52435457e108915e884f1b1c213487985da21e2983c11d235549b601a926ca41b0e3c906451583321452980c5af2601))) (q (q (ReplayFast.packedGroup 6 0x4a543ef83b1204a218c015803d172a2df45db80b909020264014811b1ffd2de62da85a30b12157c2b08c2b178e2ddc62a9205007a134c627864b0762216e85384ac8a7b16442c7858b0b1210dc227844b089a10e45c78c5b18562ddc62a8c35263e120401f8067266a417c05c80292332046c04c407180e214f4a338c1c8a7b01c421b91f318be2e4a258c0b301721e6a04ec5630abe17bc20a4071896230742d98071175e14f45bc802f013a158c42d87ef0fd21d043ff84a3094a18c408685e721ba2e4c20283fb17a2415462c8c2d1792060412f921c90b714f45bc84b1183a02742b1856128c612c460e85b3013a158486f85e517a217348248c2c8a7b12c48eb8c1c896302740388baf0ac6158429e8bdb18b212c43ec87df0fb61cb440b87fd09fa13ec25184a503022de4a35810b0e021bfc37a86a3012e216c01f804310822e4c5e482930c6d2f6e0388baf007602745ed8c39013a158c2b087d90e5a0ffc20594648a7b01c45d7809d18a214f462c4c518ac212c40c192808a7b30e40388baf007602742b1856107fe102c6168b7900b605fc1e287ef0e5a1d043ec80892602043429e8bc8987301c45d7803b013a158c6288c591872168c1d687db0ffa51b42514c51813a01c45d785630ac212c43ef87db102e1ff427e84a50302042c04f8b78987301c45d7809d1872314401d856307561f643ed872d0ffa128c318856118c630b42698adc98c7158c2b083c30b7a178a61cc03b0756429c603409d80e22ebc1f18c39183a00ec1f983f107ca2de462c8c2d0b9a019c90284d318a2301c3f387df076216bc5e48043013930e61f185b31fde012c0288b9317920a4c6314c078abe158409584ae90433fd4410407198c601c460e85b326ba30e4603804f0ac6157c2b085ef082a1fcc39792c323ae51a47f7546387f6518a961c071183a16cc02792c2a6bb01c460e935d08be440a9aec071183a013c9ae94738b661f929aec56328e6107c58a8071183a013c802857125de15cc382924526b951ce0388c1d009e157c2b0947128e615c497785730e0e49140fe84eb165951ce0389005183951c62af8b36a8df1c942b8546987f651965bc9463985a48fe02d83c4980f48fc6038c38a47f10f46314c0798be301c5c94c5f88aa318a603c0b9180e075c62f845118c5301e0388c1d009e48fa038c5630ac2301c5e485af28ca2de4a318071185a016c1e2872d0fb2519c42141618ac651a2038d467180e2f24a328b7902c22f4403883a10452518c2b1855f26021f643ed8ff510021ff4252810d1726011ca378029014602e420b8c38a8df157c2b08123026e12bc628546d8c62179aa32d46528ce01046038bc90ac64c043ec87db0e5a1ff4252810b012e51ae2b1856100aa019c1e28c2ca8d34c04a2484a4a8cf1134631544d8ac65132603cc070a7951961f883e518b242d46164c07980e4c145bc4c07806e113c2b19463021a12943fe87db17b74244631453da0ae2e4a0b0c25f02c2042c0868b9328c62f6c29e922c97b710dc225946501cd14f62d780330abe0eb43ef8825180e0e04141838317b614f4867946583ae317a0b0c5af28c6097c02c823526420b6c21b844f08962e4c0b08c5ea8c70fcc1fb8c1d200a3162162c6510589106e2f7841aa8c312645494adb95b62b52a2fc54123851e8e1218e7f04ce1e8c42f545d8422020443b545b89f24d3a932c0c324c9516639286230aee07fc2455457802e008c07244ed8d2a13b2a2ac5930b161792a29c65f0cb61c5aa28c6910e2e197c277544f96062a343378b00a89b4c04a2484a2a89712a4a24c7ff0fb9194e32a86530e2d511e107838701920712404c64d025a4b24404839ca88b417ca21c6c50bfa0dd242cc61d04862162879c615093243caa18c68909ee1aa2809c3cd2026082424544d182d213dc26851a9820e18b4a188e368c7b08448d4429b879a46c2048c6fd0c79023e118829a80030244000808ea88316ac40f864d21cd50fe1f18cfd287b012ca1dc5b31fdd50e62ea8716a86f4bd42ef5435a1361c5a9bed37d14a150ce2dd8fee950f128424c8a86a86318ac15a542f8a9a4bbaa16c61728591ebe3d782a4a85b1c7431e542b87460e7c23344bb8cae12eaa14c54d2385026e033809aa84f083c1c380c903914d562fc842ca687176c2ee80ea82a705d48d0901f0bb24d0a0a6c153000a053223ec1ed08f9366e1d08d9aa5fb00bc97e502b8b4a40aa92dc03524b5491e0eb9246a68f1aec9aa52f186964bc219bc6c7066d4bfe01992fea24f1aec893533b8d324d1a2ecc5d92675474e0b791d2a36b1b0c8da51ef871e47baa12c70f0e121724373867b0bc9508e22a843d1ae1366e2e885a09b3336646c3cd871b355086a109423089a11546b654239ae6116c7a154219eb63d242278d78a83f0a4c7154f41887a3d02a09c459089635caa02c015003a02729efd0ab168144d669593de9a9f44d4a098da5050a3a22698cd3105260a347174d319aa20a1c6984d2b9a56353a6cdcd9b087e113c7cb4d9b9b1e10e46cd4d2b852a0a2c1488d2a9a9f501469782871a9d50161499404a83b02fc1b3813d0359506e2e4862e9fb71e843b74b239fb62c2c7ed848f164550661d888238a76208c3ee49c99392090c4e0522d8b5e00f491654179a520a2470c541593660dec50d54038076) (ReplayFast.packedGroup 6 0x1d16086894489b7122c0f7c6232719070e26d84810415061e0a2853109e21bfc2af81ef03d207cc37a8b370a0215342a58adf132e057459d89df167a0fcc0c3876b0ee21adc42e81c328b61aa41bf8ab3067e4da4562407180e216ac27d87370e8a10dc2318747177a1f9c3ef9025076200dc5bd474789f600242af8b370a022b7c1f290ff18451d162af905f086602f43a28b8b089e2bea3a2c5ab177a1f9c3ef8745089e00dc1d847458b5615745bd803b04162f4426d83e5170913ee39b85170a3614743a287ff0e8e20ac280856f0ada150c1d180090aba13ec3c584a3286e188c38b44fb80e216ac1d180090aba13ec22688d716b200ec1d7849d286e188c38b84dd09464b7c44648d78fb220045de8c4e89f70e8c004855d286e235c31184fa96b311345d6482b8e8a1ffc57e844d0a2e313c3a280710ffe2bf4227844d177a202c3b38b8f1056156c0d781d718062eb401d82ff204120ae5de8801109216ac28b86cb1fc628bc16d882b07c6142a415c5ab15c22f442058033007605745ad47478e6e1d143ff906b0e8e1134410c44f171d1ffe2b1853f083e2c523a2c0710ac61d1422f853f0a8a107c60c8b270daa2fba3c5c017004e056a3a2c5170e8a1e2a3e3c45518311e2e2b18b1509e2002403886f51682142c1f183cd133246f455a887323fa15846088c0b177a1fac82447458a3600242ae85010ada4bd42f247378e8a10a439b87578ac62c523a3c56315e91d1639b94708e871c7c37347378a025152380c2a70bb119ae2af85611659171e02480e08007158c2af80028b471ffc3f4430986124a1a29ec721238114ee311848889f71c5c251c69124d1010e021920a801316cc0044417813a20845bc44158ffa1fca126c0b9206907de00e815a82c3004c04b4009801214f2097c3cd0819046e0518ad30a022bf2058c0b901c9028e2b08af880071fa439687f50fb2105c00183ac80f31404842400980e2046c2c58b930b6a2dcc3ec853b1fea00245bb8b5d089a027401e885b16d62dbc903829316b1002629887db0ffa1f647fa87970b16168c2b1803317a20024226809d094a128c086807916fa2eec9038bb680f3042c3ec8ff5013a168c0198bd10b1a162c0518079245a0a1c18080b117162e1c5bd40b182c22e849038ba481471f8c14885310fbe205c3b385a30dfe07bc0f486f50ac2028c180921b245a181c04090f1082a13f492540a38ac21f643968563078a042c7fa809d0b4600cc5e887df102e1f8c3a0858d014602c48e4808d04be04bc326828717322e6c0b0cb95017202dc5ea412f8f9a15843968563078a0a4410f87b9072e168c38086ff0df607bc0f9812f050e18041b1858702c2171c3e38328825f15843968563078a3fd404e85a317a20e5c10f87010dfe07bc0f981f7050e18043a185870e5604bc3c540b18f6615843968563078a087c7fa809d00662f443cb83970e021bfc0f781e903e607dc040922d050e180417b82eb0e860a8c395812f0e8a1d1c3e28769064e062412684fb0b8e19ac2c340a38ac21cb42b183c5043e042c7fa809d0b4600cc5e88797072e1c0437f81ef03d207cc0fb876d0f82028c040922d050e180417b82eb03121d5c19384fb001e19ac39b80b10b0e1ec43c582a30499028e2b0872d0ac60f1410f8ff5013a168c0198bd10e820e5c2c687010dfe07bc0f991c9011a097c41586010b0e19343ab800f01462e645ca8b9b97162e1e9288b8697332e7c5cd8b9920ee2e5a5cac1d7231d1056180814c82c3193417582c28013162c38085630abe07dc37a8baf17660584a26810d171e2f1c31b8417082a20f400480af0afe1ddc5ec82a30fae2f3c12f824e96e7168c5b9803310862f448488bb296e72ddc5ae803d212114ee3ef88250a762ddc5b9844d16f114ee3ef88250a7611345bc8bc105222ff229dc5a300662f442af8bb318b614ec36b8c02972701c408d8bc9089a16342d185630ac22e4c02a806707521f643ef872d1fea200441283c5013a2ef45bc8c23183e309c9288b9497272f245c98b9d0fb242440158096973b20045de8b9321b22e565e4844d1fea02742da858b173a2edc5dd8b95204a1f7c4128b791782481c5be829517612f6e14e82bc973b2f242268161289a00f498087e305221f7c41288370ece1e5c03a85a30e02157c0f781e903ee0a4c087874f0e961d343cf87c10eee1adc14382a30c0e2f6c9168b9d21e214ec33a81c50b0219340a8814d25e2002c1a9825304d12f6e1808b9c979301d42d1870103d207dc37a8baf007a2f445d98161289a18dc4228753021e0a3c6014bb38896113c21c8bc89727042c2d18b93089e112c226843917662f245e8c3af214e2ef25e4c58b178f316c5c78c35240e313a5dec55f0ac2192c2564bb3807a2ebe2da8bc69727158c252944907512de62af8b928237046c29ecc190b6a2ecc1488bee823716d41f183f307e20f9429e8b7902362ef41488bf8823716d42c6858902362d745b4803d10b62dbc26983df003a42da42dc55f0ac2216a08dc5b50abe158408d8bb5007a2ebc611885b8c96216c4254baf807a162c5d7829317092ebe2af884b0fb21f7c7fa8825013a307c9038c2717271b4c29d411b8b6a1624991920509a6046c5dd8589240a134c03392bf05262e2a08dc0670b22163c2d1855f0aba158432584ad0fce)) (q (ReplayFast.packedGroup 6 0x4214280811b2336152c5ac878a823712dc08d84a1093a00248e1855f0aba2bec57f854116b1046e84285010012470c25b855f0aba2b7c8cd85410236127c5ac8ae2896f00242af855d11fa40348e081fd03fe24dc2d884b693bf0f3456b48fd8abe13c428088fd132e2b7c4ef8b3a91fb002428091c30a82157447e8b0496e70ffc2834b6f86aa42525b5c1ab0d8e0dca5b4c55d0ca52d7602583cf1fdd2d663118b0496970e8c0048b4b0a752bbe56a8929093e2bba469c70d09be2b72448c0fd0412157438b88d307420f5c1e68009112216c435f48d389de1484242489191ba234c24e8890969716dc4a24b4983fa076259ec5910b3e19f24a0c913093e296246bc55d11ae1c5c28d89409633470c28d871696131574582c65324810ed62db83b495d716dc7f780170b412ba62d88d9a956718a41eb848a928707340ad48fd8012188c9da48fb8b620022415c0090b6e20ac61a8439183122363898b0515ad12de447888d00e223ec38992d9096e13aa47dc6bf0e2e1e6c34884290b4120ae21e844d18191d5e38487072025028e39285de80e316542cc83d70a7500264a187570146158441580090eae01c42b088fa80131d5c5598071001215841d288fd0eae028c2b0882a91fb2cbc25b88e90a7523ee56b8b2e90570f3459741a5834a00a2051c75701462b8229dd2d9090a122c214820909da1682051c8fb1566028c25b83a500e2002429d882b076a3fbc20f801725b21212415c82b18260f94612482b87d60fc4605453b9056028e55980710ac22bac051841f0a762ba42e6920511f92ba62b08aeb1566028c20f8ae90a77158429d4ae98012173491783de814715840518aea91f72acc2b08ae915d623ec20f80a381461734038800907be481400883b911fb23f460983f316e123f61fb83f116cd23ee559800911f614bc10281ef83de1e6a47dcab30ac22ba447d88fd00121c3c35f85cd09092c16387847f239a13aa574c07110562b5a56ec205090214ba56bc4e909ce0824389848a958b084c8414ab3a8e2250e03890848f171e2c56f48d1890a121c3898747841213ba332c2050a5d14ee2428fab0c46250c2508b4a8a071214243870f23190f6629385290e1e464a04cc1ab227901c604c855f00e22cda1ddd34f201e4bc2038c0990ac62c5400480710132140c1dd8485074223a446743bb8c461c3c389800900e20264281853b11d22b844758b3f25b2126c25084b715fa24e49bb852f0cca03f41ec81fb03524d3406d9083077611aa29dc5630abe2c544748b3711d60f344679377096e4b62281c09909b7158459740998a7619ac29d85610a06466c57c80990a76140c038856107fe12147d58623126a127c59840998a7601c42b18561013215b4335853f15f22c4426d87470911026629d809900e223448cb92d691a314ec28148cf890a1e6c26983d7040a1afc29747c7a6ee121229dc50100e200242b1855f0aba470c2b6853b15ae2b7c46788d10e8e121426c83d70f8d14ee8e184f10abe14ec29f8b3b132e277e39b8a4a8f1724dc2508b388a7701c427885630a761e2c4c3873714651e2e27891c30ada158c038853b0f160024280849d0e8e157c2ae848509120e8426c83d7126e22343e3c7170d7f1afc36185a08f17158c3e34747801215743c5453b96322c0424d849d168a14ec49e407180e2470c4ef874715f9277e3a389df089611442298b8f203a30624efc747001247f40388940928b235c4a0cc15089a316a46bc44b08a230623ffc7250bcd1d1e3a387ff083e1d5a3ffc07123851f1e4c6873714791d1e03891c328e11cde04387368e8b03f424544fb809e3fba04cc55f0ac2470c5a440718abe15840388099165a158c2b0853f083e2c7a04cc07101320ffc28184fb260613c42b08935166629244ca80810e6f0d4c3a345038ac6158458844fb89f6002428d80710aba178497a856d0a0913ee038866a8147158c2b08b07163e2bac24d849d16964c0c4a1409980e2158c2b08b1100e20264051856109f6188c56e849b166113ee2b0848b01fa136e56e849d12690266038855f0ac2026458384db1609026603880990a06136e28e80710aba15bc0e184810b9a4cd410541c38b9a0f6a04cc0710abe1584574849d128251542b0855f0ac62c745a4905f2822173490240718012157c2ae873709f601c404c84db20be10b42198013017a1d141dc8b810ffe122c0e1856f0f8e2c223ffc55d0e121e2e3878623286d1d162af8501166d136e03885630ac210dc22f84631702136c1f183ff0816302c5b3810d00b612942d183c489b7179c038845f09f61cdc004855f15be17942e68c0b07da2d9c998809f260610d204cc07109f61cdc0048205018210cc21a845f08c6026426d86230ffe122a26dd38d0bbe173424540999702157c280840b16ce448c3a2407189f61cdc004809900e2081406084350f16140426d84fb0f16140439b809900e2030421a882b80121ffe1eb85e48f17157c27d8b368e8f1bfc0f481f30dea40620c3c71308fe13ba04cc4fb0abe15bc59b407189f61cdc2ae807109ae026421a80bd0415026627d807109ae157c2ae820b25be120c0828b3709a6157c2ae85010ada514c260801501322b7c1f283f316d101c627d87370abe1574038905f085a2cdc57d8501089e2b7c1f281c3170901c603884fb030d) (ReplayFast.packedGroup 6 0x3cfa36dc6a5133e25bc1c193750d02257411882151cd23fa411b82390db6004c6c2858b033e09fc133cf8f051a3bb20f6d119130d05960b2898703da266c8b3899883db0cfc352899f0e32259c303861712ba090c0f687af0c6d05960b281eba12a26620b2c6a5133e182c4ae8967042a0cfc37a896f06aa25d44ce82430d161c640f5897d03da05943e186f90f421ed414f828304cd0596347928302c91be63df87c310761ed4152829f0df209b436f920f0a66265a0f6c68b048607c40778329120a1f0c15d88411336185c31b41eb86fa1acc13781eb03da07c41b191bf06511bd61c986a5133e182c4ae8967070608c437a897d0d6609bc14b87a50f920d8c0cc8997222e266237ac95d04621a944cf838305b6182c10a819f1cce1b6e7f8823703b11b162a886ea8d4b153c4cc460584f202ec9d34325860e1b9a0b2c19f064a0ca415f816506e60dbc8dc86c521d507ae1be826f0d660a7c3d987b10f821f2c0f583288b3b0d5499d455d8e1e1c5438492f520cd02563948095259504fe28085e6812b04fc39493870aba153c10b82bb023a0d5c2f38095012618141da83a30b3a2362302c227045a2cf418e413f8e5204fc965458fa6e62832283c58f1b5e36442268da6880f101c54d83531401101e1a683511471100633191bc827f4214200854f06aa1ca49c382b70aba085c2b282bb023a400c09f44018126019c2838605237a198c996413fa62606740cf8279040604fc35286db0e26181404a8401080e1d142178d990dea44d41c18b028deb22e445d83b48db70cf49fb943522591a960cf82d70cab16542c685e08c0b1a6428345bb9ef24b747c1459d873e36622cbc45308a2363a162c12d0589163e2c7844f08b63f2a2c7cfa908aa3e822aed085081615722b9d3510415157610b855d0aee07340208565221115b669d82831ab115762ae92392109157684285010ffd07be22681ee8a770a54696452ba0e611542268d8a89b718243058b46896f261c57c84f71601120e2c9858b0bc111fe2cb858f0bc10f662cc85910bc10cd68d085d926750b2e165833487af16cc2e683fb0bc90ed68b081d8861734c47788e73050a363a111c0510b760ee20f7c3a710ce113c2258dac818f0ed45e185b507ae305c1ec8483171a00dc11187e30ece3fac11c804d05b62ea40f7830b018e0542111c3d7182e120c5c6803707b2088c1d543d99886113c23f8b8c87af0ed484e8bc284470f8c1da8bc307ae120460b40a78446029c395430b85b60e5c0f7830b18c240943f1876702a206dc5ff430b83de0b6c1da8bc306162f945ff8225036e05443af872b07b24c145ba4483876a415c5e1448180a250ca23fc5670ad610dc21c90711865058600d816087b315a42b5805900b62f321ebc56b18860f941f98c2926462dd21dacbff052231720f7c12b02522f949448c4c83d304ac32584b28353447436e40718342085c2a181da8013158c00480710abe06a40f48561163a140456c84f11642263c39b8a3e801307a4004818f8a7e470a004c009238607a2004c1e90a8615040f481a9001215842b1807107ae0ed42b6855d15ea07bc33e865307b2039c0c743d9856e0aec91043d78a022c420f7c58b00e220ac98f818e835342140f4418f831e208460c41a5835206920f4c56300e22c520c7c455089a2e020c3c30b06e5028e9738aee80e301c405180090e46490208dc21b0ae5028e038872928e2002432b80710e0a1c1c2b080a30a56080c0c3811b09d62cba08dc11b00e21c1438480090cae063c20f80a30a56081424581e91289046e0c380710e0a1c240048657031e107c051852b0406081424587070ac22c1c08d84ea83d30fe41da40a38146061c26d418f890a2b743cd41878e5201c2051c0710012195c2cf859d0b1a165438487050e0e061c1e68add0f3610ac20f818f09d63f9c05180090dc6156c0d7802b0cae196432285610d024eec16d815717c6312c5d38129073a49c40a8418f8ada046a0c3c7470915046e1e6850a80e3002408d84b700e2163432a8657030e23441e6947115ba07ba0c3c11b0abe2cdc20f842b001201c432b859f0b3a0f5c25b811b0cce07a437a8afd16d2188c23f8483030e223459f91bd03fa05cc7f384f1093e126c55a899912722b8404a8b4102420d2c8b191790ab627840c78149152d01c625b811b07b2120403888e911f64b644678429083e168434a8891156501c600485b1096e0f64240811b0aba23a40384481874a0e8c1d087c680e34b64038853b0d7e1684214879b11a61c5a1ecc11b28e10f5e08d855f166e12dc08d800909020f6428183a50cae137c1e683d711d218148ca879b0d86224457584668c0b00243128ae8890312dc08d80090aba107c30282050906120432988910e1a14ac26a88e916962bf2302c41f085212dc08d800915661814386870f0caa122c1e686a5002e164446e83b911ad1a961d180090b4216dc46b8afc8c0b157400484b70c0a2acc20f84290746046c35285a10b6e251457e46a5823623a2302c6570a56080c0c38652896f136c08dc11b238614c400486670dfe1bec2af86f50ac22cb48cd854115f22cd425b8b310c0a127c36d893510d6470442b8995166613c4352835314911e2e1ff90fe896f002431185610236157c59691c30a822c2208dd1c30012157c2ae84b70216)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c46248dd842a067c46e4b59804a00642a7914301c1071e1c081c696970d341a98a9a8ff31c9c965447d8ff21f54248841108fa447a47cc5610abe23e2559c39f07462aca59dc70507292cce30e9248902b20541d541e389d21c1c0f14b2f840e1c5a596c2931cc52c861498d74963b16bc93a4b1988fe22d23f8c3e508ea1e943f892569623067c1b744b58ac2157c25a4b0985fa0bec7094b07a10a156a582d0850aad2bbe2d3932a95d740e41d742518b8a0942574c70d0dcd2b8e1f48d9292eb15144ba4add87420e8c7d541f586fa07d256cc54d28552ace9c48d9894df0e841d188e88abb15044ba45118aba14424cfc71d01e243ca46fcd9911bd2676199825a90ef0204108871910ed265e1c381c8932b07ec1ca498f842a42e24c6c4431f6925f638e945c92eb0e8c1d2926a91f7150c47d49458c5a0e841d18107091923f610181fd03b51bb63768f8d1dd20a1c73246ed91fa1bb474a48fd85060a4478048fb83424672474c623090923961d083a502ce05a4462447f857211fa46ec37506de1c1497192ca918b23148de88e491af0bf472048d3833605540ed48cf842a076a45dcd35268122e67ae8e8b05de3e1244dc89b05fa144244dc89b1b860b9c6da489b85ca0bfc72245218e2e148437c437f86fe3f7a448d3af26fd223628b85569083075c977482b905639cc21c8e809057113421e8e6a9043110c7a747ff8cae1302275c16f09d51f1e34c83568f7f1c8c92c47af84fa09e43d6c5fb06e51e96227803707591e0640d87be8973124c52043d387420f4c0b784b88eff29bc48b44b989d612e42d045718e42152c2b8412582f6049495d477b8b5e45923aec4f702d240ec26847479cbe098c671463b893e18ea0a6d0f902991cde34c93668e2b016413092088dff17e428d84328df7030c2fe827c8df3514c26046f58a364d5236dc6570d4b145c260455d85d60bf41808dd48a23144417482fb1e3114466fd82e31bb5072629b81c8899b162c90c424b8f72088432681290b0e1cac12592c8885715a48ac43258cba0b620f5c64b025647920f3c2ad04b105ae27283e0822f0a9c93387d6822304440f38116812302443544165871a059c3ae4113933a2664089899b03d624140b5816512a2032419280e7130e18246d24325843a044c4cd871d03d624140b28951238645a4298853f133e265c3039426822725740f5890502ca254410780c902d6266415c8967229e1d2c40c80ef071e0874089898701ce2e2484291c30a620c949b58995080a0ffc6cc939f1b26103c4cf945f132e065c28884cd0f010c964828981013e021463d411382d607ac482816512a203241078325131a03c4089874d0d6e26640f5890502ca254410e91c322d214c429f855d133d0c960b581eb120a05944a880c9041e266410e91c322d20ae48cd8531133e259c4cb83872166453a0b5c32502d6265ca2f899882d705944a8819713320c94391800903d624140b289510192083c10e91c322d214c44c3849d093e26044cd936b057226544ae8967071e03bc0b581c507020e544b7833f06aa25d4121922282d707ac482821d064a45a44c3849f13360ae44b380ef071e12744c0936b132a1a244ae8493131a188c84284f10aca00240b28951041e1de43ba877b10ae1ddc3ac875102d61a144ba86a5053e0a8c379842a8d4b1c8c136826f12fa1af481e8371065e0e52215c2610d510c9600481eb120a05944a880c9041e267c38c8387064a266c15c895d12ce0e3c0778999043a470c29886a513024dac2158995131a1a2430e8493130e14fc4cb81970d621dfc0e246a5a38614c40f5890502ca2544042849d0d0a261c3a6853f0d6e15764cb8197288d10ae4cf8719064a266c3118999210a10ac1ff84848857267c38c83251336266415c800902ca25442ae8195032e25f44cb842b085209f4907455d881e08749b589950c46470c298856503d624144b380ef071e1c9c0b28951070e0324107889b113a07143ba88190eb205ac4ba911f132e2c6421486970d2617742d0432583d624140b289510c0e127c24c8999130e26348cd8297284e265a150c6c127150a5e29891c283db1af484341eb856e26740f5826d02ca25444b3826f12fa0aec907899b132e1c7430b82970542267c0f683870c0e07ce0f991a6854307ac13682190e461af4871832521710a5e15d81eb12ce09bc4be826d04320a5c85890e3040e42e435e872306ae0cbc38b855d0dcd0a5e0b2895112de0e0415d899b133a267c34093830c0e3e3a0f9d3d710d907ae15b89670576266c30b82a1133e1c6c0f9816512a20e1c30381eb06aa25bc4ae8231052d0a8615b82a08c730f347d542a1933a0aec4cd81f312ba259c30b871d02ca254410c90b906aa25bc1c08231052e18244c3914313310a5e14b87ad0c6d07ce0f982bb133507ce4ce8639133e1c744ba868b0e460adc4b3895d0c2e090c1a493c7054207cc3d991ef10ae1ab435186670dcd07b60f68729133118e615d899b0c0e1c6c4ba895d056e259c121861705421ddc41e863683db14c40f6416582ca26720f6d10d133105960f586db06aa25d40f682b902c907b636d899b0d4a267c303835512ea0cfc38c839302ca0adc48281ed0c7220fc42b8e7f09e242844cc41ed893e07b44cc46db8d4a267c4b7838326ea1a0436d895d069e) (ReplayFast.packedGroup 6 0x9c00b815e91870ffc2f148c18a7e214245fcd29051a38621bbc37708d522f601b83aa8fe3169c3f842cb9fb22b6a0b5c5d502d505b60b682ca916f00245d148b38012303a457c00916d922b60048c40915700245e548a580122faa451c009177122860048b88913f0024622489d801230ba44cc0091879225e0048c48912b00246104893801230fa07fc019053a22cc07f488f871a4cba444c3a727f5221e5918e20910b4fc43a248838696457a440cd0f030238521bbc4710a8e10d20ccc5a70c19008e459801f002e0664440826f004623d446a88da8047008c44488a08333223c44088a111ee1c7c01188b3003e089c114822b002e0664441826f06ee22144188097110e090c70c88c7115506664508023033222262a788ae8333008c45088f70e3e418c4c788811166089c114822b0332090c13788e283330ddc459826f003e089c1158017012e06644188897010222720ccc8b301de0cfc1c7822d04520d5c45f8a9b112a1cdc2af81990422020445e84f702d24642440c023045a08ac45090e30a9e232a0d9c081021d008e44781b3045a08ac45090e3004622da0d9c8a111e606cc8a188988367089c1158ae52269008e0118881045a08ac45090e3114a23cc459822916de2314451889311f6227a011c8f31142008c8a18ae5036608b411590e31166089c1148d2b1112230445b8b6904862dbc4614889916608ac137837b1dd506ce479822d0456228487182270046450c57288eb1159008e0d9822d045622848718023002e222407088f08367042c0d98899802e008c07088c083672284116822b21c622dc4799095067e083c45980ef021608b411588a121c60e3c00f8229002e2dbc04b837b118622b446688990d16090c040816706522d7c3e2875303f206cc08748fb8486020447d835b195923fe0048bd691f722cc114822b0486020465548f980122f8247bcbdb116523ce479822d0456228487188b304de232a47ac22b044e235465e811d226923ce447822b044e008c00b80e11a562304113822b281638e2478c227045623ae1bd913491cf00245fa48e587fe1d120f9c71b03e5238e74e82911c31228644788a091c30df446fc26f1dd5236e04b8227045632f464c828719d522ae1138229045632441418caa9143228445548d5844e08a41158e9904be38b2463c22904560a0c148825f1d39228647a88b3053a0af44508227045644d4463916728ad231e00b802301c22284460c227045644d2450c8b3044e008c114822b002e230446380e1070e0e0c5b488a104862dbc45148c7918222cc14e82bd045a007c115801722ce2c44a2b809706fa222444c808111a92306116822b070e0df44568b11113d22ae48088c1045a08ac1c3837d11962c4445548c1915e089c011822b002e236c47f87271182038489a48c1916608b4113822904562c44465826f1d3238b41218231118e20c446048db91660a7481748d984c2388a45bc8b706ee0e0445248b7916e0dec45048b391660ae41ec48d5844e08ac1d148d1880a4212464c53f0869231600f8017012d16462c885990bc922d66a08d2d04be31c2454c149031702040c548a78e0e0e9244ecc930522331a447c2bb07b106fe3b5876f0d6e1d440df48659d7239a412f8cec90630d54965480d84de185c88386368fab1c34383899506e508d62d783f30469193e2699124800f193400386728c770dcc1b785e98bf64aba268d431101a13422aeccfd0a2b157428a83f107ce33ea2aec51519de0fac679451587de0fdc1fa8f9088ff35fc7c081b91be511f689181d888d3392c72684751c9d10462d583ae874b07f41ca43a398da193a1cfc0ef2272511a071c33f131d006647580e308d2006446c438b91a21412071c8f7074a0e8c07188c90132239c2af801911b223ac1c5839e874319b43349092873f2b64454438b874a0e8c07188c90132239c0cb86b111e61c6428a801911b22274472820d0716238c58c838f16650e2e10688e507420e8c4a28487116a03b41c787d4804b215c9a74019803218ec47b4019874a0e8c07188c90132239c28a843711e600941cf80190e32182c1c582bb01ca36621c5c8f10a661ac42af83a1074611fc45a838f0c2e20c423e85e911c6127c7d5888e81c7038c453860b114e038c2ae88eb0a2a23cc38c838b073e0df47b6438b915223ec47385330d660e2c897881910ca0df48d3438b915223ec473855f0d660e2c21c841111c6251453788b511e2185c2f448b1a62e435c7cc84491b21229e46c88eb15b215744544827867e1fe2071c0e311ed157607188f707460e942ae853111d614dc473919d0a4e07ec38285768abb157444e47d587420e8c1d288eb2336234424288f90c1e416a35ac5631665157658c88e5041a06548a687d10efa4834a2388e315ba223a071c0e30aba25d41d28fe327120e7c1d188de81c723ac8e188eb0a9e11a446d81990d6a038c31d88e1114e29bc46a847f11620dec13787cf06c518ee47584690a9e2aca071c53111d611a42a788db11e60e841d1871d0a2a038c3078615090a238a28ac8f307420e9446240e391b21ad42af838b004a0e7c00c83a1074620c441685150faa20f4471912f128a3eac45a888f01c6209c31d48db91d600941cf80190746153c23488db01d23662234c39f0746152c5ac846896d334fca0b48c58d12)) (q (ReplayFast.packedGroup 6 0x96a67dc3330e2d05be0f0816e99df1b042d0469588561a542d04cad80924c6262bc59318ad30e661c8c8f03063432636d0a918ce060c63e4c6380324e42630c517251d317e5db8c5d827642da62dd0a918e122368d8928e8d2f156c446846a8d271a5c34985a092932524483452d803206942964c5984fe166c16c45f98bf21c5a62bc59b0d3531562c592d098a71a6c38b4c51804205da627d1c30a0931369de8918989719747ee4c4989ba05da623d2af0b16415260fcc1f188e337c1f28cdc988f0fb41f98f62988b439c0a84c4382aa236a61accaf1d5e3a846e38c351d7131068038d98987f02dc31d8278987b02d40704c3b80461c7c47986e6933b175c4ce4c39830a05fc7084c3799a24f5479c4c3580662f52619c25b11ee231c1054c31a8aa09fa617c20503fe076a616c1d5039e082a613c03300b2309a615cc0f1b7930a605b85fd0c56240421a4c2781164c8439d857b2475168e2d184a6984b397460e80a9087e1062611c3010ef5308679f83011bb930266048f84983f3dc467183e91ecd307672e84751cb5306e17c8e68983310e49164c17823e04641054c15920a24640a4890898230b3c5dc802884ef0b4c13b80288a4f00642934c0f85ea0be474546d98db21b5c7e54c0d8b5a00e493c4c0b918a13a2604c3011be530161808f8a97ff197416a4bfd8a4a2fea5f2cbe517fa36541428ef497fb0a1c1498d5297f717e421a45238a462cba5fccb27092e252a5fbc0190a590a061b6828097eb0a445f9c28f1b512fae6a2825d1ae52f966998e79051a38c25f1c913092e2902438c243069221c258cc8db02411aae90786628a23144458c8db88ccb128c355433988521b0c332848c85930b2419c4be1a1a211aa327c3f90c9d2f6e2d79352907703fc15a46df854e1bea036c06d00d2082a163c20520de38ec312848a80bb0f9422785ab006e19341cc8129204a08041768bd50fb21f7c106901b03621ee441b930b058e19d40b386b30e321b7c7ef883b014e01743c1439d8c960e72049c0630126018443e4bd98b5643f25ebc2ed26152f5640f909f08212e6e5cd8bd18396082a5e7c6230f3638dc9bd4bcd817e082a5e5c21521e92dde5bb8bc9979206140c08db69793325c0c18c8296ef411c65140c7818e2dda5afc0c716bd2f1e063918296f7031c5bd45d1818e1742448c0c71121148606385208df3031c37c4573818e15ca5e1c0c7231118160638604864b031c1924bc1818e51425dfc0c725c12eee06394369773031c9d74bb7818e514a329c0c70ca52ece06392e49763031c97a4baf818e428a5d4c0c720791976063865c974f031c8dc48d5818e235209dc0c70275233606388cc974b031c8c24ba3818e455a5d0c0c720c10ace06382b290fb031c43e4861818e21825cfc0c7217d2e7606390509737031c8044b8d818e3ffa43fc0c710fd1c5e06387168417031c1054b0d818e072c80448239c6e46023ebc44b10460ea22bfc57f08311e3e2c286748e232c94586470b807e04742b4d03301c9159e2e285868acb4a9c23a92970fd1031e86280c68877120c3eb40c78ad2031c5df8c5705222fea1dbc40d0b9a1782191c465076d081e018825f0f1d08062d58322818f2e3482b816306223fc4100820703b210ec06387110e1615942b392c4973316543414b93806246b483d8b92972b0b6c1ab4b938062016412f808c9723008413f4b8f85b6058a5c6c70b04020e522b4c5650ad24f7a191c2ed21d9001e2d58323000d2e2e2e683e08fd7131c5c287eb23b92e262e785e2829b00ec0a64b878076054484f83aa970b131c8244b838b5a0bac9f94b818c9a2db25bec2ed288120d6812803b24a91f5658e85af22824d4a2a0cb7d162910ee2a09291087615944f085650ace20d22b5c0f10c2a181c82c450f802600840af443b8a8214c4100820703b649f4385856508762fdc5a183830dae2a5c3ea8c5288771504103853108764a4410081dd01ae15942b38b370a1e2e042b586d30dae30125c0c565040e14c410081db0e162fcc36b838318762a5c3eac313259515ae29885670ad610d49218c08887710ec2b28afc8a8314c4388870b0dd1117600892348877117421d8451088e30c221dcc370876311a22ec5670ad641c49458541183611745c1454188ae11645c843a58a82443219cc3550faa4e8c19c870507492df624c8b3e96f700fc8c14b778e4e514a5bac5d923410e76095839c96db16ac22b86d30e66212a559d20f05b105be559816f09d119fe2d8867e813306ac363920f06e61bec0f0809896d31aec99e47cf84de1f3c8a64b5f80de4ba25acc537284d2cce065906496473b5c71e82871e2d2c6673482ed1c792b96082802895bb03649894adb81ba4c4a56cc49912252ace27391a10d220b52537c46120d6162c7e947ed8fda0f1a4cac5990b9e1734039802892eb1aec3734945816a4e92480d1c7263e026235fc0d5024117462e894388033006435f44a38032128a0d2c01903490ed600c83b491f700648b148f78032458247ac019227d23ce00c934291e300649e848eb80324b62471c0192315236e00c91c491ab006482946278032189a466c019230d187e00c861e834f00640d348cb803241b2075c01901d5231e00c8fe4918b00647f34029803200a22d0c0190b41130e93f8a9a804f197c28c84c2802f) (ReplayFast.packedGroup 6 0x3026709846a85d33c3c1748df290cf0bf49e145979812397a0f7c86703de165a6c6c49f27892c7e58f89488b2f165c7d384551b192d56248849f12612c9e5aa894b09322c9a558c16715614496864911f8082074c0e68bc69a73124458a4d2b89222a4a596c29516592ab669c900905260a5472f456d9a5615b2057cdcf1b8e37bc0578df09137090c55645119136144288ed2651c6d35061e784210b412d261018b488ad300fc2b449ff8272468a4b5c7131a81255654d896b153627fc1a589548ab315648e150fb807643ea55fc347157d443635e8bb0942f101c4ac496b86a625aa216c5f5085904f6291813a827304f409c820a92f317d42194341868225e21a1cb4b0686285a837c72320dd17e691086528beb17d42fc5109a7de28da883ca0b0922280a487ca31146e126448751059546518448d50fd85ce0bf471f50f9869a044a4b5c34912d538267dc86fa891f126c2478a429b473e046d181b71c11439e8d88c40a18f4d5c9ef50c596d6499255cc353068e2ae281ec5930b16166c5f04ffd868e2af27e0c5930b16178a7ddc65524813ee68d890069f6317ec862827e961724bc57b849916151a5e34b847098c311ac63084709f5f315c38b48c9919211c27d1c9c9136d2b6652c8ad914813e6e475848a96eb407c3318b749b3700548634277845609da049c01b01250ed601183b497ab17547fe46c180762f5235fc0f70d7d0b4636082d08c4b1c746cd43398c4a0ce21d2c721074919fe183867e9dfb00f48d6416b8cc240f2037c06f02d50e7e107839e8f470d243d146b5871e1ad2768c71d2209054e34c815291c7008c4714b259dfa3ebc7688fc1015e3ee258fc493164a264427b8b1e9ea7439c4f04deb85f60bf46f54c41886e3102295c52b1f4a36a42278fc290433d4c22688209ea73d4c21c8f5a875700ec92a83aa9eb33b4c7dd8fb11f8602bc77f43719eb20dc2464c8c908d539de71a8e771d09376e0118dda88a33e947cd84511f45303e60791ce9fcb3f9423550f58faa3e6a876c72b0fb20eba7accf59089611447a448f5a72a23d27accf5b1e86115c7ac4453a06643b42298d6c9e8f13c49ed43719ec23d1c2268f5885a30b441b850f38046236a876d0331e8d21c6345871910e1439e29c8b42a1af0b3c1b750c586d20c7285dc59b0bf638c438b4ddb8c3e376a63cc975035911162228c79088631fa222c45b088a340209dc13b0df13f6630f87168d2b1a5438b46e98e3e1af43a186e9060e3f6485d50bf8e3e1ba285cceb11cbe097c6714309809a0c2274ac2571d2a0952859c0c1085d42c66ac82d8a153195c18e50a78bba1682851c0d301b200a2850c43d19e1424e28c8552a0f705cc47d50778ca645aa839c6bd0e8541be35d8716a0db05540ab8028a0cb084c06e8120a0c3472c06e9122a0bf417c13182611c35417e64c825d195d416e7c18d7f08b63d9a752cc891b8e097c6dc4d538e1a354a658c44d08aa35ea64dccb104ba326a669cea519a532d6131825d196941665cf8256a0a71cdc2ec91bc973b164c2cd869b173934ce2e88d3296eb2dd439b5051843604820d2c1a50a51411e47b8572a07b0dac09e82d8a0771b1c9bc4d3fa246420c69f5039971a056a81ac6530cf940cea098f59089e35da80cc55708e13f7e6768cdd19124c3c6654e9d9fbe329a74cce9d1c4d201e403828705223a627efcfdf198d3b6e76d8e47050e3cf2655c5890b26498411d4c9199220a1c65550138f4a113ca25500fa7be44c2649d00f19260a2c64c500f850e0a4465e4e39971a4e122b6d1350ada0a241478e389a733694744828f1f052fd669c8bf51b01402669b8fff852235fa7f7c45508290176414805c9a9b35341458d6a9fcf16242ca867c9fcb10d428e84709fc70fcc7da4fdf850633aa73ece7d1d993f660d585549f6b16bc12f93369df34f9c77f4ec79df20a0c7c14ec5981a382a73ecec71d8138ce719828b1cbd39de7118e77015e39f275ec4370fc9386646288c71c61324608e8c909957047465545a3a54e11d42d145f39d7a110c76240af8be602ba403ce190516386a057c0af08ea201c9534ee59dc20a0c79e4e9d9d3a0a0c75b4cc19dde39b41438f9e993b32741438cc084f717ec13d4d51851635426aacee5052a0a2c6aa4ee59afe0a347724f998862366245fcd2d0746098c13088bf1d553e462fd8716882b11d492b8415094d2fce7c48bf31d213de67428fc3052636827b8cd0704c63a227a7d42327c13cfe1478d789e730a441498d6a9e030a4c7a44ef59c9e35cc1498f5a9afb0b846be4ee984f2314430242e188920b8274ac58924493a06740829505123b82740cf3d051a3b6a73fc2391fd2162c00984309cd710b48f4842e9a5b501c696828d283d34b669682871a992c867af8b211ca138ee008912a9c63172c34d4e2180e623da615c6530cba0c72607cc2b181e0bdc7064c6d8422242a62dcc6d18b5384e238853f251d376e2ff85a09b6b02fc13f43d3a5f20f4c8e94dad9762419a619c5cf00da30ca354c71d0d51366e38c8b549b2b333479283e91e41362e2d585af27c63a5a4a2c0471289356638b8cef973a33ba6a9c5ff094535063868d4091f7034c47d4d418bfe1a4a628c01b18a134fe5af83e09a6b2edc85b4bcf8df62f3a211c4230f3534ce5af83de9a6301b412a4cfd973e))) (q (q (ReplayFast.packedGroup 6 0xa742418ff921d623647118ca300b202dc73780330bce0f8c742840d128228d456c90910b9a208c3ec85e108c61e5c2d88e8f049e3a4c2c08b6c858304a416044ed8696283a103c31b040e415c2da84ed0bca0ae4655851489db0c6c103905709da145628a86c31dfe0a247c446c3852a0a3477345159aae36a41458d8089db0c6c103909d07c61b0c2ed8207213a3fac00991e70b6a415c321834505724b2c13e91eb0b362f8416484ed0a291b0e82b863119ae3d5c6ba8f5f1e8a04342d39012840f0c6c1a2820706e244c4361820693133a147e182871ded1e363c689779df20a441438ee68f1b32d474846c385761c9c15c92cb251a44aa103c31b040e2cb21eec1070569081e103943d068a0c6c10382db05761c9c96580e7086e1b0c46c864125960f742ae8a2c87bb4a342e683dd0bca12c42d8918f063d1b0e66b8e511d4e3d1491683f31ead14564af8c5b22ae28d2103c31b068a0b6c28a82bb0c861b0c1eb820706362cb2103d2cb00960f8c01182db221e4a3405080e7086e39dc7ac8e4d050e16a46e88e9b198a05fc10346c386360d1416d851511b21e3459686430d851e3620685db0bba190432182bb00460c6c32985a10f1a25dc96580e7251a0f84210879b03fe0e523c6c5db0bba190c320831b0ca61e344bbc52b22622f8451a478d881a0f5415d80230c860c6c1a292cb07c60b6c07384371c9a257c5bb8c39245a1aee1488f688a2b335c7288ea91d4e00c482083e31ebe3d5c14993e51aea1e343c9872d0fc242447a283d71fa63d349538f50882b0d1c555431b86363fac00886bb082a0ae48954415a7be1aec18d9057267610545268d4d09db2ae408944158c82190c7f5801320ae16d484e84150bca10341e68c411c96008c2cd86911ab209fa20ac6431fd6004c82b909d0bb617345d88cab23621454873851b15a90c6e18d93de86e30a9c9318ee100360cd6164827886371aec321831b0c82194c2d8802312ee0dc42ed85a1149a0cd420a437192ee1aec18d85b127da0dc486f8cb31d5613b489a49778d76190c18d86410ca616c401193bb206a176c47985a1175e1a644bb8f391fc217fc7e9840c92ef1aec01193bb0c82190c18d85b1206a23cc5d7869927760f8c52684c50d760aec9658ee501ce456c21b846512ee26224d0c081125d26267558cd30b4e0ea43ef881709fa30dc1488bc892ef3aac82f88b505222ddc4d348b586a625da40acb1f13110c6e18d86bb0c860d14361d2cb10290c6e35d831b149a0cd49ef43718d764fb44d08335866a3ce46354335917e0ae419a431b8d76008c1a286430c824eec9ef85dd0bb60c6c34a85a10cc20c5a18dd3df277622d435d86410c860aec1a2859b06361c5c2fa88610d86431c1fd83d513060c7c0118e4d03ae0dc457e431b8d764eec2ee93df149a22d432082bb00460d143868699063610341ea8fe119663aac669844d15fa0c7c726c0471dca055406b80288637166c01183d700963f4c3f285ff016e028460591b52196198c18d48b58d76190432182bb004634b477a93bb27be17742ed8415116a1a542d08d590cbe18ac2738f4f07f611ac57e4415a776176c2ee83e327be293477a8d2d0c62166c2fe85fb1e9e2ebc34c8ee1082a0fec725cbe115f922d6696802309461a4c52689491dc222d4755810d0526325a20ac8b519663aac1498455192e3934725810d0829260e2ab846701cd13b627683f7130544b615c8256914f139c45384e89d031c5c2e8869a835b006c0d6806c83ef00440fb4815a25a0c7a27fc81509fd31ae755905f18d60a5463482611a5105c60b88ff698d70974131829318d538968d882bc996f3894652825d196d389613182611c4938ae01980889af30a2c1488e2a9a9b3a046a68d78a25b011c9ec4ee5a70a4aa40998131182e463a72acee51ca93cfe7ad8f370522393a29dc53b225a3cfc72a5159808e4564050516182720b628afc2b70bb21032074c0b701d13cf6027943a9dc30a9c7fb499f810208444cf46bb8bce1aec4ccd09d0b6a0eda4bbc34912ed1aee4cc8fbb133216c42f085cd0b9619549ef93570d761c8c5d849999dc2266279cc2a706693b86526915f27be2cfc5a186071dc20d4c5a0453ba25a3ce429d4ee19d563cf472a8335054e0a0c770515f89060d1418f8317026a263c3df92a9270a09fc2b65159823e046471c46778c2a07ca338c6770afa19c28abc0cf13752d66303871b16b1258e17e8f3692af10842334345952e29341a2834f1696269a1a2ca4d0462255c1a2811292af410411c8e5090ff046443f4345949a08c41a28957131e05724abc681149a2d040b182311cae19bc5a1434582c62f221a1c34312c60d144ab434386a20d0a8a7c0b71c6b0aac9d44cb59c6a0a2c73148d9996a23628a6c08104d145067568e56990b0974642513f80da44aa89ec3830c0e399a89cc60714193a8e919916a93070aec4948c9689db44d4148825f1d450cd619a82550bb2095c0b984ec9253260c040892891b323646515135992e33441488cd898433084723512f82720b5a896cd6b1c8e0a4c79e5033a6724c421a0cb4b069e0d02229c45320663d0a7d3c8eb0909017678b8df91f1e3db4600805d1b052fd62278f6c80bb01747b94bf38576179a28dc47108d6146c5fd4b2d97e62cb45fa4e138ae2490234bc3770d2d) (ReplayFast.packedGroup 6 0x112667b8cf1089231d20b7d1a102dd038601180291c42038234ac0b30211197e251865f0d2914d67f391fb0a5d14ce29a89d513de14cc4f44ef79272124c58a4b8b971610321e7c3cf1f35395e39f800b0119388647b81428faf0fc43eb456b8e3615aa4a1c13312850ac62fb82b097fb03045fe4c33845230ca125c2ed04950f4e2c683d28fdb0e643f643a1872e0e821cfc38f073d354e3898d529bd717dc85d4c11845a30425cdc04717352c360fd8b0c8ad712642b54da387e64faa6b5c6110c26161a2a0c5411271308641b8670969f3bdc2c690bc8d272d3c4f64627859a1a4c19d8627212d306e1e88f4083170d4c0c541bd961206f40dd8d18938b27141c38a9c980b328c7ea447f88fe368a584cddd1e7606e46b544e589ca082a4b1c3690e2d0f7688e83dc85630ac49bd48b985be3c1471081dc8de31bc4178c2ef05e2306c6dc42f185e60bc46e146f1984237ac72b82ff1b6d0bd617a88b905e60bdc72f42f59172258c72742ef85ea0bbc17b8dfa8bb3176458486f11b7d14d69d9853496a31214243870916a118a61e78629090917666fb8c051cc5041671b85d9020923ae475879a83c7078c273447f9e5211fa77bd27b03423bda411c01524a5135e26b84d510453b0e76191048cbf197c2734f4195ca122a79cd0f51d09108e0148ae508453cd60ff900c835b06b412c4b559ede3dd41f48cec96a307fc2bb4b0f96aa24ec2498b168a6b2c3c29a8b509e5f1a2474d4f29837606f469042b3a0160acc89f4dd782ae23140e642e985d20bec1718dd6876b08541da4d8d9b1a37cc7c282ed1e1d2d3e5a78b569dff055c8234ef9839a07da082c487090a04149fc4ef7a17a49ec2ca8bf69c1b25a404089fa9b1b36346eb82ff1e51363617282e71c192c2e6c68b0a9dbb08140ff81d89db7143c0af88c7026a0cf2747c32d065e3a3c597820a934b0b946de4907920e264424c89a4922f090c48b4d8d9b1a24cc24889469d872c9c33791b28c5f18bc38b4ae582022b9275fcd0904be3b3a754c1390649392e30b861513ed074e72593b6839b074c0e6820a9d4f1cdc728901e9d3b1cdc72891bc8c5f2e7c3174e9b8e3a4c743544e8f84160dac8974e77918e0cf2737cd2f021a397a72ac981145602044934cf5a03e4f7a2ebcf5315f9174e67a8ebf04be39ba09ec5d904ae34c42e985d70406081409e84ee9ca3198c907900082d7095c698816b173d325665482e71929393606581109c9743f49dc48d79c96393417388d69c9b3cbc1718e929c973e2c78982eb1cc5391e4f5890b0932276a6e8d1b11fc20f726d4d40522f51aae35591f49af339946dc81b91a5d219e33190a90981165e2cb88671d160bfc6de4b9182ea1a6441191bc86d317ec1b48b91064914be00c852e8b1f4df42c78a9a9aeb113421e8f649aaf06ac5b582cf2075353649780c913a9335e8da8f930b41331601d8033191132d65af820b017600a2655c5cd22252f3605d8bcc994700549924c8b9772463a5dfc135177d13b651c84ed12b131ae3698bc098b737cc2268df88a43135429043e587ca322a04cd09501312aae1b48aaa9883324c74e4c399ece3ddc2218f8297832f044254be380263faa228cf9125a1081e228844b089a3f3204cc0990a16081a52dcbe31459285e4da8387148d26be4d78a0c92db26ec1c38a5c880f101c50b896d069e262a4e6cd7b0d773b8c1468f6c813325dc04c850526761aec4af89cd14b51aee35d83531ff92b461078906939b0d2c50a495586f62b421a1c38706fa27321a0c343068225525e0d031033112e625c8a34969f14dc5a749af870e26ba04cc09920ae190c32089770a0a17741ff85db072a07f45e08d4d2842392a234cec31e9102664bb850512ee0ffc321839503fe412c32081fd17824b2c15c933b0bba0aec29d8ee508d21a0c4c191e30f7e02624c1ce551af23b6a04cc6fb23c602644c14469857614ec07384370bb6177401185a10bd625dc1ff83e30c620b6c18f92410d9623cc843886108c6354c050802b187231042348e4905223d22234d22d08d228f2620ce47245a3cd261cceab19a632cc61bc5a7257242425f0c203040a01ca275c2d923ea13aa5e4ccdb0602321a5bbca4912ba13dc5284b218ca6490258fcce3089a33721a1c34312a912e625c8912904320847a48f411e8506b600e81ac85af0b5c2884ad5851e31fa55ccab9019e03344844ab993a603244964973869225ca555c5fb0d9128a610d940092ef421410342d582720b524a0cdcf1a360a346fc48d987aa01ca45ac717176218ba411c13d04151b0e245810522551aee45a89a6868b2ec42d0431b8b664372103c2070bce266410383450b6643741eb83d90caa120c18d86bb22623de48758f9b1642236456c821902411aee10383450b6643741eb84830636411435d86c30f191aee18d88d9040e0af48d88ad91d0a3f0c1488f7e868b0c6c59682070bce0f8c241831b068a0b6c82286bb02161b0c411915f128234347698fa5046a3f0a4a0c2871d3628a466248238216179c1f18ca31cde3a44742844d1046236476e8e229047457c2f346c3856e4aba35dc3450636081c82286c312ee179c1f1865505b63fe446c86bb245a10dc98c80e7008e263c920831e8d771aec7d246c3840e0d1418d904505b63a44361878c87bb18b41ee46c3857a)) (q (ReplayFast.packedGroup 6 0x113422584391f7935de82f940e96134e5c97841bd837a2c246bb81b71bcd314e390850118a507d638d81f49c2f0aec52c4dfb9df63f2a5aec03100723232281c1a1083e119c5fb846d16ba140a39cc3e920221ce44214dc3880a25da693ce171bf60a5469390570522370a859c645216d247e48f8482a13f16cc8114c63823a027a55fc03f016128663488c629357246c24b8a9292f70c4c285815d0a9e1a022bfcff50e5a016c23a857f078d2596960809886930d244b28a190696298a1a4c349157e26aa1a4c353069225ea2bac7250ae9311602089f1013e025c049804113e205846cd90db213e31148a990b304fd311696587f90e123112859c59b0b16263c33e509f93e2447a5e8caa30576246a0a8c03b02a2427c1d8482390464efc285938500c6018410b8bd0a15314343314db5a5a236d40ec50a1890a0ac424350978556506a272c4e50e2d3d762618b2c9dff16ac33a4eb784320e525b4cb691bfd351e77f9038911f083444741e58cba07926a1cd4705260a446a14d479d6e0a3c6a34f559eb635cc79b8f5d1bca496c7aa505b936e052450246b38e36181c359480d8c0e1c74359c37d0d662032628c543238507d630b860703e927a64f4905a973f31445e642578e1a1c1c5cf825697ff1c1c1978bfea10f3b5412f8e96a103192c339507b8946139a83ac021002609cc41d5053860608da610d02505f230843ef504788b64ec22efc5b10bbd411619582b71fed41061fa877aa07711941de50358bce437c04c503185f220d27f1c44f021a3f8a04dc9f10806026a799c9f11e33100c04f471587ea1c52722c3910415301643f8c049ad33ccc6b48e4505223c6280ac9f1202940a684e8098a00310142404d699e32415c6b482951e653f6e0c083f502993e562da878a9e6b27c404f4737a0021cda782c06d10f53ae62d88345248127561d6884313a92ba63838ae89d1f1b8c3708bb10bc10d1637186e10ca60d1261bc44d186d066e102819b132939ee04f80989a6713646994af582262bfc57a8b01125a267c5194c4590760af245cc02311712dee011907b1e090bae75c8e1b05d63a82465c70925950b56102819f1cf5079674782d4826704cc0f247ad823a2dea3abc1d71c710db6326812918890b7e3948653238616c481a86830bb61b8438b8b6f0d35079628083cd0eae3cd42454133879a1c24389850103c904c64f8804d004604c410c813301a62c62099c04d004604c446d8393056e086415d88cb02be0d5409e80f90bcd04c615b8155026e04d48298356812b04c404a813302320b7c0ae413386da04c67ca8ee502623e54011830f056e0c1404a804d0432313c954815b118a2e3409987ac826302540984f9580460c3c15b8305012a01340aa8f952146034c0e58bb30f5e23145bb8c4f0f193e5609891c311c6142a098d2d514990256026813100463e540aa81d711b6293410c8543012a04827cac04d279204c415b830525521ebc0988ee5061e15b2098c04d0432250c0ae92b702be075c5c68131056e3fc43d6c7ad0ad918160eb8ee486db013410c8bc2817f18141b680bf0bee4c22780cf570e2d013602382b700260aec241827d009a15b26b6ce491e0235b24f8d1d7023a3e546cc82b7260a27c27cacfdb1f2a402e8428afc916b17d445a4ffd95ae4f7a7edd1d7023a4c147ed4ffb8df61e327edc2b71f3b27c42354f958576102c2f344479f3e3e542238f9c931b115c4c64fc3a0ea3f0a3c2c09f12ed0b1632882c5048e1e127eac5a1221a4b427e7c2ed26193f36153837120590cce2a881de821301840844143840a050a12bc33304ad2676036899c88df18ac2374faf81ba3b927abc5fb04f9077610981dd02aa055c7ab4fa5960213e44c34f93987e067c8f14f9188ca1baa7c3c0b723013de606e847c81f30f5407c4f778da62b9a23ec21308f9136e26d933e96932d243028b49174d3d261968f489ec31cdc0ba8f499e92082a7afcc511c6a3ebc13e40f9918a03e2555c65d15561c5a5b4c1b71b1d1b965b48bfb0dc93d6632a916a9eaf43cc0e646f78dee1a8a73dcdb505691eb69bd87ad0c092cbe39086e68893016471544459cf639b2219c44508910a060608433165d02fe05f8b2f0bf60a027a9cfa91a220fa47d94401880240a26c5cd8b21013b7e202943c9ca73b7c72982871ec13d4690787bf0aad3bee77d82871d153d3e2db84fa8a4b0a5464c44338a4a10ca5ccc5891731316605f813906ce31627a6c13906ce0c9263cc7bf18f133ee1578cfa9e9302fc1b39273225d3d0e09c8f4285a33fec1684e0187d23802667c28305223bc264acc9505c60bf46674e2b9c563d16019922a9e870b549108bfe9e77164c2cd869b0be934ae15d8d2a9afb147485948bb9afa22c417e88ba9afb35f498d47338b561cca695d083110d2a3e5478d2b15453ca67e68fcf0daa3e1a168c2d10b41269621e921485d30ba471f89a51cbd050e104814315c935669b0895e95a308345684bbf9ab22efa0acd11f02b127c637d856c92ab41341978b6a923f190c2fa465b8cb62eba1a1c34312aa27c248bc91f122e244a710c2871dc535566aa93dc996302041358fdb031927a665889e89aa3113463f4cf199e20a2414a8ed90d823bc2678ccf10d82352e6a88d8e99e3352c1458d6697eb428467b49e997ea360a4eac03718cd) (q (ReplayFast.packedGroup 6 0x487c70a43e5806e01d44cc403783e60c3c01b8437077237fc705844f0bf10ee62da8051080a0ee201bc30f03e600dc8008dfe806f3e5480a830f006e0f941f98e00806f0c3c0f983111f2a16d418185f905b6405469385ab018a27543ed87fd0fb21cb4278833f191e37647018e0b021a0894326860121ba372c198929b209218647058c8f021a16ac06289d50fb61ff401b84a91e5e406a300c631095117e682b8d2487cb0f9464645e98b4a19d487788628acf18ac37d8b6b111915669328b6b0c5514de2fe90c525a1123e0868df286630e642b342c3a13a37b20f9c311061e349c18182db03e60cc46ea8fcd213a371c6f6930520ae3fac2da8c89198a346c009845b091e09fc13e8359053a37cc22d864d072e08942d2810d07e6424461387d90f720b0c12385870c02404a247cd1b0b26178415d8df3207a04344964331861e0a5484e833120ae3472198c29506220c3c6938303066219342474331861e0a541818331091f415c68b4331a0ae3fac009830f052a07cc7e68d13091e0c4469386d50b4a0b6c33a8331109a17143f08d1f25fe3e54691448f852a0c3c982905718cd0cc611283970b4a19d4424884d0b0e49dc3f08603000a212a0f9c30f0393415c4a0828b052a345207accdd051632fa076cc8f199a34443608cf6812b0cc4698400997e603d482b80f502c608644f8812101ee03b4891809508fa0adc07a81c9213a0e4c1aa830306de35540f98009091e12544fd89bb14461f3c52e449588d6421446485011e75123e15d85592539002615b839301ea42742dc8d5500120aec37389750a6e1ab45fd851b1b32286c51b8959147226cc50781951c9618d444741c9988e40b40909123060603dc3d740f5812a0e4c15b821901ea293484281c9091e1d6c5f98501155a4abc2f485930b3612549c98716892b1a6c5b78a04891f293407a8bf300460e4c15b82190929072652680f500460e4c15b8219057607248a1848f144e12564f8849516de17e40098021016e2c622fcc27d1eae45dc3734495a10a140415b821905763ba45cf87bf0d7a09f42c98e350bf2314a247c48f2211072652691c301ea09b404a802307260adc10c875b0f620d5424a81c901b2073c08c85e9016e082c4628f5e892b0aec3d9903301ea293410c82b707260254842875b0df61aa424a8a17092228ec1c389b28f6703d41368a4d04320adc1c98095210a470c3ad87b106aa002437d88c10a9a294c3548e4b0e361ecc50b8387135a26e44df89b1071e4554358868b0f6d1ece30384959ef6399c51e849508ea30647b98f6d07f228aa3d8d1c30a620adc15d8a0b220e44e45068a0313e6280438d9155118215343d88a07135e4dc23adc2db0eb61a04288475b85761d6c07b82b11eae1c5c19783568eb73d247a141c99dba2d2207aca4d0226042c15b856d023a31045f9895b2386119421b87b311be1d6c460821922d2046483280c501ea26fc53181c914ad03d65f990850a0207cc07a8a4892b707cc3ad89bd14651d6e0f982bb12c21d6c52f48df94c2368c417c82f05223882417ce2f051639623d9c3e3188228946608a61276114de5f1909d072625d43df86e7056e2fec82b8d990a3627d450d941511bd07ce29b81f3148e153c52041f38a6e0adc4fb838f0576290c725895b067e181c38d889f03e60e0c1be8a03143a0d548db8b11148a284435682bf233d07ce15d8a430c0e14dc15b8e4b13ee025410c8eeb04de2874907819f147e076c29881f28a6f0adc4fb838f0576290c725895b012a26d43d98a17148e239c303871b1dd637e41378149143a280c9078355147e291450885370d621a2c85247b3856e27dc4ad8095105e287c7758df904de05243d94a1f8576290c10c8609148245a4518482f86f60e043d9ca1d14061efc18390e2839308341c3871b03911d6e07a8393057629543ad813f1c2d1d6e15d91c114b103d607a86a98576293a07ac0f50d1213dc42b833f0d5103d63d981690d12158c15b82bb149e27e4725871d071e03d48aa882f04de1ab450f91b706ea26dc0c8820d0eb526f624886091449156615b82bb0ab2483c5ae849113792d764d989f514761f3c50d4a6180aa01648958806944b3b1c74449fd96ba36f40178ca0937b27f44de8a610f9e289256ac525218e2b548bf50c78522425e1498c728a4b31a42928ca6a057034c0e58e57918e305a152c167048603bc04086850e9e1d2c3e0877706521bf41524793868e090c13446f78d322182377c6ef0ded16a62d48801109240aa3c8c05b07de0f1a01cc039181a1e4472b8792a057182c5174fd9825219349424edb82560bfc909902a9aaf01c48b643d38b360f4a5ffc5f7212d1c560198714931b11344c648a9803e22a250cc59f14310da63828368961b081458647139eae44ea0f3c71317fd01a603481e68347068c86b46bf93e21afa021c403008532d6011871f1fb10176601805c8d2f232434b4627845a189a60dc4f1218d005e00b8eda8a43148469a422b845632d247dc21311f50f4e2cf83d29153004460d434d869a22a250cc595143131ae22b8c6a86d31c3c1b44337866e355a7ebc6230e4a1214245945903fe04042bc8bb712f2135490f4e2b8b4e3f5c71550bb8c4641da808c5a1084a376a381c38d0e321a2c3814fbd979a09f277dc50b0f0934e669c8b3e9bcf) (ReplayFast.packedGroup 6 0x415c0dd8d5c806b0c0c1888d69006e00bc01385a5075e1f8c3b382db006a06047ed887527fa048c055836320ae35721b1c303006e00bc01a82db062235a401385a51fb6060471593fd075e1f8c3b38875024602ac0ddc10d1e1d02ae2628303062235a401b802705b61b540db84110c8a415c85b8d64806b158418183111ad200dc017802705b60cfc05580350daa06dc878868903760c0c82b8d6283771b5420886490b4a0ebc3ef8837044e18d4319929f20ae2dfa01ac0ab0ac20c0c1888d69006e00bc01385a5075e1f7c41b87d90e5a0b6c19f8bdd1e16016c01a8f11145e420426586d10d9a4a7c2df8f0f08f20f1a01ac303062200dc01383a700ba4c1416d9057006a357478a8f0f0fe20a347868ed7029b145c93240ab898a00dc017802706060c446b482db029a3c4c18183111ad200dc01385a505b643ec091802f075e1f8c3b3902100ba415c7888d69015642dc25e8505229219520a6c5a521f6049c0a683af0fc61d9c81087d30daa43c420884cf0c92203c3e5828b06ca0e22055c0ab0daa0a5420890b31ac902ae6ae845b13a5009e18183111ad201749828037061e0b6c19f8f17199a2f9c5f4802f01563cb41dc8f951e42365479285ab075e016c3ec87e30e5a1d9c1b183c9098a3fac00a80491ace06ec9368f2b004e1bac79881df0dae11644eb4027804e42dc32d865486c716042e185bf2782104438c86cf253d02ae181805d01560ef479040ab86060c446b485ab006e4c141818ccd05b63f6c82b81ba80a3014402e8ff280af13141ce40258d82080410687b91f9e06545eb8129044a00ec1cb8875004a0d8c30c805701561caa012c0250f990dfe0ca91d1226e0dfc43780a700ae07e2207c50d09810f860c0802f1fb1089e3c78c3682971f7c41b87e30ece1f643dc81b71b4e17e46b140d18daa193433a88490f720dec7e740778ece1d240a5800f00ee03420ddcf17036e359a060c2951abd00d60dc81bb006a35ec6c28d831702357202ec05d0b6a17342f285b520aa01741fd846b08e20c447ca840f018230ec1f185cd0b6a4c1401b8303044e0ae4089823b0df6004424081af160a109420f83e08903129c0c08ee71b020a347c4440f80ba0fec18880c11f2a16d4982803706060b6c11382b920aa11ac37d83fb08d611c48428c3b07c6173421b840f1ad2146c09481b7090236aa207c3e30a2a4f7c2128b05035e33c201ac035081d146e6b48129170e3ea41cfc2951b21030602e85cd0b6a178202ec5b520aa42742da830300ba146c1cf83e328aa48cc2f2869f279a1c94238846b0a7e2ec406086c8881f00bc01d8c74873f15bc2ae822706220c0c2da805d0a360aec117833f0c064f34238846b0a6214fc207839f1456249c5738adf224220743cf826b010226021cfc4f105760c0c117833f0a0219ac1aa82b902261bec106836f073e1ab4658893d127e24d448e887112291ab60b48ab0873f24445298a1313f228841cf4603835e11c4235850b1876176c2ab84250a0915be2ae805d0a361a7c8b3847108d615bc982803706060c44187835505723c1437d8fa30c051a7e2ae8227061e0c4418185b500ba146c2858c3b0bb61414238846b084a1aa42ab4425884a28642d0455d861e00dc982805d0a361034354855d210a274415d8a2d277624a467381b718f9146e2da85e10b964c14235823b00261a7c15b821921060e4c28d88b48d5308540ec469f87260af45d891b10a3518660b2885f269d12066c884811901131e6378295199912566b48ced1ede3e2c094848183020eaa1d0c5a50b563db2060c56706dd017602e80c108d5017610285b500ba16542cd8fe50916188c2f0405d8b6a08141138f9b08d63f9424183110b6a11c428e851b0b2617941f186310e8617ac9479305224610dc01b8303061e0b6c1aa8727090208ec24a802b203206bc6aa86030442131c67884a7139a01748698bc107421b042e28f0a898f35a40948b87098e2732301cc3519e23a7c1458ed48c0336240db8f66812f015404b45f98b5604a4326924c89e704740b044c993e2025a263cef305163ea2253cced19ba1b04665448186aa0ae474a44118e6610421f2cdab1f2a365a0f9cc5520a900de18781f3094e380c2da83e521be372c02f85e50b7a00dc70884811bfe0f9c1888d270b56382c2fc87a50fb21cb41e484c509e512061f28480894f0f94225c5b521fd0f9618781f3006e0f942258e031c16010c64782bb210a415c692810d1271112e1f181f3061e0c0c6ec80371c220c4469382db0896383c26387eb1012372c19090e488970efc18883e518760f8c0f9830f175a2eac6fc83031bb200dc7088d27045e129c6ff85ab0c0201d41aa90c1210a372c70584c9075210dc21c844b1c0e480470a44c98b56193411282db067e1f643ef872d066220dc94d904923b23bfc23c84c90d3e1abc4168a4d0f3a09aa300c0370819129e1f185b500a2475c6478ebd1c1618c42538e1528de1802253c3bd2076117c6928e07021a02a423a857f0ff6129a300c6d716850f961f1830f03e60c0c6ec80371c2216d41888d2705b6195486e84830bc2372c2de85cd1c060f9464791d71bfe382c2d587eb1c1e18041d487a50872112c6928e07240e3852300c3e31bb21fac707805f1a4e19346fc87d90fbe1cb441b92a7079219d470384c50dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35241f990910fb24fd41f240a58622415c044c00100fb0a2c14a8d5a804b01f4012800100ba0c441de9057073d01f6012805d06220ef47d44025806e00d4013812906220b6c1d380251fa206041fa83ab20ae141a012c035062200941fa83f31f8900962d38035006e009c09482db004a060486a40258622000482b82951b55000618880011f1e01447b7805d260a00dc18182db004a415c6c2845b092a3e547ba8f85051a1fc477685591ef90096188800100a23dbc01a930516aa0fd47ca8f8a80034c140288001183e000416d8037004e00d405580510742030401283bf014a3d9a000c2db006e01740138035015601441d080c1004a000418185590d75000616d8037004e00d40558051074203040128001005e04a411282e11eca0e6c05480770fee495c03e8f6308ea3d9a03ec05105b600dc013803501560e8406080251eca04a4000802f044a0b841cd80a900ee1fdc92b864d0bde1e1c30d884f17de0efc7ca8f690cea4764880923d0d9a1a7438180590f1100060558051018a27a402882db006e0174013803501560e8406080250c9a00bc09482250606000403e81811ed219d44248f951ec60e6402d828d0e563b8c05485591ec901f601b805107420b6c01a802f00023f64013400180a20b6c01b8027006a02ac1d080c1004a031430082db006e009c01a80ab00a20e84060802500fa00bc094810d029e21e43b083210e7a0004044824500aa21ec757407d806e01441d082db004e01f442491d90ff6017401a80ab018200940c08f6902f21b3436886cb03723dac0d881b5035e3e547b18f67021a029c5f98924814f3da45f68bef0ab614042528af908f611e49e5407d80ba2c0401b80270f722f5c345805105b600d405583a1018200940c08f690d9a1b445f68bef0c9a089419f8f9510e64a7c7b185ed06610096326802f0252116c43185e9106a05443ec87df0da21ee441b8bd71f9e476403e88e7004901f61cb807d28b6029c5a640c180a202ac01a8027006e0b6c0628f6d10523db41cb8c0118060e84326802f025227a47c19025106a05441f987d902fa05e49e084110f721c641bf8fce815702ac82b8d828157017405580c1077a00d40139305006e3d9c10083f5183e3e547bf40c191ce00d4013805d260a00dc16d81811efe0ee47ca8f67183e0092055c8e7006a009c02e803705b603b40c080e901820ee405540ed81da0ef405540ed87e60802074d0571b0103061f980258c9a00bc2088bd927821b4436687d90fc61d9c01240aba0ae35ea052c03500ba0f8c1fb82231ed23e547b14035806e009c094805d260a0c0c18882db067e02ac11180ed006a33b45b28b6307423374074826d014a31cc29b80c119c206bc2218150814b00ec1cb864d0252116c2f48863106a054436886cd0fb21f7c10681b10f7220dc5eb8fcf23b2059c8a5868b0f9a1f443e587c103f220cc19480a50bda092a074d30500ba02ac111803519ba03b41888ced006e00ec16d80270c9a2db41cb83a116c62d940948225067e32f42f880e9204a20d40a887d90fbe08343dc8587106e2f5c7e7867502ce0d7c1ae86d101ea0a340e240f58d1a1de43ba87c1105a170419440e981da00d4982805d0156088c58f4035a60a0c4401b805d004e02ac076803501d2088c16d864d0daa03d41458eff109a1f84812844d198500d60769305062206ec82b8034837703b401382db0c9a169436a81bb109219d20ddc0ed00ba02ac1118027260a00dc3dc8fcf06b207cc0dd86d506f62df2076c05d0156088c0139305006e0c446888ceb19ee03b4663822716fa207c36b875f0ec6343c3dc88010fbe3f3c812835903e610cc932814d0a1a07a468540ed86224c14688803700ba02ac1118cf7004e193467582db06b63f3c3dd87b90eca212440f83871dfd02ae013805d260a00dc18883e30156344467580ed198e0d6c7e787bb0fc22f641de8cf681db4c140558ceb07c6017401b830306220c3c11383bd01d9089e0d781b7018231fa055c05d077a0c4498280ab19da009c32683e300ba00dc181830f05b60cfc66e84a71fbe00ec5ec820116da052c0d787d9041a33a436586d10f722f5c9a584f1160d02ae1f1802700ba4c1401b82db0156193436a814b20ae0ef40ddc29518e9052e01d8410815700dc013805d260a0c4401a9231015606bc06080e985163322060c04901d102ae67c85a707c604a416d90fa806b0a546404027a60a0c0c0138ccb20ae131a013c05d0606009c1f18223006a0fcc1fb83ed1e3e3e5478d40358606009c02e83e3044600d478e8f2707d23e54791403587ea3c72013c05d077a00d401383031e12415c0604035806e00bc18183111ad2009c2d285b5260a0b6c19f83af0fbe205c01a80ab02963e54789818109f9052e5ee8bdf005e16941d787d90e5a0e9c785805b20920f148f08ea10c3616042e193c108221b4436690df253e13c420640ab806e0c0c1888d69005e009c2d283af0fb200d439682db0daa10442c080ab23c20a5482b8d6081570b6c01b8303062235a401386d5005e16941d787df106e16d47ca85cd029500d618183111ad200dc01780270b4a0ebc3ef88370b6a0b6c01a8f950b9a02ac36a814b8bc218c41138f271fb60c0c1888d69006e009c2d283af05b6415c0a540ab806a3e541818037004e0b6c78981811c56) (ReplayFast.packedGroup 6 0x1da43b8881910ba0d8c538862305be50c438c8c3b15010d8e13491c300622454249847514da4d948b3853f150227048908a7886bf23cc85f435d831609a49b68a7a84d7259c53f835313f109a601882bc831729fc535896709f200c448a808306ba29c4078849705861d3c3b688110f3e215c44183c114d229dc4fc8353031609ac13486a7060209042ce8a6486bb29ec84a835d14fa00c404f8a6b13f200c448a8085004a51545e78c4086bb00c4817435b842641b456e81b5027200a2018c9f100620adc4fc835b06ba423c11b847c86bb0d6c15b8a6504620aec53e913d1502153c53d403186b60adc5328113138205240ae838100610d6e1ad8113056e0d7427c84f714d629dc53d872906510d7615b8a7b056e0aec53e835d0c0e1824540936514d90d763948eb72386421439482b713f20d4c15d8a7d0e3a0d5480a8a690d162c2474d82bf0c1e185453880fd2822122c24484b10c0a118c37f81b50ba2419a1adc2b714fd0ca628091c0844716cc95e91d726ca0ca422f86e10dc62ec46d6835b0cf2376c15d837104450cc66a18d288447044c526822312710ca62d9832907f64af4198435b8c820d6a198c46d25e60cc21adcf590e3e41da198c5670ad90ca695e85b328aa17942f385910c42172c1a28ba90ada18ac236431d840a35f4969859b1f350c668ad90c3090a41bc4bc431185524eaa187c1cb20da07445af4303a4664902173c9e1215a2cda172d08f00020e52170d221176d0b2e968846e858708448a2427784ee4542158c17f00bd0a3e17282e71a4d092e3868cee844f221c15d82ca8447020456a4201860a04d40f3839104460e4c1004223865a3d245e690eb05520344321848284033f7462586410ca907e60a4805e83e719e433d85a08393199c3df41c3835e05740e1944f0d02349a0e1c98702922a320ddcd4111d506e64c68fb708823f1a0dac31d00020c620d8c001222905e68d886fb2141019631191b10d85017e02f8ded0b6605e4632805f1bda05e46f981b11be201942d98031081210141fd8c891bde11d408281b508ca06e4a3790dc837324cc5208081132106d602f8ded036201946f98df91be210f42048c89020a0fec6f78475006228c44958081130906c602f8ded02f202c62d98fd2815f268451a406580be37b40bc804b0062019423080b080cb017c6f691d700ca3a940bc8df3009637e40188df1087a06c41f1840507f637bc057847526320284850942f148106c602f8ded287a05e668d8df900ca0a4c6dc40658586017e6fc81791912017c03292631b9e0a349568d1a80bf05e464493051b8e06e46f785c500be06c46dc81b50fb21cb41e484c51be64a9c6f881bb02f2405464441bb9bee2e146fa84bf1bf20a1c2b38dce836b00f40da8df8837305e464480311e3106c60bc8c8902fb0f8c79a417982fa05e46dc8df903623f340e441b5a12237ca0d8c1791b72371c01281b104c237720d8cdc700b205e46dc8df920ae346c247904682f337e40d881b502f106c60d8807512ed06d60da81b11bee08bc03a80311bf20af415482a705560e441c98ea50526346c0dc82db208106e6117802303ca06e42889040837316c487b865309063f520dac1b11bee0fd411780751bf219043218df312ee11341438dcf036e371c7528fe3245a346c16d81b50f8e2dda0dac0b70e2e0ae47ab41b1845e01d46fc8df307e606c43208643036a098c7528ddd02f206de93182a70036095c78041b58c86190462d8df9245a0a4c16d82871a36373c05b90771a4e4df461d9073186106c66fc8c5b03620a1c6e785a700620af47fc829d1b8e1ce46f783ff0bcd06c61178075006237e475282bd054e05e20bec3f31be5022e2d985cd07f6178a018cdf9006210dc6f98455089a346c8f98dec806337cc0858bf313e232241f1817d1b7200c46f68fb51b8e06dc0da4031836a2fcc4f88c8902fa36e401883e3021610141fd8df71bde016c0dc8dc71d4a1714045873b0e5a1e4495381b0837305f40da8db9036f0aec6fc843b02f106d66fc817d1b720a4c68d417d97e627c464483e3021637e484e8ded20ae346c1468dcf1f9a371c02c817d208d06c62398a6f1be105f613080251bb905e61438dce82e305c40bc8e6905263e3a0bcc28f052a3a5a0b8cd3d1b5e0a446c2407d80fa3c0c1448dae81eb1bbc36e40ed9a722bf2074c001046d03461588f00807316b418080388183134c0e140aba4224782053c5cf02e10296032808993e2436203bc07705220a0c6e940779b820a2c6d9405d905e4fa201bc001047900d65728486805f0e445e340278002400a012c163000301741de802500ee000401b8035005e009c094822500ba0c0c18782db20ae2da46c780890ab23f347cb8ec1073602a402c923c81133bc414490571a95009600080250b6a01dc16d8037004e00d4017808907d20fcc1f185e50b9a3eb2044c5ab249d01de0008025004e00dc01a86d50b4a00bc16d80d106d901461cb805b07d243b2012c0010622014482b8daf004a0a24781402580a20c4402e802507723ea41cb8f951f664c147a980370002415c6d781b7006a00bc0138129044a0c0c16d85591f7e22c40548fcd00ee3f2c76a87ef254d014682b8051060601742ac831101110146028802509e2000401b8035005e0c4482b80a51f9a0e7c14a8da71b3a)) (q (ReplayFast.packedGroup 6 0xfae1e681070c5a2e421f2c71f20c50f2615c86fa850b08341a8935e829b45f40a641a981de090c34787c50f861d4c3d087b5021e0994142829e81eb1c6c0d4885701ea1a8c43686fd27ad06a638d883f10d606a21e2d30512ed0f0e03080631df10efe489895f1482297452c93610ad50ef682d8112877307445cd43b18046187c85843af875e31ec1f58c76875f0fdc1f78d92875731fc634829118e50ea67d28ad28743008c211439f8b36197a0f4c50d03d10e662908d350df22fdc26a8522871306e4223437f93562a2a1b6c5ab07610d9605b91aa847b3a2c11e8fa086c7201c74c430d982e44c2141c2a904f105962d88164849b13c467a4165a5e6263a0afc11911f5000e001929e82b7000c0b2414d80061e0a096c0030eb102760018832812f000c416406b95c22bf424e893880cf079428840058b62194c2d040038006224c03583ff19560532001c09700ce22bc002800307ea06040ad406780d6019c82183988007000c44a88b3000a0e640a685610b6e012c0af83e307fa22bc0c084fd10261f947e98ff5086e227c04e889c800b22dc002806b077a0532035c0031129001600288b70732011c035812d03a24912035c399004604dc0238003016600a40358894825b0e640a68657217a04b41268203016a21f2126c399029a195c85e90570006082c0b984e111aa2ed45e9828317e104b609b8047248a008c0e581d12146236c0b9820a800b22dc12683f5012e3bf43ec88011fea05342d88005030a0e6402380030ac6157c2b080231132225445284af095a04b42e68313001a161432288f9161a10742d092a128862272126c8af061a000c44a840304990c364f888ae849b22bc00191a500ce2252002c399008e000c00283e307ea225490588ae800b025c01e80051131056e2b092811df900162b0800509f9025e1d08398800b157c2b08813102e20043ef84ad0afa0eba001c003086e0c340ad83990ac615844598893113e169c1f38005007e27c41d487d90e5a025c1e24003913e0014186815b1166224c1f38003113a09341cc400586c60c340ad8005029a22cc4498899115e169c001865706ca227439687d910864bf422b88b724a222b21b1c30d02b60d8c60983ef16cd0d8e18683e907ce2dc2001c5630ac2169c221836300063fd41e287d926890c360a685b106da22bc1f287e90fea0c340ad88b3073227c444f836307110db6186837f029a001444c815b11660efc1cc855f00660fa41b2872d0fb247ec44f85a715de0eb444e8457017222b437086e30a2e2eec5768fd7085d0c360ad88b306da22bc01983e906ca1cb43ec830c86db0f943f487f5029a001444c815b11660e641b691fb116e1b2c44f83b906c622b4231889c86ff102c1bf4389957e22721bfc3e3029a001444c865702b622cc1cc88af00660d9439691fb0fb20c3444f85a715de0eb444e8457017222b428b839f243d0c3621b83ad0b4e227a0adc15b02bf05342db8c650731056e1f184090732012c0a685b7115e0e247f68fd30fd2227c21b83ab1139001600288b302b620143fa814d073247fc45685b70ac63f4c44f92931139056e2af8561180e04b425781230732053445b804702be0c3447c40058ac6157c2b0815b07ce0dfc25784ad000a0f221bfc5630ac2200c3f3872f0fbe0f0c1e2857b258d0db61cc840b13e2208a0adc15b0fb21cb44008c0706d9056e0a6855f0ac21044603812d095e12b400281230afa19141d783e307d2224c0ad8b5b16c20c348b5415b916e0e6401f814d12f631140ad436d91260dfc1cc814d06da102c97b89f110462e5a208c8030e5e0d9444988af10061cbc1f2c37f029a4bdc45543c9801615f457583c4878f135438b4399873222821e0d24320f50ef645983fb1e9d04b6328812d09690ee62af803b0b4e115ca0c43ab8fea02721cfc4d50dc625e21c4c5630ac248fa0a6c14d11660e7c1cc909f114105361cf8897113e16941cc88a10abe0eac451803d077222640a683b10fb23fd41b1889d08c60e220a6c3b9113210dc221889d029a0a1c47f43b9807a2ef442d85a905fa239a1d5c39920ae22821cfc897113e0e6445088ad073e22cc22b8b79104a1f7c5ed83a1a0ae228a1cfc399114222b444f88970b66012c3f28fd3086e105c44e4399913e0a54473439582662be21c4c51715f50dfe2b1856126910db645783658ac6158402d83e907890d8e221809c86bb51549198023248216c48b5942506890cee80a9084824304841a98972824310544c540a793e2048405393cf22460d040eec1dd0d510486053821305760cfc15b89770242420c9e7912301ee44fc19d920309061c1c1bb88310862366420340a78046084c19f811901b2034c4bb80a706ba231c99d88f513fe30b438380290aee01cc1ff850886bb415c053905f067e037415d93ff1d6e0adc1a4870509064abc755837d236e182c3038ac0814f0cfc06980d901ba046410982bb1fd6173c619819f128a029c833831e814f0aec19f8eb7056e1c1c32a912f014d09ae054843f0afd09a60cf81da831700c448a818b0422259a0c5c18b12cd01961ff840500ca102c04c418b84d629fc018891506ba29dc53d89f90102062c994876f0ea209a4540854f20f22702134c031122a27e443b8a7e831709a40c58a7b06ba29dc1358a7f00622454040875d2652) (ReplayFast.packedGroup 6 0x158e864897681270104264809318c515865c48cb283eb29744fd81f514450f1e84983c68abf08344cb455d87fe3eaa2a6cc751aa2417229fc539166506ee0dd8f9a858f27c49668639079a0b1c9ac45078042004c10c89f11631138698284b5a13a026471d8fea887330e46ba8f7b08723db214bc297149910966c690530b2d0e6688b8c2d088222121a5c353069628ec51b89f5141e20341648a1a861f1c8c372422d860a04d40f3822c83fb10947c24137810209aa01ac53f008e07f4420802303ae072c0e88399026e476c189830f01a6035c05c8bb9169e138401a8b0b0f5a13bc9dd943f1caa3412187c0470732476c18981370a7e07f401181cb03a20c3c46684ef0bcd0e6629f85e7096a15340e881cb0f5a0d5418980010a7e011c0fe8841004613bc1878b5f0166035c05c80b70a0e18fc1cc454d83a2072c3d6831303fa008c0698bf3061e13ba25ac1d1008e2f0c08c81fd10820d5c12681d1008e2f0c82b850f0a7e4adc01181d70a9a456c25a8e768a9b1a0446b8a968a7f0aec82b8047256e07f442081cb03a20ae461f8ba50a7d14de9dd878c8a6b4f7c3c644ef805210320fec1fd03ae313a1cccb0b093907f602381d7073207f401188c5016e05cc86c85291fe214fa1ccc5290a16072c60b802303a2082c02384ef026e03fc0eb82bd0726176c32085dd073113be02381cb182e4adc0e88bb9041614a47f880230a6a13bc3868373050614dc0aa88cd0a7f044c62089390102293229bc5350f8e13ba29ac5290a5b0ffc285452983ae470a176cc110c750a3e14782ed00bd149e2da8025213a40d2292c0df01fd0ace4ce82b28a47119480e43a18c460e82068c0bb01a1092e382824a89af05cc46c41b99bce06e204ac2030129132e38684d68337080c0cd41fd83fa132a263c205098d0a062fa82808a43047481b43cf8b120f3a1e9c69107a5129600984a4850702ec14144158b9a105228dc025078914363208bfe897b081425e43b9803a22a219ec31506260574340854f0a0a1f1c0b2835702ea0cf4391906323aa46f43808b9900d20ee42b64509a36e067c330836e8a0f351c5e142c584420b12281c023202113f63918c78845b08b45df44f78a8e140a07cc01101f1139e59e8534868b16c41a244d78e0e34ca0cdc19d0335132e1048b7a898f07ec7a642d180460b421e7c595079d130626b8c5e897b07ec62c44b5855a0af220fc41f020912be8b081b4895b2e8426444a78e461efc8b786e68147089c3a280a288ff077c23f43ab816e4eb2149c3ab0a4a0a4c93744a5804202dc41d449d944a38cc1489170892f0be417b8dc0892b025c41e44938bb6429a247c641000912264f89082840f081c7e1447f88fe274a170c2e10981121e77b8afc890b037c0294481842e15340ed435f80460d7a05fcbcd017e1eba23ece090ad911ee7d384870cae19640a1447988423e9a214c3010da62a721e1c3c309910f6e23c92fe866f10148fb91131fce4d9428541e189a6078483e938123ea0f6c214833688f31f8c3a0871488831734220446f93e2433200fc011003e00749d08b1888b708bc82f826308b633ac1178c41052610ec639445b84c633ac117905f067e0aec620829324c631cc22cc7f92519115e60e8e5e888f0f741538dd0888716d486e444187fe4cd2219d1d71b8510269b1815d00bd022e15d808a877f46f4282406785b6019c37841a59d0e3e0209cc499163500a6014943d080a16cc811811b23e2037406a84371fa60aec20483fb07c6012c82b8faf023e0464011831f036a3e4482281390062120c32a8443053a4abc85b93df034a0b9c5924029a87a10142d99023077e4b5401443bf8b6647c47e98023287a10141fd804b23420efc9d680b71aa6139c95486ab03690efe06b86651816166c8da8663219606d2014d0570b6647c47c89023004610cca1e8409080a0fec025844101ae4f7c10a88d300520efc47e8446877f08549ef8977018a0c140e5806d077e0ae461f878c877f4f7c2a08cd5077d111e4bb9057036a30bc3c6830500460dc403988f7119d110682b85b323e23e448118fd3004650f420483fb009611040d282e701421bb2220d245087d06962208529034a173c5f0444389061992220c52d0a4e07dc21fc4bf036910cea1e83fb0b6602c4217c62911d21782212cf830da63e021f9c375281909ae42c90e90f25061e6908dfd08b6382a086cde5021a377c0c38d1923ae3b7c4bb41879bd21094086909d1bbd04366f4844d085e321c1f985a710861f64396810d0c620e9c0c38db71fd6415c2da83c50022346420e828d1bc23734135926302f2378c6e28e09209230242628504885f0434226863113e205f498282bd1b6e4c043ec872d1fea10bc68c803f013637848d884331bc64a9c23a8dc5134a0a9c6e644338c622afc05c84632356470c4c78607164d10be9828424821b043468c8de920ae36dc0c3c2911bb904360868dcd051a37a2086c42f0866321c08683f3089e0e9c2da8fcd12ee08e46e28099083a37840bc85a31bc618ac94781ab0d8e061c69385ab202510ce982842f9bd210961498db684d308541344423825a4a8a20ec5cd1185105e20b82ef1791105e64b92ed190510561ff85de837b06f44e944119f8e1b547e443fd857617742d98e7a87eb25dc202809887df073c06c80d31cad))) (q (q (ReplayFast.packedGroup 6 0x10d48378fe68157114c0de4005800a444c2e4859928aa165475c91c30a1600161ff8023048a040410782110156156c2aa86e10dc6145c19c8bb1000a07cc3118f588157040405592431fce008c194857a81570ffc0dc8023020216c4108831d041e0914043840b080a0f8c37086e325b6059410a898f004a0acc2bd833d0c4616b40ec865305b6141491b86a5098a0d3424e8c4100ba0d8c22682551c863a3473c81290ca21714055425584be1dea108c3ff041e091401185b11f4e195c1c5420f8202083c2bd8101048a16c42738087037210146cc80e70dc21b8c5d88023039e059432083290bfe0ae461f420f87fe084410790711cd611f2108c1010af606e420583ff01ce11f42dc82b90969083e080857b0bb6008c2a4820e811b13d4046410182023eec2ed821102030d7c12281b9010e10142d8872320ce4e3c08081ef0b960e2483780b912f1091628091c30af6190416f424199e605fc6fe41b98576021c1ff84050b624e3c241857b0e8a07bc83581b9056e16ec82b8e71255e333a080c72300460ffc8338b0b079e040418c42338bb60846011820fa4860ca20e3d15b10c106ce15c877e833308440d941959f9a35520c6d22d03130a4485c4147880a18c432086430bb600142f585b9028e059e73682911ecd051e2d3833d08160f8c4fe83ad0fba20e40cc86cb164104fe205840507c63d6c7cf8025067a3a2470593010fc61e5409f86410c8600947448f8305f648b424e81b720d104fe0128e890b6243748348f8305f62c72088cc970522334207ec3551fed03ce1c891690a15033e67f888917e9023e1aa84ae80ff0aec8fb8e7a80e30ae4133400f80e2278c0078a99068e266a007c07f168e2d14527800f1276266c43b8b31167e04fc842407f968a293c4cd8353077a2adc03f8b3f156e059c1c6800f149e24ec040807113c6083c9b2945f210a021c59c84f1161e065c223842301de062a03fc167071a003c5278b4506a624ec040807113c6083c59f9365010e3934a2f874f0e962ce43b68197031a4ca4096935b166203c40998b1680e32cfca14807f149e01c454c8231001e0af449d8087019a2d1c26d8383011e1eac3a987a90f3e021c007893b133643e404082650222090458783dd18a22cfa038c07100ff153c59f4071949e003c49d8087019a2d1c26d80711b060df45648bcb22a644944cd808118fd01c682b800f0ad2136c527893b00e2329c040899a80e3293c119800f246e136c16d82bd010e06bc49d88ed11de2cfc84a8b6f133600d455b808100e2323c6208b3910ce49941538d0b1a0232e40958413048a48f2007c00f00fe029c527407f801e27c42448b3f0e52470c842807f01fa0e64a08407f801e2cfc2a78b470e52445c59c86b117e62d1403c8b310d121c6484284f100620e3c58b861d0005003e007833f13c6122404393ff168e136c29c8387212a156c7c6400f967e123427882191336278c1068bf313e212240438031071e23b447791c30a0214c45988b4502d21a240e38a99149e007c06782852252062403f807b028e0954564826f032a0dec888814d0ef21dd407988110f92003c267913310160d842594255949e00c414e82c9212a2adc12a800104860cc41b1811904da3e1c9e3861d162d0a163b4876b0f7a1adc8888ac905924e6455b41c7968a470c2988489010e266c142876b0d6e071a246d03f167d12262449143167d122610c899b00622d1c59f94291182214484289e316720834358819717e614045988b4502d21a2438c86b5162e1224231855c836703bc0d943bd96de2cfa1cac58f077a349a1c2c32b02d50d2e01a815c80a304ac02843298c86123a0fcc38503f10b1e3e78a8285172b4463641a981a6036446282c6813f0e0c7c74087930e030c5698a33010e027c79a81a9125a01ac2508aff05724254133c025188216dc14941a981862fca04fc0c3013e2fcc496409f9466030c56980870216027c0d48d07052a338a0d4c0c30216027c5198ad3010e31ec6718d0705160a446618cad1941030e57e80859466021487c89870e52030c49682bb00620ca457f8b010c2e2be425b871d28623cbc0b4885d09b61dc42a7828513a5030e519808521f2261c0408211018642149b68b0109e22be40df86892252274c3b8854f10ba4ccc5814085951a261c519808503520aec15c892d03162bf42a78b6f13a60a9455341a98e46261c5198aff15fa2dbc58080c3154e1c7449680310652090c25b8872810b2a340428afd15fe136c4c38729018624b415b803106522c041a5861715f212dc79740c382162bfc4c38a3316022bd44be8394810b2a344c38a3305760ae4496818b0102084457e909526da0cfc1aa8af903522a9a041ce550106021c042890481072444041895c817702ec061848c80fb099c03e8d8485133b641448d668b6f515495745ad91e642ec37345a98b6232d486e45a185723fda2c8cc2d2355099e03e8266823b04741b2457f9aa625ac718404586761c2c7998afd13e201146cc857f1f82409c71284308aff2bf4022840b0a5607bc6cc89f10906058497d8ffd086115f613c856c881308541348035215d0f4601a90ce87030f44442434d80ee017a1a3c38108110a961a382a4837f02041c0834d029206fa273d25f09ce154a2bdc5b11d1e3eea2bbc035231d15be59692d10f19) (ReplayFast.packedGroup 6 0x5741ca413b84222b62096c49d255e2ab200dc01b00261322090c82101725082072c04b01c9038607083d9038a0384039800512ee01144f881610b6217842e685cb0bce10cc241938f07b20d140dc846681c30014321864101c2048415d8073025a25dc0b0813b104e46ac20186531c26008c24980610bfa146c2388d9b0db6229c807413b800a146c01186430c82194c096849301c201cc4bb812100c701842fe898280c30aec0b0846708d6410c03180610b21048609d80e10286366432186410ca60aec01185b1025a0014039897708063e9c6cd84930a36056c090817b1bd604fa090c191024213b20c8ca35130e0aec03a8ef5155224bc57b826b036505ee2bc81e303f647ec9a387fe82b7001428d813b01c2050c6cc812d00e625dc20191a1027e14ec15d8161080e0ae419a413f800a146c09d81430c86190432982bb004616c4096807312ee100c7d39085027d050e002851b0046190c3208653025a124c2fe813b0ad904fe89888151a9d04ee002807312ee0aec2b440e181c204b615d8073000a1e12075cf3512ed03862198073800a42140128073056e01cc15d848301d60014050c78d255e2cb2039c0eb027e0f8c0118073067e00142d8866701c20b6c1838313025a18c42ed83290bd604ec21b814306aa0ae40f9878d165a47fc61f80a106ca0644015817b1ab22944353885f142a257c4fd891301de056a0bdceb30ba633540bd81991d2239046df8c3702520e1c5c341998522097c686417b9c460a4476941658f1a478c59641438b36071c33e413b800a01cc0758142825b16c42f08fe7072636b424180eb000a1af42b740eb800a03ac340924303a903ae00290850b6204b4341800101d610dc03981bd09060aec37482b901ce15b455683c904f2361c0099472825b195c33c819b000a4212075c00501d6067424181d481d7190c09f85db00460ca4075819d060e083c1aa8b9d0c8200142d8824b06e607ec2bc82050406064416882bb16d60594039833f0276071427481ed07f614c481e80c502262934145818b071e24e407781990e9e1d2c3a6879f025a1adc0bd81c113924532107c02321c20ca20f9c3550b4103ae0f9859b0b2606740008165027e008c2d8848305720714075835f041e376c8f182231f39083e2cd859321a209120fcc95312fe26a43e7896883e7067400281d5a10a06f601185b1038a4f7c0f98679094617342e4906f183506760b2800522d61a0432b8571033709341ab4165800a402a0a1c0e7165904fe2d885e51fce16c42f28005027e3a8c00085c90b96050c1d485712775050ea2a856f1752179a09fc43723ee04fc2d885e50b9601cc2f384370576039c5d78d990dea07ba09fc5e71d460c1c00085b10bca17342e5859528aa008c0028f9b02f208140ff820906de15e47a3856e80e701cc070c5b11eb22e6434191770b3e0ca2039c07306ba03840399455062600040028575042a09a46da853681c3179c039c31300e6077c2bd8073062600043548bcb033a0ae42be407380e60c4c00285b101c201142f083b7009647fc0cd88ce81c3176c15d8073004600142d883290c8619042cd823311e6071c1f2886123e61c2c22e81cf03aa1034070907100de15fc61682a9112103861e688311d0101ce189814300e604fc01181c501ae15448ad90c308ce247c0b2407380460c4c18380050b620fec1d991d71ef206f42328fd301ae23f461781c50cf2456c89393570976038400e8073132a03ac2d441c58b623f9c92183290bc106f6189814386663f9c921906700460ca209fc023062616c40a1813f07f60ecc23d845f08c2077a0a1c31313e2100c8d882bd080645cc82590431db904fe01185b109ee001418983070002121420683cd076e188c2d886430ca606ec25d81428203094495a921681e744147238b2703f2241a002c101000a16c419b80f3037a0ffc09f91fb02f231840e284670aa2151465187fe838b0cdc07981bd000a040401185b1027e47ec1ff817918c202dc32b85fd21a2124c2e581b8827f06f41ff833701e6001409f857b08ce11c40a3c179185104fe0de85db004604fc2cd8328827f06f42ed863107fe0f8c19b80f304da40540808023000a13c42d88667092643442f58479207a119c06290570a6245ac33e86cb10c215442a580a106e200ac18883f5067e0e4428283bf09ba0ae41058191027e095461b826514e6051c353885d10a61df43a98777041e1a145688e0d038a0a8c8aa82910de629043d18aae84cb245c70e82911d5d095649c8a73028e1a9c42e885310aa1d4c3bb87a7041e1a1414c8e0d053e455412f8a40828f29444d38a83157a0a944f6413f867e008c0028437028e04fa0ded0150b620cdc81a9113000a03cca2a85e7004617249198eb9037a19fc655856708cd06f62e485cb17520b2a079c0f307fe040400285b104aa15ec8338fbb0b96119c23880b90379095607982550c82190c59080230bb60ca435c800504ca1bdc9b2850484cb405404c82b920b1095632086431642008c2ed832910c21ae42ff80050b72456c122c4630ad903ce07983028423241c1a991b2841f242c4e189bb0332254a079d015000a16c40799034837b008c0dc88f3175d06e69c78483057a46c40b2d06f0869040615d8415000a16c45f984050af6419c9c7848308e2119c2e5874501aa)) (q (ReplayFast.packedGroup 6 0x2d4458d402d805a3b7c697402da3f200147349005080a03148eb8c991cce00b422f8e6f1cca077c6bc86eb0da62fcc486402d800a39a473385a5200a017c2d9840523ae326401680c51cba016c1cd80a90bde39842f280bf07ae16f470d8e1f04421cd202dce671cba17bc697805b24ae11cc0608c251cbd016e02d8d2f1cba02a401687f30fea1cbc0b581291c7a12fc26284d31cb61014a1d801102da386c82483ed1cbd05b67338d2f24c60a34716405b80b2016c70d864f1cb505ae72e839b0e62088411285831c3638f432784bf1cb6131422b83ca822f0cac770406d80da045a090c2a704ae0622072c4370576048498a942080c312f40da4043844e00ee021819500760aec070849d034a02dc2128061074e0394014809508ca3e440b58a0c80c30ae40a18061008603840ca82bb0076069421286430c8212740db812d0df617aca2a83e302da10e42228e0505223f2c8348c2282db362c0a189fd0c620eb43f187dd0f2a20e40d8860d031a05b2030c03b093a010c8eb870b05721bec03041b19d123f2c8348ec4832b00ec556803b057612740ca87f906c906560d883fd01c2065404c83f512ee0c8c025901d1f2200a40b581c08363010c01d849d057611649314195807612745568095074e0aec0ca81b9013206cc14881171c9e209c94641958076127455682bb06ca209c79f416b82d607f20c2c34b0b2d05b674586d51cbd040601a8ee480872ab401dc0250572138201cc46b010d001e5568025032a07546a291e71a4235cc2da803900860c84003901518f604043c58d92800f010c99d8039000e35cc8f38d211a8a06c46b182f90b5600ec6d083db0d4231ec0f590031b3e05b416690b6808700e46b991e71a42351417c818518f6010c6c98d7f202a368435083e7047a43c20c2c039000e35cc8f38d210362358c2da826107b606146d08d9f0466364c2e683ff03c108ce2d583e91e8a485a0d8c2f9211906166b991e71a420be401c85ab000e4ff41f1823e820309841f48100800f001c55682331b4206c46b986a1030606146d341b1955a16d41198da11fe206c4690818118f508ce11991e7155908fe2258ae284673484556901518f605fc0128d72808301041e140078466001c80a8da0847b1b546d24233846640246d24233804a31ec6b9817f23ce34820c2c3151a41001e0ea8039046635cc0c181851a4231ec0038d3705ee02945f5823c800f08cc6b9818518f6060c690846f1a8a35cc01c80431b2635fc1f382f3000e0c246b14233847e31ec0c08d2104663fc469b423f804e2ab211ec17d0ef500e66c4823d1b4208fc69080390302475c63d4039848234dc11e8da1047e34840708da7012a36248eb83d718f60ebc01c4241a13a362211fcd89155a013c7f5423d9b1208cc8008d3684673ffc6d242239ade11d46b8421797f22bca108d03d06ed083e1c98391098107ce38384d51a69078e12e8cba83bb047c60b88c71a6107560708da683a7479c0da41c5955606d2081c0e11b15005e2968017238611040e640178412081410b90b5212a00d40e28131158a34fc0ee804d02060d5c2ea8016838b425401a8729042e0b940e282bd055215b20e2d095006a1ca4102821705ca0ae41ff84cb01a215b20e0c23f05ea28320ded3d902b9069624e83d1155905ae36c8410817f16cc86f4095812a050c0b580bf034a07cc18d41a5817e00dc0ae8035155905ae04a8143017e01cc8eb803720d242e40d2816b0daa06f4027928703a62a720ded1030d8a05720d2c0bf006e01cc0f1419d93e24a920c4c0b703a902fe8eb900512ed02560a1909d0286475c04a8143017e16cc15c84330ac102fe04a8143017e06940c48e8319423a240708e8b1cbe1b542cb85a50b660ae490185e1271e3a142e5819d02b639420d2c0e103c506260708e8909563a2c65081a51cbd02fe04a8143017e0624834415b87260e444b182a906aa3d2205fc5b30572437204ac0230286056c0de909d0382071404a840519aa02fc0ffc48303db0af413e92af0a0d02fe84e812d01c21014842909d0b2e17ec5d780bf03c700a455640bf8f8e130a04ac1c104ae0e441c98167012a02fa0ead14f1eae071e1c98716838b0714009943a838b515413e41c1a13a32cc2d9843321bd06f60a1909d093906e63a38f3683673dc47ad41a59b7a16944fe8e831db64a6492d81a51d0a148c69b419d9b7a0f8471f416b9d7e08f20b3c32b07220e4c0b5415ba3ae050e7cf8167028603840464143804a415c7cf8d89051a3bbc7e69305205103061fc80c0811b058c015d305004a110c2da905723ce3fac0da84830caa50242f080150b9600ac04682bd1d6e448c9e7870507e5023631382b505b207fc59d915c805716d42f085cb0b7a179c982802512ee3fac0158013083a502484e848323ce415c84a844321d609f413f8179056e2f2c3df90e7033a1504046855b08fd023627a907f053a0f8c241869702b63d540a1824f0f321cfc3f0808d108609020cec54119c6341c14a8c7a83370b9c37641999c5245020c8c27b0ad905ee155896282c3058469382fd1905058617d82ff1951056e4bb8cb30b6a10748d88feb002603840b191e7036a427482b82b5207a09fc16489630e461a5c7aa814304c2341c6718d09191a31ec92d8d0282873ac46a28ecd1b923b2492d8ece827f) (ReplayFast.packedGroup 6 0x26ec15b810f22563fdc02a804f015228241778417264236ea027c2b7009e42549ff82c90181015e05580a713e204648328437212a015c4dd810f1f5e27c44bb8bf307fe10cc1f18005212a042c693811f14120bbc20b84971b76387c9d8411f93e225dc002831e821f27c484a895f12ee00140a28149063e282202bc0ab014e10dc4f8897717e60ffc21983e3009e0aec65b800d1d56118c302805709060adc9578113011627c4085835302fe326c6488c9d1842097430385a3193d029e02789f1212a022c15d929d014e0adc9d093ff2256156c65b40aba12a022c15d80ab253a043c21d8982821f022c4f88eab17e610cc669844d018502ae08980db13e20464832811f12ee001484a8e39021a02ac0a493d9152d02ae4f8811920ca047c4bb8e39000a4254378831f138d025e15d808c80af015c13082631b61015e6428c82809f013c4f88977000a14c437580e3212a025c08781210576023404e8057009e27c44bb80050a621bac0719095012e043c09082bb240602ac2334121a12a25b2087c08b13e20aec83080a72539038e4f8897705763adc2f3870911c9025e4f88977000a025c15d808d0a7502b696885f708a1013e02790951499013e0278bf281472ff4233404f809e415c219853113e2028c23380ad281e1b7c4c140ad8a6210cc02780a308ce03744f8897707fe0464002909501564f4c3a292cf02d902ae15d848301aa14c44f88977000a10d41879095056e037415d80ad035602ac071810f06a62642087ca7515861acc59440e396560d4c4c940aba12a07e41a980ab16ad02b6011811f20ae27c460b913f11e2003475586d3069102ae4f682c71595028e0278057012f0aec2419057056e4abc4c14057a12a029c9ff85d6809f14c44f8829700ae10cc02781ef130e025c04e92ab0006238c15880aa813b27c489193cf0576086415b913f117e120c7de409793e20a5c89193cf0b1616d410c82b7227e3ef445f405793e214c414b90950116015c2d98471043234aa02bc9f112ee0aec84a808b171210749c680a308e242746bb404f886611c201ecf07259500e672483011e950036070800d19b6078c654400d9d5a0662005d0871a21000e0058003193203840e981628017000c64c830901c2000c64c90570016017c0068003193231cc6758ce319ba113467690250fb220042da823b004a146c0088039206a00ac1468cbd1f7233ac6718cdd19da113481287d91002000c64c8c73051a32f401e8c61251e07a4672402b804a16d411c84b5005500f628d802500ca023201cc5cd07fe477c1ef805719c900366758ce319ba11340018c9920ae00e2005c003213a3262001cce316c6013c66e803d0b5e33ac226812119a201cc676800b19d20db436987df050e20dc65e8b831996080402f830110d228bc33885850c8a191c3248ce518d6050431a86330006103c3eb400b845e0a4c298804f19ba338c675844d024233440398ced0b5e00f41cb822f16c603140c8846319c217bc64980b7229e038c4258caf0fb21f8c3f087b91fea20043b387950362017c1808c0d0252332c005800d02a2053c106809d02d20e7467281410cc607cc28c81c6801b0034095841b21523392005ccdd072e16bc676822f192602dc66880e3195e113401e884b0fb2017c18087e30f2a30340948ccb0ece3fd43cb872d018a087c5b18ce707e24a9c66f8125012e1604322864b0c8e19246728141216e137c0c4829d001605440a7820d013b02740c980ad029902762f7841b0832065c23b814c8017003400581270836094c2898781064d025e226884b0fb61ff43ef88370fc61d9c3ec8ff50bde0e5c2c3814b0ce6092434385c10c0e1b443668097013a1d2c40d810f001a049c09585130835043e1cb8151029e1cac10680ad021e12a2094c7b902522f5c326824724ed06c62d783970696080416d8ccb248e1f541628ce48323013c66e8ce319d6113404341218362116c0278cdd05ee1f52027cceb212e08bc0258ceb192602dc0708ced0052064498c84651f2233a4090804f0aee33420c8d1f319d603840148ced08ca3e4406e8ce910fe0486214805e81c70a4c0908c92809f32640c8804f067e038c07081bc81c73cf41fd804f28e640146738ce319d216cc01192ef01c6209c8308b430a821b4c27b93df19da47541e041b181c233b20c8d09f212d0636070806a814301cc035c05b0f7e0ae4035802503221d0a035d095057630ec77d405b85720aec035818d00b6039c2a5850b057601ac0c6805b01ce152c82b9455277602820c6c06b004623cc3a1818d00e606562908976831b008c47980050e8501ae2a7805b0aa20aec01d80e1187601aa0b6c9a306a61a4a0b5c0cb139d04b62b682bb00460adc0ff411ba7be2cb2060c2bb03ea293a05fc0231ef2310c83240a9a0563012045c2b705760384241808d0259016e07086ea805b399c0168e6323ae326406080e100b600b473191d7193216cc05f832309f602a4737805f0302022c48140bf80b639a405f8e6481830fdc72f40bf8dd63dda02dc3e307f6016c732909f0153397c2d991d7193234bc73780a908be11f2054ce5b1cba3fbc2b2863121ba386a02dc02d23ae326402d8e6f015214c433386d30dd624fc08d8b4280b747cc72f83fb08c2307402d80a981c239a202dc4610a62199c3698f911686)))) (q (q (q (ReplayFast.packedGroup 6 0x33da0fed01503fa000415c8293000a1c9c0f680010c8230ac0fe9015036a176c620818b07fe06240bc832f0d36044c2808a4d009a2ad41358b1483fb19040fe4213864a2acc8db819b9ea2066a0fec00503da0ffc321800118560d5415c839103fa14040ffca4d0226020402641fd804606d42ee85db1c623cec5ce83b1085e06f404741f99cfa113421e8eba829f02040a741eda02a401439382b903da026489592cb03ed07b608090051fe207b415c8f9d010d07b66cc84370c8619040fc9265200e18ac0bc81ed209907e68f3856c83eb07bc21b9421212a209c2ad41ed89b22dca0f5c54d089e41720f4c82b0889078e2a780d483c333ec67e41df812e25f459a40098012085a0d2c009034903ce00480f28277002409d41dd80123b0a0eac0090aed074e0048562839f002457840238046124a0e3c02308f1070600483aa837b00249b741bb80460e7a057c009015d06e60048694836f00241bf40838012020a0d9c009157106c6011824a835b008c0dd402f801200ba0d4c00927590426004810882b300240ac41a180122b420ccc009090d065e0048b0e8327008c6eb419180463d020bfc009120d05b60048ca282d300246454167801235320afc02319ad05460118d40829f0024496414d801211720a5c00914b50526011852e82830024388413d801212e2098c009251904b6004890e82530024593412780124412092c0091c8d04860048d9a823f00242a0411980463862087c0090b8d042e004939c8207002462640fd80122b6207dc009187903e60048c1481ef00247fc40ed80124c6200cc0230031039e004923681c700248d940dd80122e9206dc00921a5036601188c481ab002407340d380120af2062c00912090306004888a817f002448c40ab8012246a054c009124d029e004893081470024484409d8012244204bc009127d022e004893c80ef002449b40598012248a02bc00912910156004893480a300244a3404f801224ba026c009127100ce004890a806300244a6401f8012248200ec009129d002e4a5800997e6002401984370016022c4f882bb003a2b14076401d856e008c004804f072600742828030803b007c00e4031801200cc21b800b0232025c02780e9006a0adc04582bb27be17640188a8f1f0e1e32018c04f00160e4c0748023106201443c640098046002c2a78033086e013c8e190850a8601340e7901d07de0d5c039804f056e008c00580d301b2077408c8033086e022c15d835b070200248388031001e136c248889b1cf901368428033086e0272019c00b006650a404340338016084c02789f115fa1afc06e9065279e448c07d803315b63fc40268131250e14149ef87af061900ce02a800a803f002c10989f10352420a00ec00b01a6036410982bb02be231402b801d17660f5409e81a105c246f2005c04f00e6029c01980e901aa036c15b8219018a007c15d810b0906002c2318059225644fc12b8ff7020a00744a183550656506c27e83930a221c5c54d89710a3e18945508aa517a2271c303855e80b3029c15b82bb09064abc02780e917e6007c02c835700ee141429a40779d4e0ffc74e4059809e029c039800b056e0aec24192af0caa029c00f8f51023208640278757011d002e05382b70576120c957804f01d2002c3764033804600cc005804f056e029c15d80e903fe1bb2019c01f0ab6013c391803300e625d2019c059003e1552005c0770a620adc053801f0576002c06a8033138627ac4f786070146109c38988e11395028e00f82e68067029c00580d5009e03a4019801f05ce013c4f883930a620adc2138713188202a41c38531009e27c403980a322fe1b4c43240a38576120c15b8219009e0c6c89f8257083e028c31740a9959a2a141bd826f1c5a08c412f8aa501fa0d8a005c033009e27c401180a701d20adc00f82bb0a6642249d0912b22fe01cc241800b03da1b5c9078acd06f627ba03bc53100b3013c03986ea8067293400fc9f1003e28a404b802b0259007e5f98097003e450c10d81191c720e9429e82bb09060ffc4428033056e506a019c53d07fe0aec32a8ae9074a450c44281190436013c074872101160aec38b80670d7a003c0428491011e2a4200fc0a7009e2fcc03c90852386008c07486050a46007c1aa805100e6013c1aa82db02062fcc15b81b502ce12fc0194051809e0adc15d81ed18ae0622019c3e3011627c40858c4100ba0d8c110823500b200c491489c904860ffc55d838700a1007e02780a70e5203a48e189f1210a148c08181190c0a008c5f983e300f20adc10d82bb0d020d5c09f8321090619541ff81ed18ba310402e803300ee0e1489585cf0a22007c21b88c1075a06b43ec83590f72271402f82c1164501de02e89f11882042c1b182210892097c018805100ee27141c1814913cd0146019805f1c5a396c730827100a1029e0278025025902764f8905101ee504415d91f909063e6204bc073009d015e06989f101f2057a02ac9f1017e055c7bc404f93e225dc002809701c6013c4f88977000a2fcc2198d8b07fe0f8c84a808b0576042c02a929d086e11ac15b86fb17ca0c2c99383a280ab0274027c0ab014e3ebc4f88977000a0c7c02780ab13e225dc002909516960bc44b8404f80ae08a405580a701b627c408c9065086e25dc0028bf30866362c1f190950216) (ReplayFast.packedGroup 6 0x24028403180122a8a015c0090061007e004801e803b002400e402580122b3a011c00901a5006609c809680230b8c6b44009807600dc011802b0002421400891d70012010a008c0110076008c01580e1006e0ae40c687270bb617740128065001211ac23886fb160a190400c80850a3a10ac32e8391036a03740fb8b8a8047004401d82b900124254219802308d61bec28293df0a2900de008803b057217740048239006e4254219802308d61bec0048505201d00de01d85dd04720ae42ed80090056421404c811a804b00ec01284330022002401291d7006e459c021c1ff052500963fc802500760194008800908d611c42a3928f0ad900ee03782b9008601c4285803a805b00b473a86d51ce501c602193ba80df010c061404f84be350a025cd5d051a3b5a021c2b9212a3cd40418266807700245968515000240b2008c03b0086012c008403b807600468fb801100123664043403b807601940cc40438022002401d8043009e10cc6c3404f8086019401d9095027a013c0a08353130d013e84a804f018e02bc4c3404f8086019401d9095002200243fc9323009e02c41118af68087004403f81050085012e015908480874254021402f992a000a008c02f17c600bc0258e7f0002427421885930b1608ec4b2801105720962025c065014200be00483c90ad900260048f35001200bc3fc8520805f002482b804b00ca190c320807320ae0024279803f05720e44290802f021207540cf805b9856023a025c0730816100c1ab819d2342012c54b93df0bb1012e20590848013016c02580090056421415c85db0bba019401d819902262d04526818b00de42ac026815f162a2dd409b8ab480df016c02580650076002401590850332037c15c8215006a01cc82b85d90f1a059454b81891f260d9c16784ef00de08aa02dc04b001200ac842806520ae016c09893df171607043c6405b8096019415c800900e600ac2ee85db013213bc1ea81b900e206d41aa90850e4e415c02d8641072230ac754816d03621394263821281330d5c3e3815303622eba038c1010011012e0418071001100a60f082b4801b1cdc80f40098ff200a406a816d0262415c02d82b9212a00ec89580990096070406883a1086600240a5800d1d561b4c729402981aa05b409882b9212a00ec895809900960e84219804b228e073c0a5834f005206da068c46501a9026e00990388073036c06880c708d2050c0708d6d012600fc076811d021a026c3fc803902f250a418f812681b74c1406340d1a3ae031e66c800302220a5482b8c708187142c07540918e3a13e4061884710be0242061c7550ee60b0c0f8863c816303340b340a19e6a149a04fc667051d02263919062810b0064281406b8e3a18da016c02d1cb1018e8d880fc804f03847998063004e00ec55680d3007e14848d88391093a120c07b850d05aa12b2031d01500d6475c0a1930500c600ec0228437010a1f5412e80d301123b3c1538dfa811300ec03191d70286011421b80850faa4c14035825d01a60224350831f1535022676582a7131102168eb814300d64c14a0180630076011421b8e8b1b7a3a140c1903102fa1a84091812b203613fc7418645244d01ae9828f3e80c70b6c8018c0e8047008c202840b01320ffc2ee85db225a100434c809e80471774032843312ee146c20187f90c86190407091a10376008c031834103a60c7a031c9770ff2006c98390950a3600ec072806313a62bdc0278d2d0192401c111406580ca146c03583d711d205e4058406b80d61c9c1c882b90c46019428d9085014201cc2ee85db0112030c04280c681870ee4061855b24be154c0ec80192086039c20683cd27be34d47fd925c8187030c10381ef27be410c097406b80ca188c1dc806b031a25dc219904303ea0342035c4330c460ee403285dd12ee100c47480e10c86410c3fc90950242036c9ef852b00d6422c06140db95ae06ec352406580560192044c6430111034623880c28113188c8f381ed0bba176c1dc808912ee08b406883d711d2159c058c0b10ad9034631181ed077202244bb8101081a0f348f390850235031e311802501a200ac84280c681a3177401181c708420f5c23540c78cba2edc615851113be3d72042c6230bba415c02d802b010a42141018209209606b41e6859b17464f7c2b740858c4600ac82b85dd0bb60ee48429043081a0f349ef808502ca1e340d88373040a3e1a042c6230962075482b802b210a0ee4821840d079a4f7c1c885dd0bb612fc32e8023035a05444ab82050292155c242808505da0592042c35704ee0592034c2a9179a30b4108402b800a17742ed81ed010a00ac034850509aa06d4331809f80322eba034c02b010a00140f68501087d00ae15c872706ae021400283ff0bba176c0f68641041e0e44063820500d2008c015809f038e06f469a81f301a23a7204fc06b0386027c4e9402ba02a001415c802b0c820214202820f040a0e441ff81ed086e027c06a847d1b31027e063872700d6076c6ab83c70a090216002840507fe40540f6803b03fa0d5c03591bd0a0a058c0898085027e036c0818a050b1e294c305809e8207020405f8103012e08c41c18e68827f033c0f58147188102160b1806b010a04fc8b3800302c2271209fc06b01b6044c0429167027e020408180f91a4d07ae0f5854d08aa)) (q (ReplayFast.packedGroup 6 0x5600080e90b723fc47f480311aaa363400a82ab03ce056a034c04b1ec20d5a032c31705ba00c202fc0091795012e06d8083009615b202dc1991559012e07090570046006400482af055a00f60658393072200f2024c09f00920bfc14482951a2d01260258f16808f0384046403d80ce016c0184037836a00c201ac98f003208dc077401980320d2c0189057180a263c01a81350d020b7201ac019256100a63d68976803f021405780d101620e1c620917f0102181c01b40199dca00d496581550e12008c0e58529006a085402380ff0126082c4bb850501b205d478284a4801300a40028ee5008e085401a803d0a52075c2828023026a4a1c46e80ff016e03645d34005800a415402482370b120b2400481310216043c07d825b06ea02cc38782b500450026002823723da06d416780e9212a0b2482a858d0b160124014826925961c14011915d034e30b40b98504800b001410a819f0032002400f80ab18a2039c0a69445004638dc02f82c902ee2e9c07e808701a6127202fc0ab0062024407b8184803f00242828028801300640028269033e010c02f80290a02007c01883570d02144407c82d300461494004401f8052010c2808019000a09a410a8edf0046002414d80df01ae03645d38069034603fa004c02300be00a4073814d0012154a00cc06d00510016002909500e6008c06a80052386118c71b8531031e017c05a800f003e028c00c80a700ee0e1c3038676803f12644ec8b1316b20062004c3910726031a002c02300be010c0988029081613c400283ff236202d400480af01620e1c075800300ca1c6416481b510f6034415f917f01020eec303801e816b032c1c98391004604c40b68029084a127401880b701fa0aac7d882c90e2e018405f406d800a032a014c06d0356067c014941d016a4c1c4bb81fb040605a4087810300da06ac0cf8029283a02d4983897703f6080c0b48101006100a602f806d033e02d4983897703f6080c0b4810f040a041401180290e1e0ad4083848b1fc20b24018807300cd041e0368205033e07ec1018169026202d4087805f00521c3c1b58023056a421443d82c9006203ac174402980da06ac05a8105004608140cf8131260e25dc014862d25d603540d48b0508cd0416036819f016a4c1c1c9897680db01b44bb8105042a1eb2082c19500db041402f81070cfe041407e806d01d2421402f920f0335041e31d82a906dd0416074806d020a4564959836e820b01cc07c803105420d54036813102da008c1c8820b02ee041490783750e1a1c3c15a8fe126ad0416036816d026203e401883550722082c0bb8393004606d4842852100be045c1b4914f02f609d427284e30916044c480855705ce04147948b42820b013452688811d6a02041488ca481f30b6c2888357065a3912036c06d046e00c407c8035042a0d5c07e8f49020701cc28840fd8552008a036c0f900460aa42048c2d042a1eb400082db01f202dc036914f01fa10dc06f80ab08c6119406c879b27be026466a8f3881fb03e410a8409185a00d407e810180e606d207ec0e706aa05340bb914f07261eb41b4830709ca13bc02140f981d21e3410a80f906aa46dc38280e90046483c80681a3236e1c3c386850901fa0ad47f08c1a81fb041c07f80df0332127207cd1b70e0a03a4011870f162200d410a803103ca041c07090850132165a077c68101971bc418f8030818f483c36381ab229e0aa438b8955017f312410540ab833e14a424040a9893e1c6c29c83870a7e2114437910a8123016434040798536008a02fc0e10f7d00c6018805f001d00c64b78031153602fc544800f01220d4c5024031817e00c454d8079152a02a40074031941200c45a58970806300c402f80ab141225c40638a6701de04543a98845285a2a6a063c971018e0e441c98a09008600c405580cb15262a6c1ab897d07d62a7a065c0ab0062267c54d40c78196031c055897101022822065c039019636a408640cb8062017c0a28026818700e4063405f953602fc54b805f02262a54054c97d1409017e02f8079150d017e09980428083008c39491191c6e470c0208987155a0a4c0a780c280b34d9484280870a9e003c0f18059093606cc0034059801e021c07e854f0196127c05f80a90116028c280871d02ba03e4062805500be08341a883792376072402c40cb83c6021c07e854f000e0404280815d019603e48fc81868197001c00780cb13ba25444f2897d136d04060b580a881fb038459793650a9e035435c86bd00862dbc84a821d00f200042b68b9f04fd03de06980868073102c01c80230806009c84280bda362026201cc09300ea00e41d380898112011205cd08b01310226020847080430a740114013842a1c8c04480e10d8a2ba49cd842d050225e41dc8013004202e405e83b50322143c1e688310ae503ce8d8802281e311ac0cc40ed81e2413c76840198032003a031ce7d03f217ca004c00900c50236004808c81d7002407940e5801204ea007c009001d0116004804481c7002452740dd8012077206dc0090885034e004819681a300240bf40c3801204b2058c009025102be00481248143002432a40998012047a04bc0090c49021600480fc8107002407b407f8012120a038c009167d01be0048b5280cb0024071405180121782021c0090bcd00ee00489ea806f) (ReplayFast.packedGroup 5 0x84982939b009200642b6801b094d0126982803d01fa14842b6402181c21efc3918043000606bc574804712ee0e44020811300061c8c37386b90f7e15bc9cd8ae9030201242b684a70506026c0104049803202b41a64041852602b4620403b8f1a31040c0834c806b03240034029806a072c0e88028806b00d403f801d12ee008c8758403008a006c155848b06ed00d601a815502ae232c4bb8023014a20ea01ac19d12ed00ce00a8976804b000c4bb4021807a019c3df904d038a00c200ec021003a010c1fd80bd0045008600e83a7012a293200ec8d10085005e1f18042802b000c0214001800200c2007c437008a0f5c06781e904be018a001c0210006005c28240038046005c20584f1002a044c106801d070e003c3038003013a03240548b590ad628f4525911b010d000e303871907c60d4c07a80030cda19a4040807b00aa03042688f2f0c2a184430987ec803b044c00a8059081613c401a80e3003a0d4c0df80810062000c061837b000200cc01240358226005402c801703be294a00ac1130116294400a840b09e206fc0408031212a016400080350005008600b8015004100d61a1803380120a4a010c9b713ca2544051800f12fa277200bc0150a02005c4a9803b006627b401089c31376267c14d89da802f14040d08017018a03244d3800f018a008c14d80d101da264200bc50109e20684025800f1682013438e8a4d037e020401890170b3a2ad200ac047006a15b407e804301c200d42b680230556017c01a856d009201941c98305002a141488c8559008210146cc4015842a102c01a804900ca005c0258157117207342b6802305560e4c00a850109ba064c38b82730176016c2a3909b21320142032c0490816085402592cb212a032c03287050a0a2e340ab933b09ae008c05081a680bf017c01e4049806a01242b680230552085401882ab00fa0e4c0f280150d0214445c691af02e201a42829119289e156445d407d806a01242b6802305520854025853b212a0d047b08504809300d4018821522ea08e4847858b0b1a017c76e8db5225e012403e4035810600d4018802320ae002400c8215002a021415482ab016e09fc2668066810b020c018800920ae006404280e701c2028416b40858046010c82b8083006a002403b8015223200c4205804b01c2127406e808501620e0c432408380860f8c82b800900323b7c0d782db01c201fc05081b50196362c968835500ba0d3416c812321f500d61c98034802b00540418022802b008c4c78015093a2ab40d282a905560024039803c8107010c0098e3700b20664009855108ce3b7c2364077809646a2036c0e90789))) (q (q (ReplayFast.packedGroup 4 0x960028e908047001469d401b800a3a5a00cc0051cd100560028e628023399c002c01b006600d4002801b045e012c0398011000a00c40da8019003608bc027829280230044017825f05d5004600282fd0021001600e8005006208c401a400581c2008c00d822f004a0c1400a804b00860f8c1aa8391072600ec05082a9055612f40bd808f041641d400280508077006c117805d06c600ec5c98c40804b010c012801b806a007400d803d0111006e0708053003600f4117831f036a0d542b684bd094e1aa40228027067602e201fcf35202a421401880e1080614442ec816f27bd00f602380751e6a030c279840b007e08bc0118093210a0e44004812101fe014c070803d011e0aac1e9853480a708c401840479e6a102c00c8049210a03940134035803e2932010c3550061007e02180032109001e0218003000e25dc00e8047035e00840038035003e15b401180530c5601dc0784053806a010c0018007008e06bc010801f0ada0e441c9840d01c2028401180fd00a608040258b6b0132422c1ee40538556014c033803d00620b240da806102f62f54167822a803f012c004807f00464b4403b801e806b010c001803500da00d4004807f25a21272028c0530231001e00380990086012620180f2800f03240d78521000d008607081af0f7e) (ReplayFast.packedGroup 3 0xe4c021801701c2000c8428043003a00040028007009900263df800a800f001c3df8b42800f000401a80430006012c050807f0ade001c0048b42800f000403f8043000615bc003802101424f7c4f78ae909d601e401b80af03490026574897500261b1460d800f15f900160018b41009a01c43658097000a0e5c00a804b1b16181c0198011003600c41be86cf0d3a19a41108ac70012008c06688bd0fb235ac24a806a802b009400a86d5005d009e00f8043000625dc01c804901ca009c01481d2807b181c1c18010805b0b6c01f4005800a00b2006c2db001900ee16d8158806700145e24031800a389a017c0051d25)) (q (ReplayFast.packedGroup 2 0x10c001807f01c200045c7804b172a2d0c3df856f001a01ba005c0e100022e3c1c1866f0031001e00f8001004e2e3c01e80050086000c03f80e100962e545a187bf0ade003485540058086000c84280710086000c8428113004e00045c7803d14a203841c9808116ae2ba43df86eb008200ec0164001804e) (q (ReplayFast.packedGroup 1 0x48428006800300140008b8f007a002c0154007800a0384004802700022e540028043000601fc5c7804b0ade003402b4005803e00140058007004e) (ReplayFast.packedGroup 0 0x430006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27816 : (runProg 6 (evenMask 217) (s27816,get4 s27816 0) p27816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z5226 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1853,(R (R Z6525 u94 94) u118 118),Z1853,Z1853⟩,⟨(R u22 Z2757 22),(R Z7138 u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z158,Z3978,Z158,Z158⟩,⟨Z1075,(R (R Z5493 u42 42) u106 106),Z1075,Z1075⟩,⟨Z2016,Z6730,Z2016,Z2016⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7270 u118 118),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4718 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1308,(R (R (R Z5800 u42 42) u106 106) u124 124),Z1308,Z1308⟩,⟨Z2273,(R Z6861 u118 118),Z2273,Z2273⟩,⟨(R u63 Z3244 63),(R Z7484 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z580,(R (R (R Z5014 u42 42) u76 76) u106 106),Z580,Z580⟩,⟨(R u22 Z1517 22),Z6063,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2515 49),(R Z6987 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R (R Z7714 u94 94) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3742,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5253 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1900,(R Z6575 u104 104),Z1900,Z1900⟩,⟨(R u127 Z2837 127),(R Z7181 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4134,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),(R Z5577 u48 48),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2049,(R Z6757 u104 104),Z2049,Z2049⟩,⟨Z3087,(R Z7321 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R Z401 u104 104),Z4835,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1341,(R Z5830 u124 124),Z1341,Z1341⟩,⟨Z2338,(R Z6894 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3293 127),(R Z7595 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5043 u48 48) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z7017 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3512,(R Z7753 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5288 u48 48) u84 84),Z917,Z917⟩,⟨Z1929,(R Z6639 u104 104),Z1929,Z1929⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7222,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4406 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1256,Z5677,Z1256,Z1256⟩,⟨(R Z2134 u106 106),Z6784,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7360 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4889,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R (R (R (R Z5848 u42 42) u48 48) u106 106) u124 124),Z1396,Z1396⟩,⟨Z2377,Z6920,Z2377,Z2377⟩,⟨Z3359,Z7644,Z3359,Z3359⟩⟩,⟨⟨Z693,(R (R Z5095 u42 42) u106 106),Z693,Z693⟩,⟨Z1770,Z6219,Z1770,Z1770⟩,⟨(R u49 Z2607 49),(R Z7051 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3575,(R Z7823 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z978,(R Z5311 u84 84),Z978,Z978⟩,⟨Z1957,Z6700,Z1957,Z1957⟩,⟨(R u113 Z2956 113),(R Z7242 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4612,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1292,(R (R (R Z5770 u42 42) u48 48) u106 106),Z1292,Z1292⟩,⟨Z2230,(R Z6831 u94 94),Z2230,Z2230⟩,⟨Z3209,(R Z7432 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4934 u76 76) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1470,Z5979,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6962,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3413,(R Z7683 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5174 u42 42) u48 48) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1817,(R Z6423 u104 104),Z1817,Z1817⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z7109,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z5231 u48 48) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 Z1860 116),(R Z6532 u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u22 Z2769 22),(R Z7154 u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z163,Z4002,Z163,Z163⟩,⟨(R u22 Z1084 22),(R (R Z5544 u42 42) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2027 u104 104),(R Z6737 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),(R (R Z7276 u104 104) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,(R (R Z4761 u42 42) u106 106),Z349,Z349⟩,⟨Z1322,(R Z5807 u48 48),Z1322,Z1322⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6868 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3250 127),(R Z7578 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z588,(R (R Z5025 u48 48) u76 76),Z588,Z588⟩,⟨(R Z1523 u32 32),(R Z6075 u104 104),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u113 Z2525 113),(R Z6994 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R (R Z7725 u94 94) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5269 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z6588,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z7187,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4164 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R Z5621 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2056 u48 48),Z6763,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3096 u52 52),Z7338,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4864 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5835 u124 124),Z1366,Z1366⟩,⟨Z2343,Z6901,Z2343,Z2343⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7617 u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5053 u48 48) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1733 u42 42),Z6156,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2548 49),(R Z7029 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3530,(R Z7768 u118 118),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R (R (R Z5292 u42 42) u84 84) u106 106),Z927,Z927⟩,⟨Z1934,(R Z6651 u104 104),Z1934,Z1934⟩,⟨(R u49 Z2917 49),Z7228,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4488 u42 42) u106 106),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1262,(R (R Z5690 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2197,Z6792,Z2197,Z2197⟩,⟨Z3175,(R Z7377 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z471,(R (R Z4899 u48 48) u124 124),Z471,Z471⟩,⟨Z1403,(R Z5853 u48 48),Z1403,Z1403⟩,⟨Z2384,Z6931,Z2384,Z2384⟩,⟨Z3380,(R Z7650 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z697,(R (R Z5120 u42 42) u106 106),Z697,Z697⟩,⟨Z1789,Z6231,Z1789,Z1789⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7061 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3589,(R Z7829 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5436 u42 42) u106 106),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z1972 u104 104),Z6714,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2966,(R Z7247 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4658 u42 42) u48 48) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1296,Z5774,Z1296,Z1296⟩,⟨Z2237,(R Z6835 u94 94),Z2237,Z2237⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7440 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4962 u48 48) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,Z5995,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6970,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R Z7692 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z730 15),(R Z5183 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1822,(R Z6443 u118 118),Z1822,Z1822⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),(R Z7116 u118 118),(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z5239 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,Z6547,Z1873,Z1873⟩,⟨(R u63 Z2808 63),(R Z7165 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z167,(R Z4034 u48 48),Z167,Z167⟩,⟨(R u22 Z1094 22),(R (R Z5559 u42 42) u106 106),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2033,Z6748,Z2033,Z2033⟩,⟨(R u127 Z3056 127),(R Z7285 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4777 u42 42) u84 84) u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1329,(R (R Z5817 u42 42) u106 106),Z1329,Z1329⟩,⟨Z2317,(R Z6883 u118 118),Z2317,Z2317⟩,⟨(R u127 Z3255 127),(R Z7582 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,(R (R Z5032 u48 48) u76 76),Z618,Z618⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6096 u118 118),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2529 113),Z7000,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,(R Z7734 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z875 22),(R Z5277 u84 84),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1920,(R Z6604 u104 104),Z1920,Z1920⟩,⟨Z2859,Z7193,Z2859,Z2859⟩⟩,⟨⟨Z218,Z4336,Z218,Z218⟩,⟨Z1171,(R (R Z5632 u42 42) u106 106),Z1171,Z1171⟩,⟨(R Z2107 u42 42),Z6769,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z7346 u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4876 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R (R Z5840 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2348,Z6907,Z2348,Z2348⟩,⟨Z3321,(R Z7628 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z676,(R Z5060 u84 84),Z676,Z676⟩,⟨(R Z1737 u42 42),(R Z6191 u94 94),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7037,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3538,(R Z7789 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R (R (R (R Z5296 u42 42) u84 84) u106 106) u124 124),Z941,Z941⟩,⟨Z1938,Z6671,Z1938,Z1938⟩,⟨(R u49 Z2932 49),Z7233,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z269,(R (R Z4564 u42 42) u106 106),Z269,Z269⟩,⟨Z1268,(R Z5707 u124 124),Z1268,Z1268⟩,⟨Z2214,(R Z6818 u94 94),Z2214,Z2214⟩,⟨Z3188,Z7388,Z3188,Z3188⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4914 u42 42) u76 76) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1410,(R Z5865 u48 48),Z1410,Z1410⟩,⟨Z2394,Z6936,Z2394,Z2394⟩,⟨Z3395,Z7662,Z3395,Z3395⟩⟩,⟨⟨Z708,(R Z5153 u48 48),Z708,Z708⟩,⟨Z1798,Z6291,Z1798,Z1798⟩,⟨(R u113 Z2632 113),Z7077,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R Z7848 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1026 22),(R (R Z5481 u42 42) u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6719,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2988 u42 42),Z7253,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4664 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,(R (R Z5784 u48 48) u124 124),Z1300,Z1300⟩,⟨Z2242,Z6840,Z2242,Z2242⟩,⟨(R u63 Z3233 63),(R Z7451 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4975 u48 48) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6011,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2501 u104 104),Z6974,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3437,(R (R Z7698 u94 94) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z735 15),(R Z5192 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1829,(R Z6499 u94 94),Z1829,Z1829⟩,⟨(R u49 Z2707 49),(R Z7120 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z5246 u84 84),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1894,(R Z6563 u118 118),Z1894,Z1894⟩,⟨(R u63 Z2820 63),Z7173,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4074 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u22 Z1099 22) u24 24),(R (R Z5569 u42 42) u106 106),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2040,(R Z6753 u94 94),Z2040,Z2040⟩,⟨(R u127 Z3063 127),(R Z7296 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4819 u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1337 u94 94),(R (R (R Z5821 u42 42) u106 106) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2327,Z6889,Z2327,Z2327⟩,⟨(R u63 Z3265 63),(R Z7587 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5038 u42 42) u48 48) u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6119,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R Z7009 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,Z7747,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5283 u84 84) u124 124),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1925,Z6627,Z1925,Z1925⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7200 u118 118),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z227 65),Z4386,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z5636 u42 42) u106 106) u124 124),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2125,(R Z6777 u118 118),Z2125,Z2125⟩,⟨(R u127 Z3152 127),(R Z7352 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4885 u42 42) u48 48) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u95 95),(R (R Z5844 u42 42) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2368,Z6912,Z2368,Z2368⟩,⟨Z3328,(R Z7638 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z689,(R Z5068 u84 84),Z689,Z689⟩,⟨Z1761,(R Z6207 u104 104),Z1761,Z1761⟩,⟨(R u113 Z2576 113),(R Z7042 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3553,Z7808,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),(R (R Z5307 u48 48) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1942,Z6687,Z1942,Z1942⟩,⟨(R u113 Z2947 113),(R Z7238 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z284,(R (R Z4596 u42 42) u106 106),Z284,Z284⟩,⟨Z1287,Z5763,Z1287,Z1287⟩,⟨Z2223,(R Z6827 u118 118),Z2223,Z2223⟩,⟨Z3197,(R Z7421 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4928 u76 76) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1447,Z5955,Z1447,Z1447⟩,⟨(R Z2399 u106 106),(R Z6944 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3405,(R Z7669 u104 104),Z3405,Z3405⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5165 u42 42) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1809,(R Z6343 u118 118),Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z7105 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩⟩,⟨⟨⟨Z147,Z3883,Z147,Z147⟩,⟨(R Z1070 u86 86),(R (R Z5489 u42 42) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1983,Z6723,Z1983,Z1983⟩,⟨Z2998,(R Z7263 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z331 79),Z4676,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1304,(R (R Z5796 u42 42) u106 106),Z1304,Z1304⟩,⟨Z2262,Z6847,Z2262,Z2262⟩,⟨(R u63 Z3238 63),(R (R Z7472 u104 104) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z567,(R (R Z4989 u76 76) u124 124),Z567,Z567⟩,⟨Z1506,Z6027,Z1506,Z1506⟩,⟨(R Z2505 u104 104),(R Z6980 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3454,(R Z7708 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1846,(R Z6515 u94 94),Z1846,Z1846⟩,⟨(R u113 Z2743 113),(R (R Z7126 u94 94) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z5227 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 Z1854 116),(R (R Z6527 u94 94) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u22 Z2763 22),(R Z7143 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨Z159,(R Z3982 u84 84),Z159,Z159⟩,⟨(R u22 Z1081 22),(R (R Z5504 u48 48) u124 124),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2019,Z6731,Z2019,Z2019⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7272 u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4741 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1316,(R (R Z5801 u42 42) u106 106),Z1316,Z1316⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6863 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 Z3247 63),(R Z7488 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z581,(R (R Z5017 u48 48) u76 76),Z581,Z581⟩,⟨(R u22 Z1518 22),Z6064,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2517 49),(R (R Z6990 u94 94) u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3462,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3745,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5254 u48 48) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1901,Z6579,Z1901,Z1901⟩,⟨(R u127 Z2840 127),Z7183,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z4138,Z194,Z194⟩,⟨(R Z1153 u24 24),(R Z5581 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2051 u48 48),Z6759,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3093 u52 52),(R Z7332 u94 94),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z406,(R (R Z4842 u42 42) u106 106),Z406,Z406⟩,⟨Z1343,(R Z5832 u48 48),Z1343,Z1343⟩,⟨Z2340,Z6896,Z2340,Z2340⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7598 u104 104),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5047 u48 48) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6143 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z7018 u104 104),Z2541,Z2541⟩,⟨Z3515,Z7759,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z5289 u84 84),Z922,Z922⟩,⟨Z1930,(R Z6640 u104 104),Z1930,Z1930⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7225 u118 118),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4422,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1257,(R Z5685 u124 124),Z1257,Z1257⟩,⟨Z2135,(R Z6786 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3164 127),(R Z7363 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,(R Z4890 u48 48),Z455,Z455⟩,⟨Z1397,(R (R (R Z5849 u42 42) u48 48) u106 106),Z1397,Z1397⟩,⟨Z2378,(R Z6921 u94 94),Z2378,Z2378⟩,⟨Z3363,(R Z7645 u104 104),Z3363,Z3363⟩⟩,⟨⟨Z694,(R Z5098 u48 48),Z694,Z694⟩,⟨Z1786,Z6220,Z1786,Z1786⟩,⟨(R u49 Z2608 49),Z7052,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3577,(R (R Z7825 u104 104) u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,(R (R Z5312 u84 84) u124 124),Z984,Z984⟩,⟨Z1959,(R Z6711 u118 118),Z1959,Z1959⟩,⟨(R u113 Z2958 113),(R Z7243 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z295,(R (R Z4624 u42 42) u106 106),Z295,Z295⟩,⟨Z1293,(R (R Z5771 u42 42) u106 106),Z1293,Z1293⟩,⟨Z2231,(R (R Z6832 u94 94) u104 104),Z2231,Z2231⟩,⟨Z3215,(R Z7434 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1471,(R Z5985 u94 94),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6964 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3417,(R Z7688 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5175 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,Z6431,Z1818,Z1818⟩,⟨(R u116 (R Z2696 u84 84) 116),Z7110,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z5232 u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u116 Z1864 116),Z6535,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u22 Z2773 22),(R (R Z7156 u104 104) u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z164,(R (R Z4021 u42 42) u106 106),Z164,Z164⟩,⟨(R u22 Z1085 22),(R Z5547 u48 48),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2028 u104 104),Z6739,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),(R Z7277 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R Z4764 u48 48),Z353,Z353⟩,⟨Z1323,(R Z5811 u48 48),Z1323,Z1323⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6872 u118 118),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3251 127),(R Z7579 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z589,(R (R Z5027 u76 76) u124 124),Z589,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6079,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6996,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R Z7726 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5270 u42 42) u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z6595 u118 118),Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z7190,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4174 u48 48),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),(R Z5623 u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z6764,Z2083,Z2083⟩,⟨(R Z3097 u52 52),(R Z7341 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z4868,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5837 u124 124),Z1369,Z1369⟩,⟨Z2344,Z6902,Z2344,Z2344⟩,⟨Z3317,(R Z7621 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5056 u76 76) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1734 u42 42),(R Z6161 u118 118),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2549 49),Z7030,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3533,(R Z7777 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z937,(R (R (R Z5293 u42 42) u84 84) u106 106),Z937,Z937⟩,⟨Z1935,Z6655,Z1935,Z1935⟩,⟨(R u49 Z2920 49),Z7229,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,(R Z4498 u48 48),Z262,Z262⟩,⟨Z1264,(R (R Z5703 u48 48) u124 124),Z1264,Z1264⟩,⟨Z2203,(R Z6807 u94 94),Z2203,Z2203⟩,⟨Z3177,(R Z7378 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z480,(R Z4900 u48 48),Z480,Z480⟩,⟨Z1404,(R Z5857 u48 48),Z1404,Z1404⟩,⟨Z2388,Z6933,Z2388,Z2388⟩,⟨Z3392,Z7651,Z3392,Z3392⟩⟩,⟨⟨Z702,(R Z5134 u48 48),Z702,Z702⟩,⟨Z1791,(R Z6267 u104 104),Z1791,Z1791⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7066 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3591,(R (R Z7832 u104 104) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5466 u42 42) u106 106),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6715,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2969,Z7249,Z2969,Z2969⟩⟩,⟨⟨(R Z299 u86 86),(R (R (R Z4660 u42 42) u48 48) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1297,(R Z5775 u48 48),Z1297,Z1297⟩,⟨Z2238,(R (R Z6837 u94 94) u118 118),Z2238,Z2238⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7442 u94 94) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4966 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,Z5999,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6971 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3433,(R Z7693 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z731 15),(R Z5187 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1823,(R Z6467 u104 104),Z1823,Z1823⟩,⟨Z2700,Z7117,Z2700,Z2700⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z5241 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1880,Z6551,Z1880,Z1880⟩,⟨(R u63 Z2811 63),Z7166,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z174,(R Z4050 u76 76),Z174,Z174⟩,⟨(R u22 Z1095 22),(R Z5562 u48 48),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2034,Z6749,Z2034,Z2034⟩,⟨(R u127 Z3057 127),Z7286,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4780 u48 48) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1330,(R (R Z5818 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2318,Z6885,Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R Z7583 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5035 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6099,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2530 113),(R Z7002 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,Z7736,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z876 22),(R (R (R Z5278 u42 42) u84 84) u106 106),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1922,Z6616,Z1922,Z1922⟩,⟨Z2862,(R Z7195 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4342 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,(R (R Z5633 u42 42) u106 106),Z1174,Z1174⟩,⟨(R Z2108 u42 42),(R Z6772 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3128 63),(R Z7348 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4879 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R (R Z5841 u42 42) u106 106) u124 124),Z1376,Z1376⟩,⟨Z2356,Z6908,Z2356,Z2356⟩,⟨Z3324,(R Z7632 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z679,(R Z5064 u84 84),Z679,Z679⟩,⟨Z1751,Z6195,Z1751,Z1751⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7038,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3539,(R Z7796 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨Z943,(R (R (R Z5297 u42 42) u84 84) u106 106),Z943,Z943⟩,⟨Z1939,Z6672,Z1939,Z1939⟩,⟨(R u113 Z2940 113),Z7234,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,(R Z4574 u48 48),Z275,Z275⟩,⟨Z1273,(R (R Z5754 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2217,Z6819,Z2217,Z2217⟩,⟨Z3194,(R Z7390 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4917 u48 48) u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1414,(R (R Z5869 u48 48) u124 124),Z1414,Z1414⟩,⟨(R Z2395 u106 106),Z6937,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3397,(R Z7665 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z710,(R (R Z5158 u42 42) u106 106),Z710,Z710⟩,⟨Z1799,Z6315,Z1799,Z1799⟩,⟨(R u113 Z2633 113),(R Z7080 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3604⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1063,(R Z5484 u48 48),Z1063,Z1063⟩,⟨Z1977,(R Z6720 u94 94),Z1977,Z1977⟩,⟨(R Z2989 u42 42),(R Z7255 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4668 u42 42) u106 106) u124 124),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1301,(R Z5785 u48 48),Z1301,Z1301⟩,⟨Z2250,(R Z6841 u104 104),Z2250,Z2250⟩,⟨(R u63 Z3234 63),Z7452,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4982 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6015,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2502 u104 104),(R Z6975 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3439,(R (R Z7703 u94 94) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z737 15),(R Z5208 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1831,(R Z6504 u94 94),Z1831,Z1831⟩,⟨(R u49 Z2719 49),(R (R Z7121 u94 94) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z5249 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1896,(R Z6564 u118 118),Z1896,Z1896⟩,⟨(R u63 Z2823 63),(R Z7177 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4094 u42 42) u76 76) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R (R Z5570 u42 42) u106 106) u124 124),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2042,Z6754,Z2042,Z2042⟩,⟨(R Z3068 u124 124),Z7302,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z390,(R Z4822 u48 48),Z390,Z390⟩,⟨Z1338,(R (R Z5822 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2329,(R Z6890 u94 94),Z2329,Z2329⟩,⟨(R u63 Z3266 63),Z7588,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6123,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z7014 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3506,(R Z7749 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5284 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1926,Z6628,Z1926,Z1926⟩,⟨(R Z2883 u24 24),Z7215,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4388,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5637 u42 42) u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2130 u106 106),Z6778,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3153 127),Z7354,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4886 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u95 95),(R (R (R Z5845 u42 42) u106 106) u124 124),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6915 u118 118),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3351,(R Z7639 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z690,(R (R Z5069 u48 48) u84 84),Z690,Z690⟩,⟨(R Z1762 u106 106),Z6211,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2577 113),Z7043,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3560,(R Z7810 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5308 u48 48) u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1943,(R Z6695 u118 118),Z1943,Z1943⟩,⟨(R u113 Z2952 113),(R Z7239 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z286,Z4604,Z286,Z286⟩,⟨Z1288,(R Z5764 u48 48),Z1288,Z1288⟩,⟨Z2224,Z6828,Z2224,Z2224⟩,⟨Z3198,(R Z7423 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4929 u76 76) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1452,Z5959,Z1452,Z1452⟩,⟨(R Z2400 u106 106),Z6945,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3408,(R (R Z7671 u104 104) u118 118),Z3408,Z3408⟩⟩,⟨⟨(R Z720 u94 94),(R Z5168 u48 48),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1812,Z6347,Z1812,Z1812⟩,⟨(R u116 Z2679 116),Z7106,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3633⟩⟩,⟨⟨⟨Z149,Z3884,Z149,Z149⟩,⟨(R Z1071 u86 86),(R (R (R Z5490 u42 42) u48 48) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1984,(R Z6724 u104 104),Z1984,Z1984⟩,⟨Z3009,(R Z7265 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z334 79),(R Z4678 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1305,(R (R Z5797 u42 42) u106 106),Z1305,Z1305⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6849 u104 104),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u63 Z3239 63),(R Z7473 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z569,(R Z4990 u76 76),Z569,Z569⟩,⟨(R u22 Z1508 22),Z6031,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2509 49),(R Z6982 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3455,(R (R Z7710 u94 94) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5218 u48 48) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u116 Z1847 116),(R Z6516 u94 94),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2744 113),(R Z7127 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1858 116),(R (R Z6528 u94 94) u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2767,(R Z7145 u104 104),Z2767,Z2767⟩⟩,⟨⟨Z160,Z3994,Z160,Z160⟩,⟨(R u22 Z1082 22),(R Z5505 u48 48),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2024 u104 104),Z6732,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7273 u104 104),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1317,Z5802,Z1317,Z1317⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6864 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3248 127),(R Z7567 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z585,(R Z5021 u76 76),Z585,Z585⟩,⟨Z1519,Z6067,Z1519,Z1519⟩,⟨(R u49 Z2518 49),(R Z6991 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R (R Z7717 u94 94) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1905,Z6583,Z1905,Z1905⟩,⟨(R u127 Z2846 127),Z7184,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4142,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R Z5583 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2052 u48 48),Z6760,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3094,Z7333,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z408 1),Z4859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,(R (R Z5833 u48 48) u124 124),Z1363,Z1363⟩,⟨Z2341,(R Z6899 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3298 127),(R Z7603 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5051 u48 48) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3527,(R Z7761 u118 118),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,(R (R Z5290 u84 84) u124 124),Z925,Z925⟩,⟨Z1931,(R (R Z6647 u104 104) u118 118),Z1931,Z1931⟩,⟨Z2912,Z7226,Z2912,Z2912⟩⟩,⟨⟨Z247,(R (R Z4444 u42 42) u106 106),Z247,Z247⟩,⟨Z1259,(R (R Z5688 u42 42) u106 106),Z1259,Z1259⟩,⟨Z2189,Z6788,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z7370 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,(R Z4894 u48 48),Z459,Z459⟩,⟨Z1398,(R (R (R Z5850 u42 42) u106 106) u124 124),Z1398,Z1398⟩,⟨Z2382,(R Z6925 u104 104),Z2382,Z2382⟩,⟨Z3365,Z7647,Z3365,Z3365⟩⟩,⟨⟨Z695,(R (R Z5108 u42 42) u106 106),Z695,Z695⟩,⟨Z1787,(R Z6225 u118 118),Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z7056,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,(R Z7826 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z991 u24 24),(R (R Z5424 u42 42) u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1968,(R Z6712 u118 118),Z1968,Z1968⟩,⟨Z2961,(R Z7244 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4652 u42 42) u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1294,(R (R (R Z5772 u42 42) u106 106) u124 124),Z1294,Z1294⟩,⟨Z2235,(R Z6833 u94 94),Z2235,Z2235⟩,⟨(R Z3224 u118 118),(R (R Z7437 u94 94) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z512,(R (R Z4936 u76 76) u84 84),Z512,Z512⟩,⟨Z1473,(R Z5987 u94 94),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6965,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3418,(R Z7689 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5176 u42 42) u106 106) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1819,Z6436,Z1819,Z1819⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z7111 u104 104),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z5234 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1866 u104 104),Z6539,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2774,(R Z7157 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z165,(R (R Z4022 u42 42) u106 106),Z165,Z165⟩,⟨(R u22 Z1086 22),(R (R Z5552 u42 42) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,(R Z6741 u104 104),Z2029,Z2029⟩,⟨(R u63 Z3036 63),(R Z7281 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z366,Z4767,Z366,Z366⟩,⟨Z1324,(R (R Z5812 u48 48) u124 124),Z1324,Z1324⟩,⟨Z2295,(R Z6876 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R Z7580 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z590,(R (R (R Z5029 u42 42) u76 76) u106 106),Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6088,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6997,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R Z7728 u94 94) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5273 u48 48) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,Z6599,Z1918,Z1918⟩,⟨(R u127 Z2852 127),(R Z7191 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4206 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1161 88),(R (R Z5625 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2104 u42 42),Z6766,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,Z7342,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4869 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R (R Z5838 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2345,Z6905,Z2345,Z2345⟩,⟨Z3318,(R Z7625 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z669,(R Z5058 u84 84),Z669,Z669⟩,⟨Z1735,(R Z6163 u118 118),Z1735,Z1735⟩,⟨(R u49 Z2550 49),(R Z7032 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3534,(R (R Z7780 u104 104) u118 118),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,(R (R (R (R Z5294 u42 42) u48 48) u84 84) u106 106),Z938,Z938⟩,⟨Z1936,Z6660,Z1936,Z1936⟩,⟨(R u49 Z2921 49),Z7230,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4506 u124 124),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1265,(R Z5704 u48 48),Z1265,Z1265⟩,⟨Z2204,(R Z6816 u118 118),Z2204,Z2204⟩,⟨Z3182,(R (R Z7381 u104 104) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R Z482 u42 42),(R Z4901 u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1408,(R (R Z5858 u48 48) u124 124),Z1408,Z1408⟩,⟨Z2389,Z6934,Z2389,Z2389⟩,⟨Z3393,Z7655,Z3393,Z3393⟩⟩,⟨⟨Z704,(R Z5136 u124 124),Z704,Z704⟩,⟨Z1796,Z6280,Z1796,Z1796⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7070,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3593,(R Z7844 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R (R Z5474 u42 42) u106 106),Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u118 118),Z6716,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2976,(R Z7250 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z300,(R (R Z4661 u42 42) u106 106),Z300,Z300⟩,⟨Z1298,(R Z5779 u48 48),Z1298,Z1298⟩,⟨Z2240,(R Z6838 u94 94),Z2240,Z2240⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7443 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4970 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R Z6003 u104 104),Z1493,Z1493⟩,⟨Z2492,Z6972,Z2492,Z2492⟩,⟨Z3434,(R (R Z7695 u94 94) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5188 u48 48) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1825,(R Z6493 u94 94),Z1825,Z1825⟩,⟨(R u49 Z2701 49),(R Z7118 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z5243 u48 48) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1892,Z6555,Z1892,Z1892⟩,⟨(R u63 Z2814 63),(R Z7168 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z180,(R Z4066 u76 76),Z180,Z180⟩,⟨(R u22 Z1096 22),(R (R Z5566 u42 42) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2036,Z6751,Z2036,Z2036⟩,⟨(R u127 Z3061 127),(R Z7288 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4806 u42 42) u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1334,(R (R (R Z5819 u42 42) u48 48) u106 106),Z1334,Z1334⟩,⟨Z2319,Z6886,Z2319,Z2319⟩,⟨(R u127 Z3260 127),(R Z7584 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z6103,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2531 113),(R Z7007 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,(R Z7741 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3791,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z888,(R (R Z5281 u48 48) u84 84),Z888,Z888⟩,⟨Z1923,(R Z6623 u118 118),Z1923,Z1923⟩,⟨Z2873,Z7197,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4344 u42 42) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),(R (R (R Z5634 u42 42) u48 48) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2109,Z6774,Z2109,Z2109⟩,⟨(R u63 Z3140 63),(R Z7349 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4883 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1388 u95 95),(R (R Z5842 u42 42) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2357,Z6909,Z2357,Z2357⟩,⟨Z3325,(R Z7633 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z682,(R Z5065 u84 84),Z682,Z682⟩,⟨(R Z1759 u106 106),Z6199,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7040,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3540,(R Z7799 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R Z964 u84 84),(R Z5300 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1940,(R Z6683 u118 118),Z1940,Z1940⟩,⟨(R u113 Z2943 113),(R Z7236 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z277,Z4592,Z277,Z277⟩,⟨Z1285,(R Z5757 u48 48),Z1285,Z1285⟩,⟨Z2218,(R Z6822 u104 104),Z2218,Z2218⟩,⟨Z3195,(R Z7397 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z491,(R (R Z4923 u76 76) u84 84),Z491,Z491⟩,⟨(R u96 Z1421 96),(R Z5870 u48 48),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2396 u106 106),(R Z6939 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3399,(R Z7667 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z712,(R Z5161 u48 48),Z712,Z712⟩,⟨Z1800,Z6319,Z1800,Z1800⟩,⟨(R u113 Z2634 113),(R Z7096 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1064,(R Z5486 u124 124),Z1064,Z1064⟩,⟨Z1978,Z6721,Z1978,Z1978⟩,⟨(R Z2990 u42 42),Z7256,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4670 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1302,(R (R Z5789 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2251,Z6843,Z2251,Z2251⟩,⟨(R u63 Z3235 63),(R Z7459 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6016,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2503,Z6977,Z2503,Z2503⟩,⟨Z3451,(R Z7704 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z738 15),(R Z5213 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1833,(R (R Z6507 u94 94) u104 104),Z1833,Z1833⟩,⟨(R u113 Z2738 113),(R Z7122 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z5250 u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1897,Z6567,Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z7178,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4096 u42 42) u76 76) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5571 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2043,Z6755,Z2043,Z2043⟩,⟨Z3074,(R Z7305 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4831 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1339 u94 94),Z5823,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2330,Z6891,Z2330,Z2330⟩,⟨(R u63 Z3269 63),(R Z7590 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6127 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z7015,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3508,(R Z7750 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z914 u84 84),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1927,(R Z6631 u104 104),Z1927,Z1927⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7216 u94 94),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z233 65),Z4398,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5648 u48 48) u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),(R Z6782 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3154 127),(R Z7355 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4887 u42 42) u106 106) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1393 u95 95),(R (R Z5846 u42 42) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2372 u48 48),Z6916,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3352,(R (R Z7641 u94 94) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z691,(R Z5070 u84 84),Z691,Z691⟩,⟨(R Z1763 u106 106),Z6215,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,(R Z7046 u104 104),Z2594,Z2594⟩,⟨Z3572,(R Z7813 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z972,(R (R Z5309 u48 48) u84 84),Z972,Z972⟩,⟨Z1944,(R Z6696 u118 118),Z1944,Z1944⟩,⟨(R u113 Z2953 113),(R Z7240 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z288,(R Z4606 u48 48),Z288,Z288⟩,⟨Z1289,(R (R Z5768 u42 42) u106 106),Z1289,Z1289⟩,⟨Z2225,(R Z6829 u94 94),Z2225,Z2225⟩,⟨Z3199,Z7424,Z3199,Z3199⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1464,Z5963,Z1464,Z1464⟩,⟨Z2401,(R Z6960 u94 94),Z2401,Z2401⟩,⟨Z3410,(R Z7672 u104 104),Z3410,Z3410⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5172 u42 42) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1814,(R Z6405 u94 94),Z1814,Z1814⟩,⟨(R u116 Z2685 116),(R Z7107 u94 94),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3635⟩⟩,⟨⟨⟨Z150,Z3885,Z150,Z150⟩,⟨(R Z1072 u86 86),(R (R Z5491 u42 42) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2001,Z6726,Z2001,Z2001⟩,⟨(R (R Z3012 u106 106) u124 124),Z7267,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4680 u48 48),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1306,(R (R (R Z5798 u42 42) u48 48) u106 106),Z1306,Z1306⟩,⟨(R (R Z2264 u42 42) u48 48),Z6851,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u63 Z3241 63),Z7479,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z576,(R (R (R Z4995 u42 42) u76 76) u106 106),Z576,Z576⟩,⟨(R u22 Z1509 22),Z6035,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2511 49),(R Z6984 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7711 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R Z5219 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1848,(R Z6519 u94 94),Z1848,Z1848⟩,⟨(R u113 Z2745 113),(R Z7130 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3703,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),(R Z5230 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1859,(R Z6531 u94 94),Z1859,Z1859⟩,⟨(R u22 Z2768 22),(R Z7150 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z161,Z3998,Z161,Z161⟩,⟨(R u22 Z1083 22),Z5543,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2025 u104 104),Z6736,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3023 63),(R Z7274 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4747 u48 48) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1318,(R Z5803 u48 48),Z1318,Z1318⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6867 u104 104) u118 118),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3249 127),Z7577,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z587,(R (R (R Z5022 u42 42) u76 76) u106 106),Z587,Z587⟩,⟨(R u22 Z1520 22),Z6071,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2524 49),Z6993,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7723 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5268 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1906,Z6587,Z1906,Z1906⟩,⟨(R u127 Z2847 127),(R Z7186 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4156,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R (R Z5618 u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2053,(R Z6762 u118 118),Z2053,Z2053⟩,⟨(R Z3095 u52 52),(R Z7336 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4861 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,(R Z5834 u48 48),Z1364,Z1364⟩,⟨Z2342,Z6900,Z2342,Z2342⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7613 u104 104),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5052 u48 48) u76 76) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,Z6151,Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R Z7021 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,(R Z7764 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z5291 u84 84),Z926,Z926⟩,⟨Z1932,(R (R Z6648 u104 104) u118 118),Z1932,Z1932⟩,⟨(R u49 Z2914 49),(R Z7227 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4454 u48 48),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1260,(R (R (R Z5689 u42 42) u48 48) u106 106),Z1260,Z1260⟩,⟨Z2191,(R Z6791 u118 118),Z2191,Z2191⟩,⟨(R u127 Z3166 127),(R Z7375 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z460,(R Z4898 u48 48),Z460,Z460⟩,⟨Z1402,(R (R Z5851 u42 42) u106 106),Z1402,Z1402⟩,⟨Z2383,(R Z6930 u118 118),Z2383,Z2383⟩,⟨Z3368,Z7648,Z3368,Z3368⟩⟩,⟨⟨Z696,(R Z5111 u48 48),Z696,Z696⟩,⟨Z1788,(R Z6227 u118 118),Z1788,Z1788⟩,⟨(R Z2619 u52 52),(R Z7057 u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3579,(R (R Z7828 u104 104) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z5427 u48 48),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6713,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2965,(R (R Z7246 u94 94) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4656 u42 42) u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1295,(R (R Z5773 u42 42) u106 106),Z1295,Z1295⟩,⟨Z2236,(R Z6834 u94 94),Z2236,Z2236⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7439 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,Z5991,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6969 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,(R (R Z7690 u94 94) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5177 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1820,(R Z6441 u118 118),Z1820,Z1820⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),Z7114,(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z5238 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z6543 u104 104),Z1871,Z1871⟩,⟨Z2806,(R Z7161 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z166,(R (R Z4024 u42 42) u106 106),Z166,Z166⟩,⟨(R u22 Z1093 22),(R Z5555 u48 48),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2031,(R Z6746 u118 118),Z2031,Z2031⟩,⟨(R u63 Z3037 63),Z7283,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4775 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1328,(R Z5813 u48 48),Z1328,Z1328⟩,⟨Z2300,(R Z6879 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R (R Z7581 u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z591,(R Z5031 u76 76),Z591,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6095 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6999 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R (R Z7732 u94 94) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5274 u84 84),Z864,Z864⟩,⟨Z1919,(R Z6603 u104 104),Z1919,Z1919⟩,⟨Z2855,Z7192,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4238 u48 48) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z5628 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2105 u42 42),(R Z6768 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3126 63),(R Z7343 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z429,(R Z4872 u48 48),Z429,Z429⟩,⟨Z1371,(R (R (R Z5839 u42 42) u48 48) u106 106),Z1371,Z1371⟩,⟨Z2347,(R Z6906 u94 94),Z2347,Z2347⟩,⟨Z3320,Z7626,Z3320,Z3320⟩⟩,⟨⟨Z671,(R Z5059 u84 84),Z671,Z671⟩,⟨(R Z1736 u42 42),Z6167,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2551 49),(R Z7036 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,Z7787,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R (R (R Z5295 u42 42) u84 84) u106 106),Z940,Z940⟩,⟨Z1937,(R Z6667 u118 118),Z1937,Z1937⟩,⟨(R u49 Z2929 49),(R Z7231 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4562 u42 42) u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1267,Z5706,Z1267,Z1267⟩,⟨Z2212,Z6817,Z2212,Z2212⟩,⟨Z3184,(R Z7382 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R Z483 u42 42),Z4902,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1409,(R (R Z5864 u48 48) u124 124),Z1409,Z1409⟩,⟨Z2390,(R Z6935 u94 94),Z2390,Z2390⟩,⟨Z3394,(R Z7660 u104 104),Z3394,Z3394⟩⟩,⟨⟨Z706,(R (R Z5150 u42 42) u106 106),Z706,Z706⟩,⟨Z1797,(R Z6287 u118 118),Z1797,Z1797⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7071 u94 94),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3594,Z7845,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1025 22),(R Z5477 u48 48),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1975 u118 118),Z6718,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2978,Z7252,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4663 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1299,(R Z5783 u48 48),Z1299,Z1299⟩,⟨Z2241,Z6839,Z2241,Z2241⟩,⟨(R u63 Z3232 63),(R Z7446 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z6007,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2493,Z6973,Z2493,Z2493⟩,⟨Z3436,(R Z7696 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z734 15),(R Z5189 u48 48),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1827,(R Z6495 u94 94),Z1827,Z1827⟩,⟨(R u49 Z2706 49),(R Z7119 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R (R Z5245 u84 84) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1893,Z6556,Z1893,Z1893⟩,⟨(R u63 Z2815 63),(R Z7172 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4070 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R (R Z5568 u42 42) u48 48) u106 106),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2037,Z6752,Z2037,Z2037⟩,⟨(R u127 Z3062 127),(R Z7292 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4809 u48 48),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1336 u94 94),(R (R Z5820 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2326,Z6888,Z2326,Z2326⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7586 u94 94) u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6107,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z7008,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R Z7746 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5282 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1924,(R Z6624 u118 118),Z1924,Z1924⟩,⟨(R (R Z2881 u24 24) u52 52),Z7198,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z226 65),Z4374,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5635 u42 42) u106 106),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2121,Z6775,Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4884 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1389 u95 95),(R (R (R Z5843 u42 42) u48 48) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2358,(R Z6910 u104 104),Z2358,Z2358⟩,⟨Z3327,(R (R Z7636 u94 94) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z688,(R (R (R Z5066 u42 42) u84 84) u106 106),Z688,Z688⟩,⟨(R Z1760 u106 106),Z6203,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2575 113),Z7041,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,(R (R Z7801 u104 104) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z965 u84 84),(R (R Z5305 u84 84) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1941,(R Z6684 u118 118),Z1941,Z1941⟩,⟨(R u113 Z2946 113),Z7237,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z282,(R (R Z4594 u42 42) u106 106),Z282,Z282⟩,⟨Z1286,(R (R Z5761 u42 42) u106 106),Z1286,Z1286⟩,⟨Z2219,Z6824,Z2219,Z2219⟩,⟨Z3196,(R Z7412 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z502,(R (R Z4924 u76 76) u84 84),Z502,Z502⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5871 u48 48) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R Z2397 u106 106),Z6941,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3401,(R Z7668 u104 104),Z3401,Z3401⟩⟩,⟨⟨Z715,Z5164,Z715,Z715⟩,⟨Z1808,(R Z6323 u104 104),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z7100 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,⟨Z1069,(R (R Z5488 u42 42) u106 106),Z1069,Z1069⟩,⟨Z1981,Z6722,Z1981,Z1981⟩,⟨(R Z2991 u42 42),Z7260,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4672 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1303,(R Z5792 u48 48),Z1303,Z1303⟩,⟨Z2252,(R Z6846 u118 118),Z2252,Z2252⟩,⟨(R u63 Z3237 63),(R Z7469 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4987 u48 48) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u22 Z1505 22),(R Z6023 u118 118),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2504 u104 104),Z6978,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3452,(R (R Z7705 u94 94) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z739 15),(R Z5214 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1836,(R Z6512 u94 94),Z1836,Z1836⟩,⟨(R u113 Z2739 113),(R Z7123 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,Z6571,Z1899,Z1899⟩,⟨(R u127 Z2834 127),Z7179,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4122 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),(R Z5573 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2046,Z6756,Z2046,Z2046⟩,⟨Z3083,Z7306,Z3083,Z3083⟩⟩,⟨⟨(R u88 Z393 88),(R Z4834 u48 48),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1340 u94 94),(R Z5824 u48 48),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2331,Z6892,Z2331,Z2331⟩,⟨(R u127 Z3292 127),Z7592,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6135,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),(R Z7016 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,(R (R Z7752 u104 104) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u86 86),(R Z5287 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1928,(R Z6635 u104 104),Z1928,Z1928⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7220 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z237 65),Z4402,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R Z5652 u124 124),Z1235,Z1235⟩,⟨(R Z2133 u106 106),Z6783,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3162 127),Z7357,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4888 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R (R Z5847 u42 42) u48 48) u106 106),Z1394,Z1394⟩,⟨Z2376,Z6917,Z2376,Z2376⟩,⟨Z3357,(R Z7642 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z692,(R (R Z5071 u84 84) u124 124),Z692,Z692⟩,⟨Z1765,Z6216,Z1765,Z1765⟩,⟨(R u49 Z2606 49),Z7048,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3574,(R Z7817 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z973,(R (R Z5310 u84 84) u124 124),Z973,Z973⟩,⟨Z1955,Z6699,Z1955,Z1955⟩,⟨(R u113 Z2955 113),(R (R Z7241 u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z291,(R Z4608 u48 48),Z291,Z291⟩,⟨Z1290,(R (R Z5769 u42 42) u106 106),Z1290,Z1290⟩,⟨Z2229,(R Z6830 u94 94),Z2229,Z2229⟩,⟨Z3201,Z7430,Z3201,Z3201⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4933 u48 48) u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1465,Z5967,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6961,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,(R Z7680 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5173 u42 42) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1815,(R Z6407 u94 94),Z1815,Z1815⟩,⟨(R (R u116 Z2694 116) u124 124),Z7108,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3637⟩⟩,⟨⟨⟨Z155,Z3886,Z155,Z155⟩,⟨(R Z1074 u86 86),(R (R (R Z5492 u42 42) u106 106) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R Z6729 u118 118),Z2015,Z2015⟩,⟨(R Z3013 u124 124),Z7268,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4710 u48 48),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,(R (R Z5799 u42 42) u106 106),Z1307,Z1307⟩,⟨(R Z2266 u42 42),(R Z6856 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3242 63),(R Z7481 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z579,(R (R Z4998 u48 48) u76 76),Z579,Z579⟩,⟨Z1510,Z6049,Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R (R Z6985 u94 94) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R (R Z7713 u94 94) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z5222 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 Z1852 116),(R Z6520 u94 94),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2750 u118 118),(R Z7135 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27816 ok27816)
