import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 101166076067876) (lf 57349)) (node (lf 1564823) (lf 14362001460) (lf 1564823) (lf 1564823)) (node (lf 58829174317131) (lf 1004379691844468744) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211047) (lf 16376127604) (lf 7584211047) (lf 7584211047))) (node (node (lf 9740205138888510980100) (lf 3342697) (lf 6936777505910978658346) (lf 9740205138888510980100)) (node (lf 102816082649227) (lf 123159932829786) (lf 102816082649227) (lf 102816082649227)) (node (lf 63227757748243) (lf 1004410478975811604) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023543) (lf 101164197019656) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784716) (lf 16912769148) (lf 120958627840056) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 123151745450036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767885) (lf 945860936517435434) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224653533) (lf 6936777489418304241676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345582600) (lf 10201071640) (lf 1098987168515031110) (lf 10330428900450345582600)) (node (lf 1564847) (lf 1080973869248512072) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 891820491177246788) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 801722104512135188) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3244363) (lf 8707745998485074772004) (lf 1204363)) (node (lf 15100813465) (lf 12482773050) (lf 15100813465) (lf 15100813465)) (node (lf 1053955576127045770) (lf 891787499385962504) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 6789032397843495747592) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1138699) (lf 3309941) (lf 7231970451485188653106) (lf 1138699)) (node (lf 16040452267) (lf 1008901980485484590) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 1062954525352886292) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 8707745983091911983112) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 684626311687372816) (lf 9002893916859104002108) (lf 5570207763)) (node (lf 35737953558581) (lf 900819986133090358) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 882803389875388466) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 7453367388276404027404) (lf 1007735) (lf 1007735))) (node (node (lf 1269899) (lf 83567984410648) (lf 134154512400466) (lf 1269899)) (node (lf 46734412161093) (lf 981897974504865868) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 1062957271447494724) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 8117450179329202356244) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 129753378816036) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 16107044928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 860277698176778252) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 7231790284410349322248) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155085) (lf 3473791) (lf 120958225186866) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 1135007169977434164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951430) (lf 909832139095752740) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 9003074032256896827400) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801122323) (lf 123154966773776) (lf 9003002003250161090620) (lf 46732801122323)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1099000916571226162) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 9396092940) (lf 2023663) (lf 2023663))) (node (node (lf 14832378005) (lf 1008889885857677336) (lf 14832378005) (lf 14832378005)) (node (lf 56630687899719) (lf 1135030259721961548) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742795) (lf 1098987173548294214) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 120956211920916) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 9002839861568947552294) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 16107044940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174882961) (lf 1062972117002059788) (lf 16174882961) (lf 16174882961)) (node (lf 68727329415253) (lf 6936723444023752441864) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301723143) (lf 13422362691) (lf 7305793459875714990136) (lf 5301723143)) (node (lf 64324987412517) (lf 927851479636181044) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733373595) (lf 1099000915631702052) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 6272631652368769122316) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893331) (lf 1116971880478670864) (lf 129755526299716) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 113255335444544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 1062972119954849848) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 90169885884436) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 11677466670) (lf 778273) (lf 778273)) (node (lf 7896134315035445444742) (lf 1135030259721961556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792478797) (lf 115455701016658) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227955) (lf 6789167521225479897124) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 7305757420083579682852) (lf 90119)) (node (lf 8191210140627507527822) (lf 16643981364) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829174300683) (lf 860277697908342792) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194347) (lf 1062970471157170268) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268778631) (lf 3309933) (lf 7305793452179133595690) (lf 10268778631)) (node (lf 1053944579064422562) (lf 131956428636256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438002440724053245970) (lf 1004413777510744084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896951) (lf 7231970428395444469768) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956873) (lf 117660831105076) (lf 8707854095871248138296) (lf 9731956873)) (node (lf 135802102669491) (lf 1080983764853276724) (lf 135802102669491) (lf 135802102669491)) (node (lf 105181121531399715726983244) (lf 990896932791222314) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139104664527037) (lf 7231952416195958210572) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88520954912905) (lf 10201235480) (lf 120959835799626) (lf 88520954912905)) (node (lf 11806492703664705601568) (lf 963880277192114248) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676901) (lf 909834883244310596) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 7231952420594004721684) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3490125) (lf 891802893152731172) (lf 1597587)) (node (lf 319523) (lf 12482936890) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 12818907144) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 7453115184498247565320) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885902347) (lf 3424633) (lf 846774593460338738) (lf 2885902347)) (node (lf 96218744414351) (lf 95663149285422) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 1099000914557960212) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259417144) (lf 111059801817096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 8264825971336519286800) (lf 111063291478076) (lf 10403094675)) (node (lf 66524816023607) (lf 1008906378532192310) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 909824987639660594) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 8707745985290935238668) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 1080947480969248792) (lf 1062964968028962898) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 119852807913548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 909835982755938374) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 108861583835156) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 9003001990056021557284) (lf 13221568645)) (node (lf 56628540203047) (lf 113263120072776) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 882810539720867852) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 666607518621007880) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797105876965343236) (lf 107212047810576) (lf 8707854092572713254962) (lf 9887797105876965343236)) (node (lf 1089973376620322978) (lf 1008908577555300404) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 945846088077295652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 6567707499954620760076) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840614172431630340) (lf 819734300642934800) (lf 891820485338775620) (lf 83418980840614172431630340)) (node (lf 103916399648939) (lf 963880277192015936) (lf 103916399648939) (lf 103916399648939)) (node (lf 876579) (lf 1004413779926663224) (lf 876579) (lf 876579)) (node (lf 1958079) (lf 8707854071681992327180) (lf 1958079) (lf 1958079))) (node (node (lf 12684796045) (lf 900803493995544600) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821735768226848834) (lf 1008919572671791182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 14966931530) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 8707854076080038838292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 9002857875967457067046) (lf 13355786375)) (node (lf 1368201) (lf 117661569302606) (lf 1368201) (lf 1368201)) (node (lf 131955221397648) (lf 738671709124853780) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727329169461) (lf 765686710423339016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745239183) (lf 13825761358) (lf 8117450199120411656248) (lf 11745239183)) (node (lf 64325524332597) (lf 1008916274136809524) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 14966636582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 7231862344203410636812) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 9298059812248247402512) (lf 9003002007648207601732) (lf 12282159251)) (node (lf 68723570860085) (lf 136347495596096) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 909830485197799484) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 9002749779680795328532) (lf 17249050849) (lf 17249050849))) (node (node (lf 778255) (lf 11677630510) (lf 778255) (lf 778255)) (node (lf 1646665) (lf 8265123247394833252438) (lf 1646665) (lf 1646665)) (node (lf 13429734148749317144652) (lf 1098993770618060882) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424567) (lf 6936777502612443775012) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 8707709969688055742500) (lf 1106053)) (node (lf 6509830169) (lf 12214435894) (lf 6509830169) (lf 6509830169)) (node (lf 99740291179273090748661770) (lf 801715506838388744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 129755190755432) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268778629) (lf 3408241) (lf 120957688315946) (lf 10268778629)) (node (lf 1433647) (lf 138554572243056) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 12819005460) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 846751503716155400) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 109956263641123) (lf 9003074058645175894072) (lf 10805715085)) (node (lf 135801968418967) (lf 837769591349788726) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305051) (lf 1062972119015325738) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345131196) (lf 828739304229896204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 8707854105766852788298) (lf 720660063086346376)) (node (lf 581699) (lf 1117002666804412488) (lf 581699) (lf 581699)) (node (lf 1099008066820014244) (lf 13154902084) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326217) (lf 9002839851673342902292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 8117477209723059650596) (lf 1409359877)) (node (lf 1368227) (lf 138550948364346) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 990866691188293640) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974511) (lf 8707493781512778776584) (lf 1974511) (lf 1974511))) (node (node (lf 11476770955) (lf 3187075) (lf 882803390479368242) (lf 11476770955)) (node (lf 1974417) (lf 8265069182209072152622) (lf 1974417) (lf 1974417)) (node (lf 12544308438262509879364) (lf 1004400584444756004) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140754200477940) (lf 9002956938666584981512) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161207443) (lf 100065222246416) (lf 115461338054716) (lf 14161207443)) (node (lf 66524279119897) (lf 9150666024534118629430) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 14966734898) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 111060070252556) (lf 2105591) (lf 2105591))) (node (node (lf 10403094669) (lf 7379517368183718068248) (lf 134155183489116) (lf 10403094669)) (node (lf 109964384813188) (lf 138546787287116) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642341) (lf 13288333382) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 8117477200926966628372) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 9002776811174164250662) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 131954818023496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 1004413776973873164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 6936714436824497684488) (lf 16577880275) (lf 16577880275))) (node (node (lf 1207006482650996740) (lf 548916) (lf 7231970454783723536440) (lf 1207006482650996740)) (node (lf 33538930286643) (lf 5637668916) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398212635) (lf 11006631972) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 7453151215494289850380) (lf 16846250203) (lf 16846250203))) (node (node (lf 83572884127876) (lf 79170474770448) (lf 8707773037675025088580) (lf 83572884127876)) (node (lf 138001394393259) (lf 1135017065582231616) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 12819300408) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 9003074034455920082956) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701211852940) (lf 1008889885857775640) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 98531217821735768159698950) (lf 8265105228598277226574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 1062972121162809418) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 9003074038853966594068) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 9002893904764476096550) (lf 13355901063)) (node (lf 12416491657) (lf 138552290541646) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 765693306889125908) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 7305712368694143107080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 14362894422) (lf 108863999754296) (lf 11745222791)) (node (lf 33538661720085) (lf 5637767220) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 1004400584847409194) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 8117306059743079727116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429905047) (lf 1134986279256686608) (lf 111063962566726) (lf 14429905047)) (node (lf 16912982202) (lf 1080987063388209216) (lf 16912982202) (lf 16912982202)) (node (lf 7315726437) (lf 14966816828) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344281824) (lf 93468420816916) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1319055) (lf 138550143057966) (lf 1319055) (lf 1319055)) (node (lf 57729259970569) (lf 9298167939321234718810) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399416036) (lf 14967079004) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 97867541135396) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 7748515306650433257508) (lf 1597573)) (node (lf 1319065) (lf 123157516910646) (lf 1319065) (lf 1319065)) (node (lf 120410416439435) (lf 860290892048072712) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 1099008066416705644) (lf 16040714415) (lf 16040714415))) (node (node (lf 110511187435657) (lf 3506545) (lf 6936804531906789441586) (lf 110511187435657)) (node (lf 11142328850567594852366) (lf 900815587817979950) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 990873288258060308) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 7748515291257270468616) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319057) (lf 13086916684) (lf 107764756545596) (lf 1319057)) (node (lf 9076653869361651925142) (lf 1008906378532094006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1004403883919212594) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 103363488743436) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 828750302635262088) (lf 9150368770466037219352) (lf 9003074068540780544074) (lf 828750302635262088)) (node (lf 1630403) (lf 8265123239698251857992) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1004423676336767044) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 8117513238520078680100) (lf 2483134469)) (node (lf 1315079680977813508) (lf 688192) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59929625468941) (lf 1062972116733624328) (lf 59929625468941) (lf 59929625468941)) (node (lf 2105585) (lf 6272559592575707807752) (lf 2105585) (lf 2105585))) (node (node (lf 11476885643) (lf 3506557) (lf 111062620389426) (lf 11476885643)) (node (lf 63225610018867) (lf 981884780365135924) (lf 63225610018867) (lf 63225610018867)) (node (lf 12618104422856248573974) (lf 1004406082002976804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754200477880) (lf 134149546344456) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7748434236364146507923) (lf 113259361976336) (lf 129754989428796) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1008908577555349562) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 97863514972210) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 115458116829196) (lf 2056439) (lf 2056439))) (node (node (lf 14832328845) (lf 9150404799263056248856) (lf 1062970465587101788) (lf 14832328845)) (node (lf 1630279) (lf 1117012562409111628) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 108858631249990) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522847) (lf 8117513229723985657876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3277149) (lf 6936804525309719674918) (lf 1105927)) (node (lf 15503581351) (lf 688204) (lf 15503581351) (lf 15503581351)) (node (lf 16175079631) (lf 990868890211549196) (lf 16175079631) (lf 16175079631)) (node (lf 16309182643) (lf 8117306057544056471560) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 524323) (lf 8117414170323392626744) (lf 1171471)) (node (lf 33538661834789) (lf 131948912050228) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 105014367158308) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 666609717644263436) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 9150404794865009737744) (lf 945863680867319876) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 123151745384512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 990893079467360312) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 6936714443421567451156) (lf 8658034801) (lf 8658034801))) (node (node (lf 990895282450497676) (lf 9298140881439586730008) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 127008023060679) (lf 1008923970718318676) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 14093639762) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 91270471270436) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 11140923430) (lf 13745036271623)) (node (lf 58827831894059) (lf 16643981396) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033483997203) (lf 1004403881905946644) (lf 50033483997203) (lf 50033483997203)) (node (lf 138555110105330) (lf 9002812823478508863496) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1187857) (lf 15033720928) (lf 8707773031077955321912) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 131948912148532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057755) (lf 1004410480452206634) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 6567788564747913576460) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330320810210796666888) (lf 95667712540696) (lf 13288407110) (lf 10330320810210796666888)) (node (lf 516151) (lf 109956800544840) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1062952873400983612) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 7231925398996240449556) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 13422362676) (lf 1269903) (lf 1269903)) (node (lf 13490495625) (lf 122605479125012) (lf 13490495625) (lf 13490495625)) (node (lf 138554371817700) (lf 1826920) (lf 138554371817700) (lf 138554371817700)) (node (lf 3375425) (lf 9002812838871671652388) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 8707691955289546227748) (lf 90117)) (node (lf 1826967) (lf 14630469684) (lf 1826967) (lf 1826967)) (node (lf 43435877294091) (lf 860268901815189512) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584211023) (lf 16375513183) (lf 7584211023) (lf 7584211023))) (node (node (lf 9740205143286557491204) (lf 3178861) (lf 97867943788586) (lf 9740205143286557491204)) (node (lf 129204361715851) (lf 131956025983066) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026183699) (lf 1004411578487455764) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147507) (lf 828737105206640648) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971784712) (lf 109964249595956) (lf 12348883000) (lf 1224996691971784712)) (node (lf 93696104730988573316399126) (lf 131948912214068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057749) (lf 12819185706) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 97865930522636) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84122774184073) (lf 109961363914776) (lf 9003074066341757288518) (lf 84122774184073)) (node (lf 11806208975238779568160) (lf 1117002666804346952) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 891820484734795844) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 8707664924895688933396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3260747) (lf 9002893903664964468772) (lf 1335435)) (node (lf 15100813457) (lf 109963645616186) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173196812426) (lf 909832137216704520) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 6936606350433440595976) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812045835) (lf 3342709) (lf 7453331380370105925682) (lf 1812045835)) (node (lf 11745419407) (lf 1135002771930906670) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 1062930883168428052) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 9002893888271801679880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 6715299469142098378768) (lf 108864268189756) (lf 5570256915)) (node (lf 31339772813337) (lf 9150485880549023481910) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843423) (lf 1004410480989077554) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 107761535320076) (lf 1007727) (lf 1007727))) (node (node (lf 1532059) (lf 83568521281560) (lf 990907373722501202) (lf 1532059)) (node (lf 97926681115943860034904130) (lf 1008919572671742028) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 1062972120760156228) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 882786897804951572) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 134151425392676) (lf 9463472261)) (node (lf 125355399856260) (lf 16643981376) (lf 125355399856260) (lf 125355399856260)) (node (lf 12322920488879339945998) (lf 1004393985764278284) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 7305577260705321746440) (lf 8255332435) (lf 8255332435))) (node (node (lf 42332338626571) (lf 3506559) (lf 11946229810) (lf 42332338626571)) (node (lf 102816619585683) (lf 102258876825652) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 909817291058266148) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 6051198665889813790732) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801155093) (lf 131951059927056) (lf 1098981670956892220) (lf 46732801155093)) (node (lf 33539064487979) (lf 9298167921729048674362) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1004406083345154104) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 129751768203276) (lf 2023647) (lf 2023647))) (node (node (lf 12684894349) (lf 1080947480969347096) (lf 12684894349) (lf 12684894349)) (node (lf 47833655336967) (lf 1135039055815114828) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315742763) (lf 945866978798223434) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 9932963860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 7231970444888118886438) (lf 9597689991)) (node (lf 1368229) (lf 16643981388) (lf 1368229) (lf 1368229)) (node (lf 16175079569) (lf 1098983321835044876) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867093) (lf 7231889363602151653384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 13423370312) (lf 7453367412465659838520) (lf 5301985295)) (node (lf 64324987412501) (lf 109956800512052) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139035) (lf 1004410480183771174) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329235005) (lf 6567779557548658819084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893319) (lf 900799095412162576) (lf 134153572876356) (lf 10268893319)) (node (lf 1548349) (lf 119852807913536) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1099000916973879352) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 8117306064141126238228) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 109962840309806) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 1117024657037197396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930637) (lf 1062964973599031378) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309875) (lf 7305676355290286866468) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 7453331372673524531236) (lf 155655)) (node (lf 1318945) (lf 16912449588) (lf 1318945) (lf 1318945)) (node (lf 58829979607051) (lf 1004392885984198664) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194343) (lf 1062970465587028060) (lf 16175194343) (lf 16175194343))) (node (node (lf 110511187370119) (lf 3342701) (lf 882798992432857130) (lf 110511187370119)) (node (lf 1053937981793255562) (lf 136354475212896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020455122562727954) (lf 945860935041040404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 7305757404690416893960) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 119859854393396) (lf 9003002001051137835064) (lf 1187983)) (node (lf 135802102669463) (lf 1135026961187029044) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492374438441861204) (lf 1004423674591936554) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664395965) (lf 7453313345080875483148) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101715631349909) (lf 119856968712216) (lf 13556842570) (lf 101715631349909)) (node (lf 11806492703664705568800) (lf 981894675970031688) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 1004413780731969604) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 7748461254658811691028) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 8707755005684329529380) (lf 7158066364012550996100)) (node (lf 352291) (lf 119859250413626) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 9127583752) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 76974940848136) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 3449251) (lf 9002857882564526833714) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 1116988373153087534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 860280998322323492) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710125199416) (lf 8707773004689676255240) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013707411) (lf 9150269686876188377104) (lf 8117477222917199183932) (lf 12013707411)) (node (lf 66524279136281) (lf 1116992771199696950) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 945860937054306354) (lf 1843297) (lf 1843297)) (node (lf 909407) (lf 9002893890470824935436) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 1116976278525083672) (lf 1098993765584797778) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 123151745450060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1108016365720617126) (lf 945864786217418822) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 891794097059708948) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 1062939679261524004) (lf 10000375941)) (node (lf 56628003266567) (lf 13422461000) (lf 56628003266567) (lf 56628003266567)) (node (lf 13893197967) (lf 882782499154460684) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 8707529810309797806088) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797105876965343236) (lf 10939990040) (lf 9003001997752602951730) (lf 9887797105876965343236)) (node (lf 1089971177395601554) (lf 1135009369000722484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 1004418176631062564) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 6936642381429482881036) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981059645083369476) (lf 79169132593168) (lf 9002902928456405270596) (lf 10182981059645083369476)) (node (lf 103916399648923) (lf 981894675969933376) (lf 103916399648923) (lf 103916399648923)) (node (lf 942147) (lf 945860937456959544) (lf 942147) (lf 942147)) (node (lf 1827007) (lf 9003001976861882023948) (lf 1827007) (lf 1827007))) (node (node (lf 14832279693) (lf 9150485864056349065240) (lf 14832279693) (lf 14832279693)) (node (lf 98530627489893313900199942) (lf 1117005965339295822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 990902975072010314) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 9003001981259928535060) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 7305793449980110340134) (lf 11208351879)) (node (lf 12416508041) (lf 119860592590926) (lf 12416508041) (lf 12416508041)) (node (lf 131956429406352) (lf 1004392886789505044) (lf 131956429406352) (lf 131956429406352)) (node (lf 112434676557187077582389332) (lf 9002776794681489833992) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892722831) (lf 13826023502) (lf 882806689014251576) (lf 13892722831)) (node (lf 31339638464533) (lf 1080973869248479284) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191345281055680184474) (lf 1004423674323501094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 7305649320498383061004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 79170474967056) (lf 1062957271447568452) (lf 14429642899)) (node (lf 68723839311925) (lf 138546787287104) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990819) (lf 1004413780195098684) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 7231871355800711905300) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 117659421818926) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 8855446079352376918102) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944845590604) (lf 1099000918718709842) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3506487) (lf 7231925407792333471780) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 9002857874867945439268) (lf 1138821)) (node (lf 4362346513) (lf 113261912113206) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 860288693024784392) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 129749620686943) (lf 16040943791) (lf 16040943791))) (node (node (lf 110511187370117) (lf 3441009) (lf 11409358890) (lf 110511187370117)) (node (lf 25841409253391) (lf 138555109113976) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 9932890132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 8707709954294892953608) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 109956263641155) (lf 7305793462074738245692) (lf 1187981)) (node (lf 135801968320663) (lf 900819985864589366) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353243) (lf 1098983323848310826) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 8707691942095406694412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828750302635278484) (lf 138548666662936) (lf 9003002010946742485066) (lf 828750302635278484)) (node (lf 614467) (lf 1135017065582329928) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 13154115652) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 7231970434992514236436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 909817291662245924) (lf 2483101701)) (node (lf 1400995) (lf 13422362688) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 105012488110088) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952557) (lf 9002641686692668473352) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 3219847) (lf 9002893911361545863218) (lf 13624254603)) (node (lf 16107552912) (lf 100059853537332) (lf 16107552912) (lf 16107552912)) (node (lf 12544308438262509764628) (lf 860288694903832612) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153058410315284664) (lf 120955406614536) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 9664200720) (lf 9002956967253887303740) (lf 12013756563)) (node (lf 66524816023577) (lf 9298276005921082507318) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 990896933328093234) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 8117477196528920117260) (lf 2105583) (lf 2105583))) (node (node (lf 12684845205) (lf 819738700165857304) (lf 15838576744) (lf 12684845205)) (node (lf 1026930679425286276) (lf 981902372551442508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 14966898758) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440927) (lf 8707773011286746021908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 6936777503711955402790) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 136352864600136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101190345) (lf 12818939916) (lf 15101190345) (lf 15101190345)) (node (lf 16577880243) (lf 7231862342004387381256) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940491) (lf 1597492) (lf 7453331383668640809016) (lf 9731940491)) (node (lf 31339638579237) (lf 117653516058676) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072694859) (lf 14966620196) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 7748299120674179547148) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 1008885487811067920) (lf 9002920942854914785348) (lf 1237015)) (node (lf 102816351084699) (lf 113254932774976) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 12348809272) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 6125057704176870785044) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889287708812) (lf 1116976278525280280) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 118211393167559) (lf 8265123242996786741326) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 1098989372571549770) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 6272640672762163413028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 108862791794726) (lf 13356032135)) (node (lf 1515657) (lf 14630469716) (lf 1515657) (lf 1515657)) (node (lf 50033618231379) (lf 1004396185324437524) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 97865662087176) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 14631067738) (lf 891813888269008952) (lf 13892706439)) (node (lf 64325524299813) (lf 117653516156980) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810525) (lf 860288695306485802) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 738667311682322444) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7896026202252887867526) (lf 1116971880478834704) (lf 115462009143366) (lf 7896026202252887867526)) (node (lf 1564735) (lf 1135030259721961536) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 990895278490615868) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 765693307493105684) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 12214255668) (lf 1564833) (lf 1564833)) (node (lf 13490512069) (lf 9298276025712291807322) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416036) (lf 852031) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 8117369123332002562084) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 107763145932836) (lf 1138823)) (node (lf 1319057) (lf 131953610063926) (lf 1319057) (lf 1319057)) (node (lf 129206509461643) (lf 882810539452432392) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 5460866824533992112136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13490069641) (lf 3539313) (lf 101167015591986) (lf 13490069641)) (node (lf 11142328850567594819598) (lf 95662612316206) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 1004423673115541524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 107761266884616) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 123156241842252) (lf 8117450201319434911804) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1080963973643763766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 860290894866645042) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 8707709956493916209164) (lf 1056887) (lf 1056887))) (node (node (lf 3959644179) (lf 819738698689445912) (lf 120960372670546) (lf 3959644179)) (node (lf 1663171) (lf 9298167929425630068808) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 107764958167108) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 7453367392674450538516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 9002956954059747770404) (lf 4630618117)) (node (lf 1315106070263537698) (lf 14362001472) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12249124496039062568972) (lf 1098983321566609416) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1990771) (lf 6567707497755597504520) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 3539325) (lf 9002920932959310135346) (lf 13624369291)) (node (lf 63225878454323) (lf 1008906378532012084) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116164807) (lf 882810541331480612) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200461496) (lf 8707854069482969071624) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1220629) (lf 9664364560) (lf 134153036005436) (lf 1220629)) (node (lf 136901614297241) (lf 900822185156345914) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214564941984) (lf 1062954527366152242) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 8117513225325939146764) (lf 2056431) (lf 2056431))) (node (node (lf 14832607387) (lf 900803493190172696) (lf 1098999263142936668) (lf 14832607387)) (node (lf 47834058006599) (lf 1135026961187029068) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044872) (lf 1062958376529264710) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178789) (lf 945837292588253204) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3293533) (lf 7231952430489609371686) (lf 2617319431)) (node (lf 12282290311) (lf 14362001484) (lf 12282290311) (lf 12282290311)) (node (lf 15101190289) (lf 1004423672578670604) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 738665112659066888) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 1335360) (lf 846777891995222072) (lf 3154255887)) (node (lf 33538661834773) (lf 136347495432244) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139091) (lf 1062954526426628132) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 8707529812508821061644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 79169937997840) (lf 9002956971651933814852) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 131948912148544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1004423675531460664) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 7231862348601457147924) (lf 8658034785) (lf 8658034785))) (node (node (lf 990895282853150860) (lf 8855446045267516456984) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 118210990497927) (lf 1008926169741606996) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 14966997074) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 8117315080136474017828) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133315338247) (lf 3178857) (lf 129753513033766) (lf 40133315338247)) (node (lf 10994736881380318601250) (lf 16912449620) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63227623530515) (lf 1004406080929234964) (lf 63227623530515) (lf 63227623530515)) (node (lf 136355885498596) (lf 6936804508817045258248) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9346855575561) (lf 15033172035) (lf 9002920936257845018680) (lf 9346855575561)) (node (lf 1499191) (lf 138546787221556) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 891817740988891178) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719085) (lf 6789149493632830849036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598996) (lf 10200973336) (lf 129755660517446) (lf 10330428900450345598996)) (node (lf 516143) (lf 963880277192048712) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1062972120223285308) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 7305712375291212873748) (lf 3227907) (lf 3227907))) (node (node (lf 1564827) (lf 622644) (lf 1564827) (lf 1564827)) (node (lf 110514207752328) (lf 1564767) (lf 110514207752328) (lf 110514207752328)) (node (lf 138554573168868) (lf 15839256684) (lf 138554573168868) (lf 138554573168868)) (node (lf 3408193) (lf 6936804524210208047140) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 9002839860469435924516) (lf 155653)) (node (lf 1564815) (lf 15033172020) (lf 1564815) (lf 1564815)) (node (lf 50032947060747) (lf 666607518017028104) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584210991) (lf 16376389748) (lf 7584210991) (lf 7584210991))) (node (node (lf 84122371432583) (lf 3244397) (lf 6936804527508742930474) (lf 84122371432583)) (node (lf 129205167022219) (lf 136354072559706) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222141603906) (lf 909832138022010900) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 8707691939896383438856) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971768328) (lf 5637693492) (lf 129754720993336) (lf 1224996691971768328)) (node (lf 101717107957927) (lf 138546787287092) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057741) (lf 11409285162) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224522429) (lf 9002812825677532119052) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101715094462613) (lf 10201169944) (lf 115462277578826) (lf 101715094462613)) (node (lf 11806492703664705601592) (lf 1135017065582264392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443613413) (lf 1004411581708681284) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 9002812830075578630164) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3342667) (lf 7453376408669798318116) (lf 1597579)) (node (lf 1335331) (lf 12482871354) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 945860934235734024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 7231754255613330292744) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2885787659) (lf 3252619) (lf 103366038880306) (lf 2885787659)) (node (lf 16040452263) (lf 819750793988456494) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 1062972117538930708) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 108860778528776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 684626312492679184) (lf 8117459208518689669180) (lf 5570453523)) (node (lf 66524279136309) (lf 100061195894838) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 891817741525762098) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 8117450174931155845132) (lf 1007711) (lf 1007711))) (node (node (lf 1794203) (lf 981868287690702872) (lf 8707854110164899299410) (lf 1794203)) (node (lf 97926090784102505085681668) (lf 1135020364117164108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 1098986074036666436) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 8707745989688981749780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 990882084955062308) (lf 10000343173)) (node (lf 1368103) (lf 16912449600) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 860288693293219852) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 7453151213295266594824) (lf 8255332403) (lf 8255332403))) (node (node (lf 42332338626565) (lf 1335363) (lf 129754318340146) (lf 42332338626565)) (node (lf 133603213631667) (lf 900822184887795764) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 1004413778584485924) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 6124985642184786214924) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836929063844724740) (lf 136349106503696) (lf 108864805060676) (lf 10182836929063844724740)) (node (lf 67623924949035) (lf 109956263641152) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 882810542673657912) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 134149814779916) (lf 2023615) (lf 2023615))) (node (node (lf 14832377997) (lf 1116976278525181976) (lf 14832377997) (lf 14832377997)) (node (lf 47834057990151) (lf 1135043453861691468) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 13557555274) (lf 8255266891) (lf 8255266891)) (node (lf 3326245) (lf 129752305074196) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 103365233573926) (lf 10134560903)) (node (lf 11208532105) (lf 16912449612) (lf 11208532105) (lf 11208532105)) (node (lf 131956429406408) (lf 1099000914021089292) (lf 131956429406408) (lf 131956429406408)) (node (lf 68727597867061) (lf 7305676339897124077576) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956875) (lf 1335372) (lf 7748515317645549535288) (lf 9731956875)) (node (lf 33538930286629) (lf 963880277192015924) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855819) (lf 12819152934) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 6789140486433576091660) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282175639) (lf 900799095949033488) (lf 990899677141106756) (lf 12282175639)) (node (lf 35738222026805) (lf 123151745450048) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925315) (lf 882810542942093372) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 738671709728833556) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 11677564974) (lf 188431) (lf 188431)) (node (lf 8486466154191170060422) (lf 1135039055815114836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623630630988) (lf 1062964968028889170) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424565) (lf 765702103586127908) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 103365099356196) (lf 155659)) (node (lf 2214797329) (lf 12214337590) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385855918146) (lf 860280996443275272) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 1062972122370768988) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490004103) (lf 3285391) (lf 891806191687614506) (lf 13490004103)) (node (lf 1053944578863022218) (lf 138553498501216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 945837291984273428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 103363220307976) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 123158389325876) (lf 1062950674377801784) (lf 9731940489)) (node (lf 100617327796375) (lf 1080987063388209204) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043788) (lf 1062954526829281322) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 139104127525053) (lf 101164465455116) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101715094446217) (lf 123155503644696) (lf 129755928952906) (lf 101715094446217)) (node (lf 1597507) (lf 1008916274136907848) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 945863686705791044) (lf 16443547813) (lf 16443547813)) (node (lf 3260681) (lf 101165002326036) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3408207) (lf 9002902910864219226148) (lf 1089541)) (node (lf 417827) (lf 123157785346106) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 14966390792) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194349) (lf 8117197971152999383048) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 3506553) (lf 7305793456577180106802) (lf 9597722763)) (node (lf 1433745) (lf 900815588086579246) (lf 1433745) (lf 1433745)) (node (lf 64327672045589) (lf 765702102982148132) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 115457848393736) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161191059) (lf 95667175669776) (lf 8707773033276978577468) (lf 14161191059)) (node (lf 35737953542169) (lf 8265105215404137693238) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088922204) (lf 12819251250) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 108861046964236) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 1134990677303001112) (lf 14764802140) (lf 14698111115)) (node (lf 125907571875973) (lf 131948912214092) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 945864779774967878) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 9002902902068126203924) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 1098968476817358884) (lf 11074117765)) (node (lf 56628540137479) (lf 119860189937736) (lf 56628540137479) (lf 56628540137479)) (node (lf 16040714439) (lf 1004410478438940684) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 9002677715489687502856) (lf 16443662547) (lf 16443662547))) (node (node (lf 1207006482650996746) (lf 11678277678) (lf 1098976173398753330) (lf 1207006482650996746)) (node (lf 1089973376418857106) (lf 109955995140148) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 11006369828) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 7231790286609372577804) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876947) (lf 900799095143563280) (lf 111063828348996) (lf 10268876947)) (node (lf 138001394393267) (lf 1080973869248479296) (lf 138001394393267) (lf 138001394393267)) (node (lf 942115) (lf 1004418177973239864) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 1062926485121990668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832607381) (lf 83568521478168) (lf 14832607381) (lf 14832607381)) (node (lf 98531217785703672605851654) (lf 1135020364117213262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 1062960575552520266) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 1062930883168501780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 107763280150566) (lf 13355835527)) (node (lf 1515685) (lf 123159127523406) (lf 1515685) (lf 1515685)) (node (lf 1080987069697294480) (lf 1004393986301149204) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 112434528969722038816768052) (lf 6936777487219280986120) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 1335380) (lf 8707746009480191049784) (lf 11745222795)) (node (lf 64325255864357) (lf 1135017065582231604) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675162) (lf 1062972118746890278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 7453223273088327909388) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 981863889644388368) (lf 1098986069003403332) (lf 12282159239)) (node (lf 1423205656064114740) (lf 1117012562409111616) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8929278100447367282850) (lf 12819333180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 91269397528596) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 123156980039726) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 8855446081551400173658) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 14765514844) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522871) (lf 7305712384087305895972) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 7305793448880598712356) (lf 1204357)) (node (lf 6509830161) (lf 12214501430) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 828737104602660872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 134153237332072) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490004101) (lf 3457393) (lf 134151828045866) (lf 13490004101)) (node (lf 61026049810471) (lf 819750793317351470) (lf 61026049810471) (lf 61026049810471)) (node (lf 981902380672499858) (lf 14966489108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 9002857859474782650376) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715081) (lf 109956800512035) (lf 7453367414664683094076) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 100060658925622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 1099000916034355242) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 7231970430594467725324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 828746454143238280) (lf 783709901536215064) (lf 1062960569982451786) (lf 828746454143238280)) (node (lf 680003) (lf 8043744296414825070664) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 14966882372) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 103364025614356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 8707773020082839044132) (lf 4630585349)) (node (lf 1466531) (lf 622656) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 74773770788872) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952557) (lf 6051198663690790535176) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476787339) (lf 3391869) (lf 108863597101106) (lf 11476787339)) (node (lf 1466419) (lf 100060658843700) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1004403882979688484) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 9127657480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 109960827043856) (lf 120958896275516) (lf 14161240211)) (node (lf 11511308765289750364184) (lf 900822184887844922) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1585337444088922144) (lf 1004423675128807474) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 8707773006888699510796) (lf 2105567) (lf 2105567))) (node (node (lf 14832328853) (lf 8264961083723387158552) (lf 16375513192) (lf 14832328853)) (node (lf 1026930679425286276) (lf 1008923970718318668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860044900) (lf 1004423676470984774) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 9002920916466635718676) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3178845) (lf 97867675353126) (lf 13221798021)) (node (lf 12282355879) (lf 138551887888456) (lf 12282355879) (lf 12282355879)) (node (lf 16174932169) (lf 9396019212) (lf 16174932169) (lf 16174932169)) (node (lf 16846315731) (lf 7305649318299359805448) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940485) (lf 12215148598) (lf 7748479288848530505784) (lf 9731940485)) (node (lf 31339638579221) (lf 119852807749684) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 990896932388569124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 81373255860236) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 1134986279256490000) (lf 115461874925636) (lf 1677910035)) (node (lf 138001260109995) (lf 5637767232) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 14966784056) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 6567779561946705330196) (lf 8658067553) (lf 8658067553))) (node (node (lf 990895282853200020) (lf 927825091759816728) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 127007486189767) (lf 9298276019115222040654) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 6936723459416915230756) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7305658333200028598407) (lf 3260771) (lf 8707755006783841157158) (lf 7305658333200028598407)) (node (lf 101166211170440) (lf 15033172052) (lf 101166211170440) (lf 101166211170440)) (node (lf 63227757764691) (lf 860285395295158292) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982863588) (lf 801715507442368520) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892968591) (lf 14631329882) (lf 111063023042616) (lf 13892968591)) (node (lf 64325524299797) (lf 119852807847988) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555817045) (lf 1004406082405629994) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 8707601870102859120652) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253401) (lf 1134986279256752144) (lf 8117513257211776352326) (lf 1253401)) (node (lf 532543) (lf 1135043453861691456) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1004423675799896124) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 6789203541226405904404) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 12482723892) (lf 1826977) (lf 1826977)) (node (lf 110514274869385) (lf 9150666047623862812768) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957302051044) (lf 1564776) (lf 131957302051044) (lf 131957302051044)) (node (lf 3277117) (lf 801730900605157412) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 8117450188125295378468) (lf 1204359)) (node (lf 1843361) (lf 136351656640566) (lf 1843361) (lf 1843361)) (node (lf 1053962173398212802) (lf 1004410478170505224) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 6051162634893771505672) (lf 1974385) (lf 1974385))) (node (node (lf 13490135177) (lf 3178869) (lf 8117396152626348228658) (lf 13490135177)) (node (lf 11745452199) (lf 95663149187118) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 105013293416468) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 8117450172732132589576) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 119859854393428) (lf 882808888037507132) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1116992771199598646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1004406082942500914) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 9002857861673805905932) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 83567179104280) (lf 14093713490) (lf 6107389979)) (node (lf 1728707) (lf 9298276015816687157320) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 107759119622212) (lf 7986798631) (lf 7986798631)) (node (lf 3440913) (lf 7748515297854340235284) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 120957285662756) (lf 2483200005)) (node (lf 1315106069256880132) (lf 14630469696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249124504285601153036) (lf 1099000913752653832) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679251) (lf 6789068426640514777096) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 3359103) (lf 115460666966066) (lf 13624500363)) (node (lf 63225878470707) (lf 1080963973643681844) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211661586583) (lf 1004410480049553444) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 9003001974662858768392) (lf 8389615731) (lf 8389615731))) (node (node (lf 29138736029715) (lf 117657408552976) (lf 990895279094595644) (lf 29138736029715)) (node (lf 16711622809) (lf 9298059835337991585850) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 1062972119552196658) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 9002956940865608237068) (lf 2056415) (lf 2056415))) (node (node (lf 10805747853) (lf 83567984508952) (lf 9003074078436385194076) (lf 10805747853)) (node (lf 56630151028807) (lf 1080987063388209228) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860028488) (lf 1062958370959122502) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195173) (lf 8707809040083765051412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3342685) (lf 101166210285606) (lf 4764803079)) (node (lf 15503646887) (lf 14630469708) (lf 15503646887) (lf 15503646887)) (node (lf 16175079625) (lf 105012756545548) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867123) (lf 8707601867903835865096) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 548928) (lf 8707709980683172020280) (lf 5301739535)) (node (lf 64325524299827) (lf 138546787123252) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439131) (lf 1062972118612672548) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889492541) (lf 9002677717688710758412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838659603) (lf 79170474868752) (lf 120959433146436) (lf 5838659603)) (node (lf 9224227824150620029082) (lf 136347495530560) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 105015709335608) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 7305649324896429572116) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 11677368366) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 1135026961187029076) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1004423677276291154) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 8707610890496253411364) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 134151559610406) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 123159664394326) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 882810540257738772) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554908754148) (lf 7231952413996934955016) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 18143082815497) (lf 16107462768) (lf 115461069619256) (lf 18143082815497)) (node (lf 31339772796967) (lf 113255335444532) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 909832139498405930) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 6936723446222775697420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428896601853558792) (lf 100065759117336) (lf 134153707094086) (lf 10330428896601853558792)) (node (lf 1564859) (lf 981894675969966152) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 1098983325056270396) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 7453286327881157722132) (lf 3252619) (lf 3252619))) (node (node (lf 1826971) (lf 13825065012) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 860264503768612872) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 15838576735) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 7231952429390097743908) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7231970443788607258660) (lf 286725)) (node (lf 1826959) (lf 16107044916) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 1004384089891045384) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 120959097700444) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731907719) (lf 3260781) (lf 101166478721066) (lf 9731907719)) (node (lf 837765199679471754) (lf 138553095848026) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102157552558725185994768402) (lf 909808494965243924) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 9002839845076273135624) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 13086916660) (lf 134152767569976) (lf 9731956877)) (node (lf 101717107957911) (lf 1008926169741606964) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556749) (lf 14966669354) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664527069) (lf 6936804511016068513804) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101715094462601) (lf 113259898847256) (lf 8117513259410799607882) (lf 101715094462601)) (node (lf 96718788228421268288241696) (lf 927851480038883400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 909834889686761540) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 6936804515414115024916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3391821) (lf 108862657576996) (lf 1335443)) (node (lf 303139) (lf 113262180548666) (lf 303139) (lf 303139)) (node (lf 51132458688581) (lf 945830694914506760) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 7305541231908302716936) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033271307) (lf 3375481) (lf 8117414167024857743410) (lf 5033271307)) (node (lf 16040452239) (lf 9150404811357684154414) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 1098983322371915796) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872496543863466164280) (lf 9002902895471056437256) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 7379382255796850196496) (lf 891816087292264508) (lf 10134659219)) (node (lf 35737953558553) (lf 981884780365316150) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 909832140035276850) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 882782499758440460) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 1008889885857579032) (lf 9003002015344788996178) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 117653516222540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1099000917779185732) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 9002893894868871446548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 8707854084876131860516) (lf 11074084997)) (node (lf 30239724199943) (lf 13422395464) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893198023) (lf 1004403881369075724) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 81372987424776) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206973497100812292) (lf 10939924496) (lf 134152364916786) (lf 1206973497100812292)) (node (lf 837769598262853778) (lf 102260219002932) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553853078) (lf 945860936114782244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 6272559594774731063308) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981044251920580612) (lf 138548129792016) (lf 8117459212916736180292) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 109956800512064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 1004410481391730744) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 990868890815528972) (lf 1958111) (lf 1958111))) (node (node (lf 14832607393) (lf 900803493458673688) (lf 14832607393) (lf 14832607393)) (node (lf 56630687883271) (lf 981897974504915022) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 13556768842) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 134150351650836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 8707709970787567370278) (lf 11208302727)) (node (lf 1515687) (lf 13825114190) (lf 1515687) (lf 1515687)) (node (lf 123159128375440) (lf 860277698713649172) (lf 123159128375440) (lf 123159128375440)) (node (lf 66528305913909) (lf 93467615510536) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956871) (lf 1597516) (lf 107764488110136) (lf 9731956871)) (node (lf 33538930286613) (lf 981894675969933364) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410684874907) (lf 11140849702) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 6936714439023520940044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429659287) (lf 9150485859658302554128) (lf 8707854102468317904964) (lf 14429659287)) (node (lf 68723839311931) (lf 131948912214080) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 891817742196850748) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 8707601874500905631764) (lf 17249050865) (lf 17249050865))) (node (node (lf 778263) (lf 113261375242286) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 1135043453861691476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 1062972121699680338) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 6789203550022498926628) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 8117414159328276348964) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 109963377180726) (lf 4362346521) (lf 4362346521)) (node (lf 99739700883462732043010058) (lf 860285394489851912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 1099000919389798492) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731907717) (lf 3375473) (lf 111062083518506) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 136355548954736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 1004418175557320724) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 8117414143935113560072) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 138546787147828) (lf 1098979471933636664) (lf 9731940489)) (node (lf 135801968418983) (lf 1135030259721961524) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 1062942977796333610) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 8117396131735627300876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6789122479188201341064) (lf 131951596797976) (lf 134153975529546) (lf 6789122479188201341064)) (node (lf 565315) (lf 1080973869248577608) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1004418178778546244) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 8117396136133673811988) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3440975) (lf 111061680865316) (lf 872488965)) (node (lf 1351843) (lf 131953878499386) (lf 1351843) (lf 1351843)) (node (lf 51132458688525) (lf 990896930509520904) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194349) (lf 630578721601978376) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403029131) (lf 3539321) (lf 107764085456946) (lf 10403029131)) (node (lf 1974447) (lf 7600959373956556062766) (lf 1974447) (lf 1974447)) (node (lf 64327135043605) (lf 860285396368900132) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 8117513223126915891208) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 9664102416) (lf 9002920938456868274236) (lf 12013723795)) (node (lf 66524816023605) (lf 9298140897932261146678) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348640) (lf 11946156082) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 891789699013197836) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 819738699360550936) (lf 129757136912476) (lf 14698373275)) (node (lf 125357748953282) (lf 136347495596108) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129454243913) (lf 13289119814) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424537) (lf 111060607123476) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 9003074047650059616292) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 123158724870216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165199) (lf 1004411577950584844) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 6567779555349635563528) (lf 16443662515) (lf 16443662515))) (node (node (lf 1207006482449645572) (lf 1335348) (lf 9003074055346641010738) (lf 1207006482449645572)) (node (lf 8929061901273685835922) (lf 5100798004) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 12819136548) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 7305577262904345001996) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876933) (lf 79169937899536) (lf 8117477227315245695044) (lf 10268876933)) (node (lf 103916399583387) (lf 1117002666804314176) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 12348547128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1098955282677825548) (lf 2105473) (lf 2105473))) (node (node (lf 14832607373) (lf 981868287690899480) (lf 14832607373) (lf 14832607373)) (node (lf 98531217821732469624815622) (lf 8043744299713359953998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1062960569982378058) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 1098959680724336660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 882796793409601574) (lf 11208417415)) (node (lf 1351817) (lf 136353267253326) (lf 1351817) (lf 1351817)) (node (lf 131956429357200) (lf 860280997248581652) (lf 131956429357200) (lf 131956429357200)) (node (lf 112434676543674628493180980) (lf 7231925392399170682888) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706443) (lf 14362632278) (lf 9002893914660080746552) (lf 13892706443)) (node (lf 64325255864341) (lf 113254932774964) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029609626) (lf 860285396771553322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 90169349013516) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 1008885487811264528) (lf 9003074065242245660740) (lf 14429642887)) (node (lf 16980091067) (lf 1135026961187029056) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 12617244732) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 747678908983590932) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 136351119769646) (lf 1319063) (lf 1319063)) (node (lf 57729259986953) (lf 9150593986731289870426) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091621) (lf 14764728412) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277113) (lf 7453286336677250744356) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 7453367401470543560740) (lf 1335429)) (node (lf 6510092321) (lf 117659958689846) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 1004403881100640264) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 1099008064269221996) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268844169) (lf 3482023) (lf 1098971775352242218) (lf 10268844169)) (node (lf 11142112669538808283150) (lf 95661807009838) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089988771729391762) (lf 990896931314827284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 7453367386077380771848) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187977) (lf 5637767203) (lf 7748515319844572790844) (lf 1187977)) (node (lf 9076653869361651925158) (lf 100061195796534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295962) (lf 860288695843356722) (lf 138553499295962) (lf 138553499295962)) (node (lf 9335178535360133824700) (lf 7453331359479384997900) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 828750302635278472) (lf 783709902341521432) (lf 1098989367538286666) (lf 828750302635278472)) (node (lf 1614019) (lf 8265105225299742343240) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 9002857866071852417044) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 115459727441956) (lf 1409392645)) (node (lf 1351717) (lf 13825065024) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 1062954524547579912) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974509) (lf 6124985639985762959368) (lf 1974509) (lf 1974509))) (node (node (lf 13624270987) (lf 3416479) (lf 9002902918560800620594) (lf 13624270987)) (node (lf 32439284441139) (lf 100061195714612) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672278) (lf 860290893927120932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708437688) (lf 129751499767816) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161436819) (lf 9664299024) (lf 12617318460) (lf 14161436819)) (node (lf 12416639129) (lf 102260219052090) (lf 12416639129) (lf 12416639129)) (node (lf 17248821469) (lf 105015306682418) (lf 17248821469) (lf 17248821469)) (node (lf 2105535) (lf 9002920912068589207564) (lf 2105535) (lf 2105535))) (node (node (lf 12684845197) (lf 8855256894083166552088) (lf 134156257230956) (lf 12684845197)) (node (lf 125357547602052) (lf 1008926169741606988) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040712) (lf 108864469794886) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490079) (lf 115458653700116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3244381) (lf 8707664934791293583398) (lf 7231862348606289805445)) (node (lf 11745419399) (lf 13825065036) (lf 11745419399) (lf 11745419399)) (node (lf 13893181585) (lf 14966423564) (lf 13893181585) (lf 13893181585)) (node (lf 16846315699) (lf 90169080578056) (lf 16846315699) (lf 16846315699))) (node (node (lf 79174300680324) (lf 12483584058) (lf 103366441533496) (lf 79174300680324)) (node (lf 64325255864371) (lf 123151745286196) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 990882084351082532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 8117234002149041668108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 819734301314039824) (lf 8117513256112264724548) (lf 1677910023)) (node (lf 138001260109979) (lf 119852807848000) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 990896933730746424) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 6789140490831622602772) (lf 8658067521) (lf 8658067521))) (node (node (lf 990895282853200012) (lf 8265123213309972791320) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 113812943986823) (lf 981902372551442516) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 14094426194) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 7305658340891777351716) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3309923) (lf 9002920926362240368678) (lf 1122313)) (node (lf 1400875) (lf 16107044948) (lf 1400875) (lf 1400875)) (node (lf 47834460741651) (lf 801722103908155412) (lf 47834460741651) (lf 47834460741651)) (node (lf 1135043461982863588) (lf 8707664918298619166728) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7600842263877932630150) (lf 15033172003) (lf 8117477220718175928376) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 123151745384500) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555817037) (lf 882810541734133802) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180221) (lf 9002749775282748817420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759285257) (lf 8265123208911926280208) (lf 120959567364166) (lf 31337759285257)) (node (lf 516155) (lf 927851479636213832) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 105015977771068) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 6936777493816350752788) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 524340) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 9298276029010826690656) (lf 13490512009) (lf 13490512009)) (node (lf 138554573168874) (lf 852063) (lf 138554573168874) (lf 138554573168874)) (node (lf 3350935) (lf 8707664933691781955620) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 882795693897973796) (lf 1597575)) (node (lf 10805780625) (lf 138550679928886) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 891817738707189768) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 6567671468958578475016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7379382255801213173892) (lf 3277173) (lf 9002839868166017318962) (lf 7379382255801213173892)) (node (lf 11745452175) (lf 981880382318608430) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 81370840555540) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 882780300735184904) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 83572547584016) (lf 8707746011679214305340) (lf 3422724115)) (node (lf 1515577) (lf 1135007169977516086) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 882810542271004722) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 7305793435686459179020) (lf 1056863) (lf 1056863))) (node (node (lf 1269907) (lf 900803493190074392) (lf 129756465823826) (lf 1269907)) (node (lf 1613893) (lf 113255335444556) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1062957277017636932) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 107762072190996) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 11006705700) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 15033172032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12249124504285601103884) (lf 1004384090159480844) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679219) (lf 6936642379230459625480) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 9002956961756329164850) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 1116992771199516724) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 891817740586237988) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 1098953083654569992) (lf 8389615707) (lf 8389615707))) (node (node (lf 46730922074131) (lf 119856431841296) (lf 8707854098070271393852) (lf 46730922074131)) (node (lf 136351858475160) (lf 8265069188806141919290) (lf 136351858475160) (lf 136351858475160)) (node (lf 876645) (lf 1098983324385181746) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 120955675049996) (lf 2056383) (lf 2056383))) (node (node (lf 12684894357) (lf 83568521379864) (lf 1099008059235991656) (lf 12684894357)) (node (lf 43435608825863) (lf 1117015860944044108) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925227) (lf 1062972120894373958) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 9002956945263654748180) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 8707691956389057855526) (lf 4764852231)) (node (lf 15503515783) (lf 15033172044) (lf 15503515783) (lf 15503515783)) (node (lf 15101141137) (lf 1062926485121916940) (lf 15101141137) (lf 15101141137)) (node (lf 66528306159701) (lf 9002749773083725561864) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301723147) (lf 1597504) (lf 9002857885863061717048) (lf 5301723147)) (node (lf 29140480991253) (lf 109956263641140) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139083) (lf 1098983323445657636) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 6125057699778824273932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 1008885487811166224) (lf 13154189380) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 138546787221568) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 1062954527768805432) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 7748371182666264117268) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 100067235512366) (lf 270351) (lf 270351)) (node (lf 8486466157489772093634) (lf 1080987063388209236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722712141) (lf 115461539561554) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162419) (lf 9002758795676143108132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 1098969576328986662) (lf 79791760533807327459983364)) (node (lf 10994736881380117200906) (lf 131955757547606) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 882786897200971796) (lf 50033618214931) (lf 50033618214931)) (node (lf 138555110105316) (lf 7305739390291907379208) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1224988445433233416) (lf 16644333688) (lf 9002956965054864048184) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 119852807913524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 909820589593149482) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719037) (lf 91268860657676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330428900450345598984) (lf 102264782405656) (lf 9003002008747719229510) (lf 10330428900450345598984)) (node (lf 1564855) (lf 1008916274136842312) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1099000917242314812) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 97866467393556) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 688180) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 630578720997998600) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211051) (lf 15839518828) (lf 7584211051) (lf 7584211051)) (node (lf 3473729) (lf 7305739405685070168100) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p34994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35446aa823f05ee0bcc1708f8d21ae426c166834b037e082211ec2290ade163c11e9000a4e7163c800526f803a016403490f124de439c2c391050f761dd443787cf0f8e019c82e82290b2e0e440089235220e15bc2ac855504a60bec93690870b86153c31f909b059e0d0413f80a51e1a49c608680d6a4df1f0c3c1880f0f761dd44098597072248d4883856f0aae15541f583cf075212d4251849721f949b62a9855900d243c42cb806720ba1eec3ba87c700b208a41288291051549a617992678dc219ba91ac56f0b0a16342c591052002439c1c7804124ce49a493687bd0f8648d43bc87830a8621f440783a70bbe16da936c58d2002162c873804124d715bc8e55269a4ce1634800858b21ce01041138585220a15bc2ab855107d20fac1f890f11d0201a41f1844721ea170491a823ca4cf1634800858b21ce01041c78585220a15bc92e9267074e15261f48548a4cf1634800858b21ce01042b79265901e1e0c931c7c323954976214843724b743d40598f0ca46b1f0c3c1880f0b1a40042c590e700820e3c2b7925b1f1a49741d38433086e48d2930c42124bf110422390f10b2e01741e6525d8b16439c88185590aae15446a88d5507d20fac1f890f11d0201a41f18045089e00ac90b8189022a027a92dc7c30f06203c3dd8775103e1634800858b21ce01041c791030ade155c2aa85511aa2355492d90f508520eac1d384a507d20fac1f890fd21e23a0403483e307ca12f4220844f0822103405384cb1e1a1264021810f026a027c10c8208a4b7162c87385570aa6497492d8422a4bb1634800858b21ce01041c791030ade155c2a883a907d20fac1f890f11d02111c03483e2a4b712942559258907b20f425684a724b3440426c90fc907b20f444f92270cde1b7c88052578bba08b42b7865b0c7e16442a792558b32494e131905ca48f1a740b88318a3a315642aa8349059915262a4924721e91526881925323a2203c3c187c3100e1dd440f838f0ade154405080250036004c6a88d5507d60fc48788e8107c60f9422080ef082215242e385c1210e441405c85890b0a40048838117013e059c11f820905ee06247c652539aa2355401d803f006a3c347c68e81247302bc91c51d1871e15bc2a880a1004a006c8e891070b0a16348829103200217041f590f107c61104208881f0eea49463dd91caa3a30e3c2b783ab246212a42518f8d220243f492880250aaa008424c81ad092e154400d8d511aaa0f8c25e80ef23a1494687883eb2205493e87e924b89b21262924c22b0aa202842c7858d0b12439c8819107220a0e3c2e1924b1e1a02cc87a924f074e201c3ba881f0826104426584412491493e05990f5015e0e3c0508025003635446aa83eb07e243c474083e3247211047c684112462493640f88b1100d492e881858f21ce1544012801b148e0fac87883e3088e006c881858f21ce291c2a8802507d643c41f1844f018209dc0d080bea493154400d802507c643c42aa88070eea21bc010858d2206441c2cb854f0c7a4902923c551004a006c88183eb21e2491622383e2a4870b3484d5241893243f291fc02500260ec291ec26f200148ee01d822b0b0608f291cc01b002602b40879233013d48de1c792311f1a0e8c1d384a9007648d688081cb1e1948ce0c48183041148c62bf803f095e0eaa917c5690aaa0eda916c4a70242052a915c58105ee0902914c69d02e21312913c4cb09b243f41ca863d0242122a912c7c1244722343d35221809e0eca90fc7b110d622b290ec6c909d91f361cd87cca437170421685ea8f9b176405e8420800f001c00287cca43302c414e828aa42f04a40938208a41b166490685b9241348243e347198a52186422847178e2e1cbc38c51df846a477a3e6c63f057d1e1e3c387cca42b1f2c40dc85f103547b68f687cea42722fc44752119162207a907c7751025483600380010b3209428fcc007000a0b748fc520b90264826458887aa40f22c43e752058b0e0eda901c167041148063bf883ca3ff165c1e651fd805a47d28fdc77910f919ae2dc85450cd547e61a1863f058120563bc8814a3ef0e5c1d851f58b1e479a8f9c397076947c61cb83b6a3df17ac40f91ed9162220a3e4c8b30f9147ae1cb858b076d47a645887c68fc31f843e8c8a50fa1479e1178242a3cb04148f1c8670f3f225c3cf45fb82d605bc01545f78bf6154c2fb4b1d82da05a40154a2d82c6058401549c58d92069427649b981b6040a1c4c375071119fe09582ca811f021c047802a8cf319fc2aa8678935f26e44e28331064a26ba4e2c9b9163a0c8c4e249b9865e0c8419689b89457478c1b28a2b145a13d451451e3947228f427a8a3ea3c3439c24e90fca3bf04ac32782caa3bb07bc0fb81d6a3b708640b28196a3b306840d28422a3af475c87c843721c5475e218842b21d9475621b9114a3a71cdc39a81b523a3070410451cf83e207e40eb51cd87d60fc475251cb844e08f284fd09f239a472a780cf011dce0b8478e51cda39a404c16990aaa13f427c17482d105ca3fe28e6c2d705da3fa28e5d1cb213f427c16e82f31fcd427e80282d9213d472e7fd909905c2437a8e4c06b00de08228e3c04f076d47168e291c7005e00cc76151c7a38a38d401c8e1aa38b00c401b803d1c39470e8e18f43086a46ba8e1c43708663cfa8e0c217070d) (ReplayFast.packedGroup 6 0xb2c84d48838452494a40fc56f047a3a042a483f521ea0e4c2c790e707e216248828429074e20243bc887d24aa16e22a4c035006649cc87343f587ea155c2a98549072243c4223842090271d9c387454987ea08f4740856f0aae154c2a490e70b1e400421091cb0f761dd4409925f088e0fbc878477fa4de1efa2a4d235220e0fd411e8e8107e2152440387751026155c2a992608a9315bc2ab8553075212a4251925908450fd611e8e81246a441c2b7802101663c3401783f521ce0e3c1f88549246e0ea491391f92201152611e8e8101663c34017856f101e1e0c3e18549220a16248e590008a93201c3ba886f0f9e0fd4873838f017a421c11580a1004248d488385c3247e495c84d43f5847a3a040598f0d005e02f4843822b0042006c91a91070ade155c2a8858f0b0e400488285c323961eec3df87750efa21bc44283a322020fd487e83950c7a153c2cb90f107e649121fac5570aaa492a1d1c6df087217aa11ec23d07460fd487343a38746440411e9227073e1dfc92043a3a46a441c1d1863d21fa08f401085570aaa152487a80b323f21364786849b007612d491a91070c7a43f426c854b0a8a15bc2ab8553083a110422390f107d60ea41e487a7a41e201a2a4d235220e0e8c31f909b0a9a151c11e80a1004215bc2ac85550f4e3c3405890870a9210a4882858924da40040e790d725061eec3ba87cf1105152611e9235220e0e8c31e90fd0a96151c05080210ade155c2aa8549246e201c3ba881f0826132c24c5241a46a09bc2c8523f8ab2155444147a7873e48d488383a30c7e426c2a6854b0a8e151411e80a1004215bc2ac8555085615243bf92370b22201c3ba87cf0f4e421c441c27f06820b323d3c03b24f50e8e11e83a3220a161c87387a71106421c05880bd2509489e21a842724b5220e3d383a3220a162480082270b0e439c936823d0142008491a91070ade15642aa888321ae4a0c3dd87c30eea1e0c3e7880f244e3c3405990f50b8e09fc1a083432485489e3d383a3220a161c873838f24da08f40109235220e15bc215843521ea440431b811723f20ea41f483eb08d2111c87851f98aae1554251924e9107220c7868435220218dc8e8c70d0bed220e05990f5084e073c88047a7874644143bfc56f246a441c11e858721ce152491b880f0f061f0c2c4900124da472a1d1c23d246a441c2b7877f2002163c873838f24ba152491b88070eea21bc1d190f5017a02cc8438f0d0456170c01d854f0b2e49241fb90f08747170411e877f2002163c873925d071e0284010801b246a441c2b7881f10de1044220888321e2165c1f5854f07461e9c86b86e10bd5220e2ab855107ee0f8a3d3c22b045a421c8e8909a87470e3c05080210ade155c2aa8883110a1dd43be881f1016104c1d184cb094649023bfc5dd047a48d411b859107eb0fe491f43b1910622c4437423da46a441c2b785590aae154c8fc826f2002089c91387a721ce161c024910500560ec47c6803d107a09a482e8599047a1eec3e087750efe21bc1fa927d872617042a743f587ea43d241ec63d0c7e43f409b909a87eb20f421143b1a3f215642ab9235220e09bc80092270f4e439c024802b0236089c2b785530256426c31f823b0f761dd43ef82c1068249f4843828f07620a7482e43b18aa648d488391f904de400491385590aae1e9c8738049005604ac84d811b044e18fc2b7823b0f761dd43ef82c1068249f4843828f05221f1c2cc825100c243c41fa83b0a4fb09bc8008227246a441c8fc85590aae489c3d390e7009200ac095909b0c7e15bc2c3910504761eec3ba812d21fa21bc1ca85c30a9e1664134905c8477089c11d5277844e00e412052278ab2155c17b82e11f1a426c022812b00551e9e93e9235220e155c2a9927f0f761dd441b87a7008601147868f8d085610d425790f52202489c21147a7a4fe1f0c3c1880f0f821dfc3d3927d04de4004020838f23f248d4883856f0ab2155c2a8802b023649dc7c684af075205241f483eb02ea43c404f83e3021e111c942cf0d085643d293bc11b0f861e0c40787bb0eea20dc1c79235220e15bc095812d213643f431f84a309120ea425a9276a4ff09bc8008041044e15bc11f5271808649c293ec26f200201041c78227246a441c2b7927d008a3e3417b9231101e1e0c3e1823ea4fb09bc8008041044e47e491a91070ade15642ab802b24fa203c3c187c3047e0bdc170927f1f194a0e113928185e6090293fc12b213549f61c7923107563e34251812d21f949de2ab855107d20fac1f290f0a47b08640c951f9a47a49b488291f921ae49dc2c790e7007600fc78681c91f1949de91e900100723c34936910523f249dc86b526d8b12161c800804121cd47e69369087247a01a4878859700ce4174032806300b200746a88d5523f249f480051f98b86000c1149235220e15bc2ac855505e608ec3dd87750f8e1f3c3ef825304fe47e417d8341059e426a936c06720ba08a491a91070ade49fc80082f324da08ea93fd23d00ca018c6a88d5524fb163c873803b007e3c347c681b1037a082293dc56f074e201c3ba886f0b1244142a792790c7e1b8484d91d121ad49e61d385eb24eb202c937c8a5110948f69379275247949de03280631aa235540e181b7041149d6033905d04520194031801d246a441c2b785590aaa)) (q (ReplayFast.packedGroup 6 0xe443be522f809e48ba1d9c397076548861cb9220938b144c4e242ab87020aaa228c52908a10a1e1198286851708cc145428984660a22981c39b238d13a629284e8875f0e5c1d744258736109220fc39b083d10761cd841c8cff08d433f431786fe0c5a18dc37f06350c761bf831c89270e74249436186fa0d821acc37d06b109861188260851b08cc14642c7846a0b1a165c2350595126e1ce849a892b0e7424a43e587320f92264c5270991131e29384c6898b149c262431586fe0c5218cc37f06310b3e11a82ce859308d416442cd846a0b32147c233051d0f9e1cc83e687c70e641f143df87320f7a1f0c39907c110861cd842088470e6c2114499873a1262260c5270981130e29384c28a77148c29d44f18a4a13c2276c52509d913ae29284ea89df149427751d987364762972c39925c94b8e19d92e2a56f0e7495b529f84664a7a914c52724511e2e11a878aa48f0dfc923530180a647aa97fc17b25fb21943d7c8ab0f5d4bee01f83a8a5f3157433b484f90d6213a3f4c8ab0fd14bde0d181d0a5eb0ea4979c80f11414bc614f80b505154bbe3d488a0a5db169c35952eb8442065a974c1ad24394b9e033807307f54b9603985a907cd03c607880ed00550ea61c783a8a5c70dfc349816506314b8628d87630a614b7e96f84a709463e7a96fcfb7095e455296ec6c90a261c4a24bc39d092d4b260b392c8a5b7129c8ab52d9895e129c8ac52d7835a039410452d5842e4b0a969c19d0d8611cc26a435b8d960d6a29ac51b0a690ed602483b4a5a3182c304856ca59f0dfc0b28314a34f2194454c8ab11513cde21484371e6d45a67e59169094a469a966c7310e721c3a965c38f007e052475e83a8892f196424b52c98a4e1a641ec84c6a58f32a46f584a51b4d44ce7cb9133094a448224bc137092d4b161fd844707cd4b0e28d87630a6247e41c452c18a4608843b4853a86bb0df41ae52bf83da07dc0c747d58fee1f521dbc055076d4af695a821903ee075295dc12d09314ae681b849d20354ade29285270925168e2d385a30e990afe11682bea56b08640c752b3873a04b424b52b18d960d7240fc767103d4abe1ce8496a55b165c02e85b92557020c954c87f0f1f217c3c752a781b60a6a952c54f04a61e1c43c435f86fa0d7a951c37d0d960d7a950c1a303ad4a7e2ec80bd05194a7628a846ea5371d4433286ea848708bc2c682429e9315d42dc4f358c2e184c2b643a5871e0e92799c22b014a09fa794c3fb089a0f9a56dcadb22be0fbc8a24adb87e20fb48bc49ab93562b6c79284291e912b6e4d58adb084e3ca2790c3f10aea0ea256dc42d13552afe224842493573cd479984331e41266e4d7899b13562acc1998abe93570c9c1958ada933726bc4d5899b0652267294cc7390e5e1ae294bc16709894a561be864b0c9e0d828b3c42f0856459a949c03b25194a460f681f703214a3e11580ab04fd4a1e1179286a51b15ec1d5480f90be203a945c1ed03ee065a944c121007a0bdc253922b244a05223d4c85f0f514a1e0268242a50b1c2c33c527f871e10d491887831d7b20443d5c7f70f553abe7578ebd09463a7293ec433086a38c293dc55b0aba1b5a939c7530d7e178c27f86ed0c4e224645a88b7112149b63ab83868a67146c3af8532a4c315e40199282a4bf481c3dd525da4821d943a6525b873214a429383e6a4b302ac13e47df91621f7a0ccca5f0bc62a320cac19503de066292bc13709350bfe1bc82fea4ab0fd4404509b86ea426a927c035074d492e1cc806d01ea0f9a924c0b3083d49160d281a1083d1f5e45f87d6a487059c0cb5213a42620aa920c6c70d8a15b291fc5d10c3548ee0598420a46f1754210841d00461b342b652358d92144c38a52278166108a8fcc80110d321ac434509b842e0e2a459c04b242e00aa442c6c3033a0d1a441c37d0da6207e304874c8f9f14941be86d50e990ece02983b28f17196409b82ca83b719242b6868f0cf507660ec81ed03b50ec62a783b10bd51e0e17184af023e052a11fc577047d1df62cf8061079d1de610f81968eeb472c2d6c0810a931ef41fac8b30f1508f6881823d0b5a09d411e8e810b5a40042a4856f0ef2161c88291cb0f7e1df444287950f761dd43e783f521ea17041139235220e207c84380ab04fa0a4444186df0dc2440486b81cf0f063c32441c5c10bce17ac30e84311e1a21f608982b2907b044c06b481f847a3a042d690010a9215bc3bc8587220a472c3df877d0f2a0fd487a85590aa6486478687c7814e1e0e21880ce8ef308f474085ad2002089c2a49235220e15bc2ac855521ce1de411f82f705e60b847c690d7213604ac1668349210e48ec0e48f0c8ef308f474090e707e248d42a483f521ea0e4c883856f0f861e0c40783a7075210ac21384af1e1a44040e58f8c8bcb089c3dd880710f608fc1d486670b7116b611e8e810b1e439c1f8854907ea43d41c9856f0b12441421483a710161df444285c10ef216b42f247798ade48d4883823d1d0215241fa90f50b1244142c790e707e20e4c21483a7100e1dd443788090ef221f492982290b3249f432e85b88d771b2c3a646b78d761cc435b45ad91061624882823d1d02163c87383f10a920fd487a83930ade10a41d388070eea21bc3e39235220e15642aa8263103e41742d6805b04a649f417d863f107a) (q (ReplayFast.packedGroup 6 0x178c4c753ef83ae4a840d0828ca387470c8ae53ed87f24ea29f5c75b269b08449a653e9841e0dac3ab832d070d4d663ab86bf09fe4d629f3c37d034608229f2c1a306bd4e2603e9388a7c7095415553b982be4ee29f0c1bf242d4f7e9e0909ea7bb014c0a853db81624f629d8d3b1074d4f662e7828aa7af0dbc9c253d583464ac24acc32112b14f4e327867aa7a307e4978835e911f21d444753cf87ca11423dac7b502014f3610a934502054f169e281a9058d4f2e02d8252a79301f40bf53c58f164f1416453c78bae0a329e2c65709d94f0e022809e910b0adc44253c182560b1a9dfc171098d4ef60b384c6a5271d5494953bb873a0e6c27553b98d160bfa9a9d353105d1ece3d988348f0b1ebc3c253b780b616649364871a3f621c29dac79910214ece191934ea76316e49d7d1fb101148160279204a6eb0df49ba53ad808a49e401553aba2763e542579118a75301248fb53a78f5e1ff41c553a58b4a0f929d1c16503254e860d2851103ad4e7e2a985630cf54e7615885f6a73716248f35399909621929b0d36108854e5e4298862a72b4c6c84d539381ba04029c8d34907514e3e423938d90c214d29c5c19f034200aa9c4c15902fd4e1e32692b28f6b1e7c3da482d90a620b2447c88f0c4d4e160d192a2a707085429a53818b1619ea9bfc7310e721c529bec0cf0bd61e64445537b8d2a1d329bcc3ff26ef181c22153758d9e0d74329c6530e990a663038298a6e701448f353718b724dbe8fd87bca6db18fc437536ba3b211429b4c03b019d4d9e369835ea6cb1b242878714a6c71dcc3dd8240a6c34b4c080535f81b604029aec5cf0511480e2939202a6b71d5c9acc3890dda4d5e44687faa6ab053c0a6802aa6a7212c25c535180fa040a985d30b0c4d4d3e10a807d269b14d497e817ea697013c8fb479d8f5e1e729a4c7c510214d1e03e8105268b478c29a53438fae1e6a9a0c1ff031d135e36183ff09ad4cfe58e831aa67b038c222533b8daa13c299cc68b266f057c25c53358aaa0b2a999c0db26630e2498d8100a65f4c34313532d833a135a995c1f103fe0642994c16506354c9e2c383aea64b069427753238b520f92990c77f0bd54c7e3eb82988c5706bc36a84ee8c4b18ac38e8624a63b1d841c4531b8f42200298cc2170ec60e2498bc80110d214d298ac8690fb54c4e3cf8102a6232254314530f8d9213ba986c80311354c2e44c8534a6131ec4400530781b2040a96bc531113321a444c47a38f46040a969c82b0f354b16303829aa55b480440652a783fe065a949c5310dda2234431528da3c6040a944c80f0f6d49fe3ea87b8a4f3018c0328208a4db1e043db51e5a3ca14ca934c1eb10ed496608086270f471e8c44d524f87a6131a91bc0dd020548ae09b8659059917962bf85e4a4330e6c9624abf87362afa8ffc38f24f119ae2b9866aa3830fbc956477580661dd28b3c58124d10e8e2bc83a29e43149496b49b98a3a4b4a461c43122cd230621b9292917f00d4790481f8d8e207a45ec37b254d22de1ba926c916b089c94448b1871e4a32455c38f249d229601f927e913f171c92c4897872247fa435c03d245508fe113823e90bf0e6c91b4783807e1e0a422c233243108e6113823887170dd41c5429986f60a6213dc22b04f509fe115827e84fb08ac13e4415872610521e7c21313710f261c883c886f30e441e7430186f20c02129c22904a509461148250849f08a4127429b86f60a6a14bc37b052d10461c9841086070de41814241844e0902160c22d058120161ba91c0870f0dd41c3438586ea0e121c1c37507050e9e1c783a687570e3c1d54489872a12221e5c39107950f361c883cc87a30e441e84485872a1212246c3950919121e1ca848689af147426b44438a42110a3d9c8050f65200e40288028fdb20143f647dd900a1f723d1c8050f4507ae43581ea906721ac422482990d620a23fbc86b10651e8643587a08f6321ac3d8400f8fee003a3e2c7f70f891e663fb87988f231fdc3c8478190be1e0242dc85f10b51e5e42f8796907f217c41f4895912e2252418c89710611f6644b87d88fcb22ac3f2484b9156212a446c8b71169214e45b8852908722dc4214827916e209a43ac8bf10e9211e45f8846905722fc41547f1917e1fc23f3c8bf0fcd21e6446889e90b3223442c47f5911a1fd23f7c88d0fdd215e4528856904322944104795914a1e52437c8b110dd1dce4588772906f22c441b472d91821cb243bc8c30e5921d645e872c8a9f21d42a7487390e6153a438c8710a9d21be437854e8f7321e42a747b790ee153a0f5c7b703d51ed63da81ea8f671ee40f547858f6607aa007c785001d1e063c0800e8ef71dec00747778eee003a3b9c773001d4c162238424a503089c2bc928086ef014c8f8434786ee0d1a26ac51d09a912de28f84b68973147c25c44458a421112207c393081d104e1c98412881b0e4c206448b872a122a298c51b0a6114b628d852c8a5f146c29752f184664bc2902c39724094ba629292e8a5c3085c970435b86fa0d6a1dac39707694876292921ca38f0e5c8e343b7872e0eda94bc527252d4ac61be92b0a5770e7495d4533842a14ca84dc76321354a3e2e3928ea48b0e6c92252498736492292bc65924ad489e1cd9226a4630e3c91852778afa49da442c377110948ee1cd923a8efb) (ReplayFast.packedGroup 6 0x18f425182410f861f044078879116223048b3843318ba35dc0e78e068bc30e3ca41865f197e34946dd82270082519c6d5863d094609043dd87c30f82203c43c88bf116219bca5385e110dd197e1f58c0f28ce197c66d8de30082128c9c882408cbf519c1f58597071e0df41bf83810bca331c31e84a30cbe09842ad855d059e0084095828f18ce32ac01f822b0b864a241d4465f87d60e3c1be837f0702016400d801d00ce0b3c6048563117e0a3c4038cab0456525a2f2c041044e0fac2cb838f048217943e187bd101e47ec1d483a7287a16dc32f85df10dd0aee15d94a3185d32be02e81770105303ea418d1f1a4a32bc69d8041181e08faa51d4831b82521ca4f8caf1a7601048e58c0fa6c209a4607549f86fa0dfc1c082c9058e157400e8260a90f0df41bf8da528ba347a6e0c37d06fe3494a2e8dc0985f0df41bf8e1528ba34da15dd4830576366c6db8cd91c2201041348c3307da307c62e843724ca22aa612c0b1051d307ea418db707da01740208267239635743e1878f101e020c4558177086632740e58e06981b029406542bba90e528c15d8bfd84d2306a15dc2bb04d230da15dc2bb183e33f45fe85c318192ff615d8c1f294a18ec3238bfc983f09a46114bfd8082520c1bf838104d2307c61283eb23961f0c40783a7086610dc617949f17f95296020838f294e08b4a5542bb80820e3ca53822d08521704a5282bb29571ee4a54c7c52395529ea41837f0702164c2cb826100ce307aa52c4290082520c12087c3101e0e9c1f58b1184d2307a15dc37d06fe0aec15c8b10981b09a460654a3a90e09a46045487a90e5286a418daea90f521c667549f89b202cc24c8423003a156c1305361806a0fbc3e1880f115610dc2149360a90f3644a4d83ef290e22aaa4dc0330b2e0fbc02e8381102220243c891fb010216dc07c861d0565521e0198dfb086e10a48e593618b2e0fbc02e87bb0f861ef4907878f23f6225c04180810b6e083406e861f26c13436019859707de01741bf87890f7621ec041823f0b7205d419886a1067e357a67ec37d070230ee2ec80bd051d21de4278876876f3394a41837d06fe0e041db85510ade154c2aa858f0b16161c130805900360074033828f059e30eca4d83e919fa370470a8d3f19be385c68983910b2e08b401985c323961eec907886f06f2191c25a92af1bd133f61f4837d06fe0b3c1c0828f19fa34946578d3719de34ec1c88597044e00cc2e191cb0f76483c43783790c7a521a41fc83f091133f66d78df5072218fc11683e906fa0e041478597293e483c4379497112e343422085c1084233f2a4fc7bb199e527601982e1047d525e2cb8391292d526e67283b707020dfc2a88261293300448fb5497a41e21bc44b85c70b8611042108dcc987730ec61b8c1f186630246068c0f0b860e442cb82270c7e0b8443787bb047521c643885b8a92b170c43754938b8e1042a48c9d32917522c595548f802a47c2a46c55b0841522e193832b16b90ede1db8ce4a6e315dc9b8823e8a9315248e55449823e0b7ca245489888203e430e8468a8471f0c645c7a90295300e9078896876f520c1be837f07020edc8f883af0022004c00a802d00a6012402782610ab615742c9828f18a61d1410084c7255e0df41bf82cf1b5e0e44a118c9d1806319c6378c75191615dc02e8227014a0494a4291caa847340c1c880a5284630a241fc83f0f85508e1f48ccf00ba0df41bf82cf044e508c907877306f2048408f9487896a4abc69554238f76508c8e582df0aee34daa42c7810f85520e1bf8381290316a40398260a8ff354470086a31be951f601e82eb02ee5122a3dc37f0702107420f855b00360982a3cc5cd244d21f61c0863710f951de3e28240a8eb029ca39c7c30f2e033aa38c4470f990f262cb83c8a8df1364913546d80d20f92a35c0a7019d51a61fc83b48fd7162c8e347b18fd61ec40bd546786fa0dfc09b8659059d519693785e6a8c7000c002827f0fc20b02a30c37d0702512a9aec37d07024d723f1c63f023e517c15f87e30fbe1ea444e8149066619b2a2fc329064e0524977866ca8bb193c164545b8b124a1aa2cc0510485515e05280cea8ab0d0ca29c5c31e6551463838678a89f1934383867ca89b0df41b8544b81620a1aa24c149244a08faa23c6a1067d51161f7859700ba0de2a21c58b0769510604e8196a87f00f40a49225048150f61f585971e9150ee1c082b2a873191c0928488a86f04b40a854358e6e1d1435c5433822e027aa18c2410cda21e43e0542f8e120dc2a16c64d257550ae8f19382a8530dac45b5427a84e2b341b38ac4a84f0da41b58b34a84b1d84998c2132661194e32b86528ddb1b043765423807a08e2a10c22102ce14ec39884c6a83f038c9bb541d886e3e7aa0dc1670321506604185490481505e92a83a4a82b08440bd87af10ca14d2a09c1af0daa13b2a08c0e501ce00aaa07c76d2811503698d838aa8171a6c18e5409843a14ea9c6c76310564e32a03c7632705501610a9392a807056c34284b6a8031fa43f953ff8f8a1ee29fec6030c4d22ce058823311654fee0cc8a8886030cac0ac868706014fe60b884c8a7ef1afc94951918d0a1a9250bc15902b6285a8a7c19f03a104d64d588c3229e10dc8c84131826a04c410453f5a31a3d0c2159160a7e7178c54953f19326)))) (q (q (ReplayFast.packedGroup 6 0xb7c6534a9d8b0601046428a9d039e325c2138d00953b02ac03383811942342416f811f1a262a742c18041071e08a412393629a270dfc50a4d0986fa50bc69d4ca18b06010421483ab10221f1412082df039e3422642cca10b0601041c78d271a3e3212650cd331b82328469d858300820b7c120838f1a2537063848c749a67160c0208d331b4a1f0c4078dc1075533de0928cf69b4b160c6b2c041239534ce2c18041071e073c6848d1f85be0904689c2bd0f7534262c180411a6610cc680d265075533de323848a984b30946b64cd58e0e2b1e2c2867c857b019c114837d06fe0e0455b8ac7153a0af46b24c25984a314a663c4290b8217aa660c06704520df41c08249048e1ee43b985bf01420a3a612cccf04d630941358d1f05b20df4a308c8b19ed0cd617e833498eb16142e685f8984b0df46128cc118ea0b645638343198d330617889fe984b34b416c8cc1198e129425784ab184a160c020837d19aa37ec2e0842904821efc93785eb13ea337e1b389f6984b30946898d011a12336e2c2944e99ab340c67e8dc4998f51846374cc185b232ee1be8c8b868627d2457c803115d0ec603382290e7e1cdc1bf83810cb61b843888aa3076209245604c7d8eba1a94633c8af1893200c1c54c418eba0e2a32fc5530cbd1d2e3c3881084d7312463e8da51882519c1be837f058e4f04164811b0c9e09ac1b88cc71976319c252873f0e961cdc0e789c519aa1c3ca3c8cc1099a29ca135ccdf198e32ec63384a5007e18ec65b82f51bbe322c1358cda9bbf1b646d5c66f1b5622826d2c37d06fe0b1c16480151b3715548f34c8b895e00fc17a8d871916228264ed1e904a131f663e85730afe366a63ec37d06fe36942ba945d1c29312615a8c490b061604a434c4998fa36046249467193a377c6f480411b3d37a66c68e149bc7006c06b4dd3a84609026e6c021002a035a6e0c433039e325a6cfc2f71b7536361be837f28b931f66c09467056a363463e803d1b3e36946ddc2411b6f1f0c6d5c7a92459369615a94869b3f0bdca434d87894e18f49334d8186fa0dfc9e04d65849209e443748a3a8ee228a135c55504d531261be837f278231246484c63848a01dc13a4c4998920104a338c63047e1f0c3d48d65245a375a6b3c015003a50ca6b2c041047e519c1be837f1aca51746f44d658f861ea409084a50295318e624804100ce1664a33837d06fe0e0417b82c70592046c010863b0ac6193c1478c631a2637a425291cb071e019c11487bb106e21bc24585c30b8e132c70b94791ba5312615a837d06fe31249e0948705ee31f2624d4671b1a0e5462480670b320ad4114837d06fe0e0416393c10592521c08d802118fa18ec2b1803d094e0a3c11f8cf70f7620dc437848b0b86171c2658d9f28f2361a612c37d0702173c6124d5f8f8a08fa1d1c5c30745352e1f883a68eff1dfc2f44d4587de306a69fc5e92952222a69bc081255216da695c34328c534962cb85b68fa751543e9879728ad345e32692ae9a1b0c9c4984cfb96260cac5a74ce5806a0ea492a808080cf3394131806699b3206c3db4cbf8b8e49fc94743b7806a2044404879123f6020c1958f4880cf0edc0338cbf0aee15d465d4cbf9b36160c66c4067876e019c6724c378ab617c2619c8311099308e8fd85b4981f161461b4bfd8aa2156c2fa4b11a43e05ea2f2c61d0b6d0aee2e6923a84d7158c2fc4067999e0aec2f2806729422c446fa8bfd04d6308c3508041181e0902611c3eb00820dfc19f817504821f0c3c78c29183701740414bfd8e6e1d14359947f14112c4639b87451b3636946868c1b04d635143598ac58d4628222f0c03d02ee5062033c2bb0bca2ff403385e11bea0fb402e8041071e16141bf8cbf0482526c38387c30f7a22fc3c791fb010650f40ba86a1067e19ec4cd864d1aae12746a545e180ee196c2f085e5290636dc1f8935d19f6520c5628c1f1acd2b161be834307f62b12033d4831846019c5884c2384d230ca033cbfd07d6529c020838f0b0a089c39f81fb06fe0e0412087bb0f861ef4907880f23f60e9ca1e86a10cf219ec383855d0c76158c326826110de13b402c801b00ce0f34211840118452ff6a418d811b362ff4686c59706fe00cc1f7805d04821f0c3de878f23f6020c2dc81750d42266c19f8d44997f165c2c283ef04821ef48fd85b70b7218743508c378be2197e2b186768bcb527c32f8cbb1a3e179416c82df05a636946b28c7d1a8a16143848c3699570294a424c5d82ea511a32fc65f199d307e384944c8cbf197c2f082d91c02307ca268d6c986f0dfc1c0867d0cf21574130833d185f004400e8150983f1c246b64c098e1219f22f0d49f290634fc6e08d370082472c1f585850f861ef440791fb075250f4350867b0cf219343838d2b093a34ca15dc2bb0bc2333c32fd49f05c20bb41338d168bcb32ec1708d1e8bc30aeca4185e11b02366c65d859704d2306c1f7803304821ef48fd85b90d46099c6a245e185761784a50865f0bca336c0208c09186e09ac6af82410d46303e3de91fb2879302602083eb0b2e18fc116838f00ba3434a4d920f10de0ea41d383cd0952128c22084011c12378c6e684d928f5179632f85e5199d197ea418db719b238441348c3307da307c62e843724ee4d2445545e1871e0aec2f08cd91c2234dc02094671bbe) (ReplayFast.packedGroup 6 0x3ed6327867c8533038c14c41479d7a051a775ceeb07153ebe44c86289e9f1d841c24eeba6221ffa770d3570dd53b7e1f883ef1b2a36cc1f083df002215448f94edd8e0e145a767c5270a4a3b22765c64d256d3b2609684949d8f0e7492b4ec58b124dca727c5250a52392e2e6841c989f149c29483e907e20fac6008c4f1c8b01a41f04e3f8ed21454a04489d8daa06bc1af40078afe227445087df101e001c1d44e3d8a0a1a948d385309c7701cc9914e39a34e1a9271bc76b0d711aee3b386ba9c2b0cdc18d4e11a75e16da6f4cde905c20b8c71a4de99c760bdc7274ddf8ac60a326ddc79724c536de23884f309d213342178ba89b3f13345d44d5f8b9e17e265fc5cf0be932ae2bb91ca912f18dc2fa45458e1a17e2241c2f11ba510462e68420875b17642114123a6de472a024c04f00920154029802d0026162c2c383ad00f6048c2538eb9002600b40918411094e3d12208c013005a048c2539043002600b40918411094e46da208c013005a048c25384110ade151401691cb0f7e49bc3e187970f7648448c783058b8210c42a7830509051516016856f23961eec9078553002610842208915094e3852208c1210aaa154c2b78551072a46fc8268f4f1d7e32ac2084483814e10c40654411802249dc3dd883723d2089c090802d00260e54208907f00b61dcc05280a7212e465c21184cb09060a4412885450b3e12348c084b507c9120e009828a882349dc3e187a9024200b4133910f02ee0512091c4111f85028e1ca812301461dca208ce470ade3b5420885530ade3d842418fae907f069428b47d58a2e1f1e0d284f0890710848e587bb241e110448a84471f5110467e28f610862170405391cb0f761f0c3df92110f2e49bc2a780cb060b52242f4407b8aaa154c2b78551005a00540098011072a11c46ef8411060a01ec76d8ec31dba089c31e926b0f761f04903920f106e21e48b38ecb0f8e3b442e0886f0b2e3b3c1f284b509063b243ea8ec7251e48a41a082ce8fab155400a834924520b3a3e3c4230842132c2208485122a12d41f28ece8f0f3b142d7c59900b6094203dc07b1f89120e31e8125107e527203dc5530ade15447b091cb0f76483c3c3807b1f6a10842238441122a3eb203dd1cb0f7e49bc3e187970f7648441138395014e1704218807b0b5e120c2094787a3961efc93787bb044e0e5431e87871f5e16be2e0843110de17a42d78b788f0f18f48e587bb106e483c2118421099611042458485001612d41f288971f51153e05385c11c210c162aa8553072a392c71a8e4d1c3618f418292770f761f0c3e09207106e1e5c43c91671c7e153c71d8cf70996108c3e38e448a9f0b341a0834928a638e2182c2270aaa15bc17082f305da38ec71f8e3d05960b341828341069238dc71c85990b8649fca2944118aa615bc2a8802d002a004c0088de90822395c31e8121072a089c17b87871c621f54244848b096a132c1f284231c4e38a42cb85c10a9e488c91647d585ee357c42047879d6e0bdc6db9276882315542b785511b761e1c6cf863d0242154c2a8904108220b8c77544118aa615443ea883910762054410841108623fbc210844708823fb448ac59707de01741e644118aa22de41f78fed07c634cc2208fef014e170420847d58912122c25a84cb07ca108c7f68ee11fdd1e1e2a8856f1dbe18f409085550aa60e5483b82f505de0b2c1668787103a21044408489091612d426583e508461f542cb83ef00ba0f342db891516f20ffc3dc85df20691f561a08fff201240ac8128305069210c47eb8fe3122e166465f478786820bec3ea87871dc63f4c18290031ff6514c1a48fe09fa70d047ee94531faa0d247e950778aa215bc76f85531dd73bac42087ab24593bae31e81210912122c25a84cb07ca108c820902f204e3b8621883ef16f13b7e09082f71ba5385e1f7917a9b7718f41ca8e171dc236ec1ca863d1dc23b7c31e81211082122425a83e51dd60fbc5714edf872a18f477081210f561e1c0a481771dca0b2c17d83051dbe3b8e2cc93ca9dc30bdc17a82ef05960b3477a8ee71dca0bec18283491dbe3b84114859900b6170c9524e179c2e0b8c17b8ee29c2f36ec7774de99bd23d12703c59707de16e26f4d1b70aaa15bc01680151c0e397c4ff82df05e239e474a82cd06820d246f48e6a9c0f04842b7802d072a410c11391cb0f761f0c3cb8e0700f7029c2188773019601ec5bc4e07805a15bc8e587c30f1e1eec2a88e0707de463c70acd3322f9381e090947d044e00b400883951c0e016c02e917d07c6111c87d826720ed381e70387729c2310c42084e09860a0b2a703cb790186020244bc3ef112d377e7e18e07236932ae113802d002a0b7c17882eb1bbe43348a1910f060a0b3483f834900b6425c65591ca9c0f00b481f822705ee36dc4354de98b86472c92f8f329bbf0b7c16590cc9b8310dc1d34d3b8d3a4fe2699c5530aa2111c1f18d278036108268fc0a70b8210c48f784109a2700e40198e24984b049416c82c1184a0902684c54104811f263e487bc99df1934653c4d9257532862c18c9780820902642c75d070e31be45786a4953b2a746c84c258fbe1eea54ecc25199e09ac6298a9d192212ac0e78dec953b51842c18041153a33bc63782df192d2a766968a9d0b0601046428c91192f047c6e94c8585c2)) (q (ReplayFast.packedGroup 6 0x2f9a535c4cd1bf229ac9fc8dd494d71a8c24f8be693b335349fc84cd1a91245e1368051048614945f98b6f1d9e522448b8d63093e2f7248bc2030e861494199832913b22cbc1318e148e5b07d40fe81d6870f0cb40bd9309070d146664d8293194a146465486df0e7a1cd43878df90e861cb448b84f504da31e435986a317cd245e1368ca91bf21cd43a1852518f21acc3518bf28e5b09b46548df90e6a148c3a18c790d661a8c5fb451980be40ac61f429380be3b14a2d8c3e845b18dc2fb405f845a393c1168df90526017c8f78c730ae241dc640803b086e2e9c28c83a680bf017c6698df9052608b483b8ecf0e5a376c31e94591c091cb66ca91ef1a0e0e3c76785710456170c6ed94591c0a128c460880710de19062cc85971b3114660528437007630e2268d3af1e910a563338be4852708b4652805f19ba1494294841d0aa64dca02fc22d1bf23584678805f194a0a541498ecf1bcd0a5629385290b32165c6df42938a4a14a41138577052a0a4c2df841c852b00e42bb925085270e54903886f1e66191c31e83411a7a459c70c405f99e208b46fc84d119ea017c1f48ba71ffe32046038c8280bf14a429383fd17f2245c647829318da4b9464180a5007214641ca85c30aee089c8e587bb0f7a481c907886f23f609f432186410b6e187c310872d0fb220c414d941f00be0f32149c3950b86029401c8577044e149c28c85250a52472c3dd87bd240e21bc8fd827d0c8619042db8293052a1884396883126ee29ac23e8a6899f3016c3ba4cf5a43e08b25d3cdb507d6320a268ccf1045a00e46fc85770a4a14a490f841f083a006c2ad855324b613448e585c30a4614a43e187bf0f2e49bc6068ba70bd1134621b8377007215dc1138d8509a2363c1c892510b86481c43794530c8e18f41a08d2322ce369a678c22d23de358463991ef1a2237e401c857723de14942948cf1039a342c21c91cb0f861e5c06780a1083d33c601c91ef0e7a07f41af8cf519f21f0c93b928105b234548b38cf099f31e5c8f785250a52107c20e80a10aa6033c1bb843719f1366e159826705553586727822c981716143848fb48f6748442a7422d992a3b741168dc90862302c05385c11bf215c43d98d4b8db24df23d9d07f0f6533b61f888aa987320443cc80ce981700e4017803b187232f49f68c0a987347f4931422d845a00bc01c8c3904de3372116d49f187252846e880a7072637e4676880710221e443cc87c51956337402894a7023604ac3b9822d1a7933b6a4f8c391ba237e4a5080a70726080c3a1949723d2352c66e805104da098c6b0831b19da08a4771877305fa046c69e8d9b0595352ea5080a70726089c2bb87732396046c3e1878f0f2e529c0298da30856352aa4bc7bb29465284028826d04c6358467682292952046c09587811a7a1f2ca4b54a98f261e24a53d4a10a4614a40a88175018e020c07c83e908cd527e6fc949f0f7609bca51ccab19b9527e8f487df2946527aa52c18d02a1527e6fc82030e8609bc139826919ba358418d8ced293e477c2cc825305fa34f2a51cecf1bce080c3a1800b04e63584137826919ba0c6c676949f23be34f4169864705fa0afaa50c5270a52017402d8dbf9b7e4b94676549f9ac237e439a87431c321acc35182ed141152761f883b6a937073465c549785fa3b8aa3fc5990b6d498e1378c1c9dbb1ecc64a8edd1d8a498c92f8ecf28fd52266f586a31a99518e2e7828c9dbb3b3c29185251dba518aa43c5772951518e01c8df90aee497c9329462a907045c233547f997a33846658cc5094610ac52c547d8c9e3352a3bc2170ec60e2c8fc92e0a8c736546e48e051bb6128c92b53b5a76a0e9a991c5230a4a4c8c6dbc70b0a2d301e1f793ed180d36d6293852907d20fc41f08069180d1ece3d98c94922f149c29485990b2e31b49728c828f6737c448b8dc91d9e381439e8ddb093e36da23fc7b30885032621a803b01fa03221e2c47f078a1dca671c0dd2799134629385290b32165c67192e51b09133e26884cf24d13396616805d07d615d4291852908ce03e46724d998a4e14a467492e51b652e9e07c861d08d5245e64a93011b92518c6cc842b007637e42ba8ecb1bba029c1c985270a4a14a4a3b8ba717522e7c48b83ab08fa11fc20388070ee621bc02c83c51b6951de2158ecb1bba149c2928a5d08e6296aa31cdc90e7a518ca3b947b9d96376aa3bc49d1b6d518e2178ecb0a4a363c2668a5ca6171d7c98548999132189aa27c33d032d50f614e8260a86700e48e5542f899a33da6dac59324b636d2a11c12b059950662c6804723cd4fe6292852924914c8e3f581f503fa4c040e8531180c2167c1e64dab8c7a36aa977c11308cd4a9623382b108c91dee3bd88210a9d4a268d386a8a4ff1eac3c1526b8852170441d92011042203420980031161499e39e87350a46149428b81cf0e21498e383907ea4bf161c1bb525788560eaa64bc3ab2692325a90fc5270a4a14a420f841d0042158c24d51ef8a4a14a48cbc0bd0bb210928b3c12b2287193c16650fb8b06472a83fc5230a4a145a83bc5250a52107c20e801301c3154c8f840df81be03843b9502b8b1a4a1a812c34906e1402629385251d8d3ffe29385250a520f7c1f0855b00361092680c0411a013fbea2c870e9fc710d41d54fe1825605427e9d2ef0cdd) (q (ReplayFast.packedGroup 6 0x32743dd543f803a027aa17c73b0e664fe61b787149b7701046dd53f7a8ca1efa8cad1951e9a10ac8b553bf9eda0b7c82a53b39f860b7c8614e7982664dda726d1b31e8210dc8af4de982621262330c66110dd36ee9328db4981b00e46dd8c0c819b00e46dd80cc83bb3adc8b083ed22f5060611b8de91c9a0b7c73c417d830207740be503585ee12bc64b400180020e9a816c957064a252a7f6d10d1d0a0fc48764f5da05a3d741718fec9deb408477a842b20693f8e1088fe2a75f1d6c92a53a1835e0d82068c0d1206a40842139046a71f073ca04538d80b6469a9c4c5990b5e482690485b6a6fb37a472f53798cce050c7e342958cca0a528e6ceb5239a3a6a753cea71d7e0fac751537786960b329b0c15927654d7e3c48080a68f1d4433286a4a66b482412953338852406a961c75b143b084429a481ba58628741908a428f9710a4455477d8f96206c3be53238862110a8f7c01323dd4bbe529833314654b860188e52a4c7083c93152c3864a0cbc50652b79416178c4fd5289877612e2940c14302f5499e10b9262900b4b848fc8804a4c71d8c98b8804a4b74aa4040525793fe29ec3328a78a4ab4a2429a525184aa0c6a90fc2551ba90346068901d085a405a068c429086640c2066c0d1000603328d3c03501023c5e92a88aa9463469c29a48939152224a510ca2106d60d945184a2194420da45224f159e2e10a478a51ffa3fe405c2188ee8a3ff10dc2148eec9e3710ac78d51fd8162035a8faca65144a0d9c51a51ef8036027a8ccc6690cce2a4a7a8d16f233210ac7a851e5825e0b2a895c21b03a1446e03483e29c2338441d350cd914e1a9209cc19f027136ae2538daa984b191c61247e385de1f8a85bc20d268d2afe2e88abe9fff15ec8ff450d893a1432641c4f51905302601f8c089b0f0bd46c344838072120a7f7c57b26c13f8e27c93f69f5b00f4a244f33841e4e322f0c2eb0bc13b7610693889c33084c9994c978b06325a1bcc03d06f130e62c28c389c2b00ec92b4c478aea311a35dc37d0d75383e01d8fe2998f15ec6634e0d81c64de226bc19d09ad37ae109935e9bcf08549614db58b0636d268cc16d1a3137760198caa9bab059470a4d138082344a6e9c21d274136fe110924291830e3c46048bf871e22fa44fc22b113d21ae113886a900b1d8c4024a6b827629aa4e2c525138936d602083a69b0b0dc40d1836099db15d46764d7b8b0612ac64b427d814a170c13e4d7589b2108a6b5c69d277d0cd616983349ac31a1c17f4d5b834a13b26a6c07107c135260fb81ef03a534f62d083e29a6b1d243a0852702de131c691c06d0411346612d831a9a2b34547bf82d91ec1345617882db1fe134460a881d284a316641284d0b9a160b8416f8fac9a173dec17b90b69a0f341c86682f71f01341e17082df1f9d33d632982cc99e314a407582089077083c0bd450d884e1334a17850d10ae20ea675cceb086610a48954ceba23610b488a4ce59ce60b6474642f9856e0be266ec5d9017a144c21146118c2215b2657c0dd0c061112652c0bb09c2108a64bc041192d326e058828c991f1ccc39d870e99131d943584c8393724e5c2974c818eb64642639c4950aaa523a636c63f057d31963ad8211271e500a62dc2f705c632c2623c3eb25f527660fa81fd13b2311c62b805f02764c8c0e94c478fd627666cc83b9188e017c67489d904d20fea4ecc9d918ad311e623826919d1311e6ca8d9907720fec09f8ce51b3122b6090943e9067193c33b44b1807a374a204c847114d0de61758240828312946ed413f827e05046ca84af1c090506a3d813f094a365209fcd990282163c2aa92b70b16316c2c3926727da04fa0a0d4691b3230fc62391c7027f30b409d91c520ee0e7c669805d07de13cc1c88641044e15dc09f8c1b23821e243c883f50d42483c44087bd122a0de42db82410d0a1d6417b82f105d605043528773115a20cc258847510de10246ea92851ad504fe2bb8227028604fc12087bb0ee637240538c5698b7316c70784a71bb9316e25684a11bd5313e48a881b0f85311e6238ecb1be212b47024c479be212846ed4c43806232ba61fc05523e930e638485f29813129492b4c07812e119a600c04b02a12fe61498cd297ef173c4224bf38b0a30225b7cb6f18ad2f9e29385291c892f965f282d305ca34725f2cd4305b234625eac79110392e9e24e84271b3d2dbe29185290c6e2cba149c6e3205609b41494b2f822611aa149cdf914d61b8c14987350e861acc6548c790d46149429492491912516c0e78ca519521cf439a85250a5231ec38886e117aa2fcc1ff8bc494d70a4c0e586e293b3148c29492ee8e5b0fac6ca46e380be315a28cc21523c90ede115857129290a4e39e8735052614647f785190526017c1db86e318b6318436f945918c91b8e028824303921b8c70c8e0f0dca35fa371c72d0dbe1b8c63081c91af51cb662d8e0d0dc207246ba43b78a320144149805f1bf21cd43a1824304da1acc1db8e0f1ab61a8c1318d5b04061d0c18d8ceb16660bf469a812b266a4dca1dbc7350e860144121826d0d6637e4101872d26e615bc2c7826304de0c6c0e48c6118ca31346218c010866313c2cc805b1156311c35183b71665245e16583608e5b1cd43a18051048609b43598df90a461cb448b8ecf13b229aca448bf709ea) (ReplayFast.packedGroup 6 0x15e41d844cf8a3a133a71ec32128bd11fe290847e878b0e441e249058ea238f215ec90505793ca68a88f289a7b113469e4f3fa2ba3cfc2159188a5fb084497e530d8ba2107296bd4d5245146ae1e98d6aa017161c1da485790ae202a7e7d1ab094a3f3a773d00b1dcd47368e695691ed1473625184af1ebd001e31f80070cdd22663af88992399189e3af92d70c4d3126986954891371d841078c49113555de5199477149d55d62bb83ef00ba16b230dc5a1089a186aab9d30d263938bea8894e29c4f389c1f58e2ea3030fc41f69180aae328e4a3b8a74a61b4c34aa354938156524a805d0070856402a974d2e908213ac6254849d1d614e462c394e2a4db01849364f63a0723d8c25390489faf32842c1804127213e2e02d805d1fad3e267c48f9109463e2a965c121094a4b2aab7cca1269236d2ab6c577237d55ae2bd8575209543fe2bb857d0b0645aa872d0e5095e129487f50e5a1de129c8725569894a40ea935d26b19ed559e31f866eaaaf18f4337554ba0323d6c253902289bb0f7c69e954b2aae137469a556580b616b2ab1c57d0ae240faab0cf6102ee40022d6c0330b5a0902aafcf9f02ee439aaaeca2d032d556e8b09559a36e128c8cf55579a7a552c00e8498a05b19648165555807a3902aa9c57d048130362c18c0caaa30ccc4e84b1186562c42aa7c20f0666552224ac13109293ebea4b85b31f5d55362d98628aa971d042d094db2a3537a63a487471bd14bbe97789829f733ee42518fa0aa931d841c54b2d8d0a2cb26ddc5831b7526ce194833313653cbe1f68f2ea62f4c5c84d55478ec2189a8a8c399072e0fea3f2c43d104e218a17cc7e505f128c63ad8a31190135860fb81ff017e28b24d5c5d1089210720f1cd6103c60d1a461cf450862463a09ac9ab026a230c21c843522a155160308252aa8707bc29d55418a224c92a9fd0d121ba10a486954898eba5222a14c6650ea2084c1979429115f22bc8c854c9a9924d1a58fcadd064a2c7aa9ec2170a6954ee44686e6a4ab1d6c3429254a05b04dc24c49618a1e1c3a495d02d12562584198892492570cb4197892aa05b28244a5833312412a56197832915292a9e1908aa692b32564816896092b325641978329129125664ac8a08aa73010c04f45498a92020aa9bc3d700e91b96372836caa6b3cb41f78f40a9831cec3a094c0aa673d8401c8ed4a9131d445b95377a1e2440c1f590e6a21b1d243a38741063a08249bb87490e8e04bca444f11a21a3c4421b90eaaa6309c4132831aaa5f010401e8f9eaa5b15842b3861aaa573c64894842b223154a633d870eaa4f16841f3552588563e92949c5e325253fde7b382e31fed548e32782ca96e31d6c3ae8b709f070b847c14c6f8d0a31ba9d9d3b3207d54868b182e1215d547e4cd823caa3b44dc88c83f11d19546e2d083deaa33088c29d55118aa25442999d333205d545e8138e5707de40faa8ad177235a0fbc759541da9ae5072a89c59920e53ca679485a107f554462a9861a965b1a1c596550f8af6469aa86c5d10841542e05780ad04115426008801301ed541e099834b058d54162e9828aaa0702e41045501894a22faa7fc01123cd53560b894d5063953f61f88e2aa9f7141427c8af48d4f224c35354f98ba60a22a7bc5b3236553d60328172a9e70c8c50654f18fee2002a77c09702ca0cdc3bc54bd8a0652f2a76c0db13cd53ae2ae85630c354a6e107875d2852141c1b58c6f0ff61c84446929a947b28dc51a83ff14792c460ac8687162153a61968a08a7d319dc84f4c6f86664fa43328c6ea9cf17242f954e5846208d418b54e38b9217d2308c6150c2153863a886630d494bf697e81789e3744b478d911e943f0c9c50f54dfa77a446c6df54dda20a439c21b8f0ca9b71314260816f07c553665198327141d535e1ce83990981535611a839d0cb215b2361c2f5208513561718ff0833b1b0c0ce84d4a05340a41f6901ea83b17ec263471b8c9a19ea355cfc5283a3b52353c6ab0e361a9aa69c33d1c6d14b63aa852ca9a306940e954cf8cc61baaa66c0f7041138e63ad86670a0238e2296c5050a59532e280850314c95326390929aa98f0dbc38854c588723c8aa53c4c7294e1302a61c0b505152e765ce8b930cce2bb2416cbc50cce2bea26bc4d7105a3832a60c4f103ee132297fc21102b24bfa9a9c0e302be4d4aa5fc669141152b6454888d2959498e1999262a95b1994a56535387761a2c9a947ad8a0e0e840a186690f5a05eaa5ec36b100952eea5d8333065e25eaa5dc981066227da71cce390a591eb625988430f5952e6289932496232c4435254b786920a22a5ac75b0a6952ce010801d01ed4bfe97f852ea96305c418e54af8a223aea9becd071a160fbc0c04ff582be12da7aec7330e821ac2683cd071eba3fd4826418183024df2a56c6e90e421a927fac2e305ee3fd2a55c7550a0614c29a9d353088952a610d8cf0a94f05ac24c54a39f3e3ea41f58fc29a2300840d08d108eef0fd43bb54a189de13a40d492aea93f1a1425c54978ebe14d28e6c75f0a593d766838f649a17342c7ae4adb95b6473280ac3f107de40529b8c59726e1525690b8172a91f29ec2828a588f0b1e140bd5489826608228ebc32d064e27ca785d1d71e263c242148f0aa8f710a44585465806637741f7805d0b5951260b8831a993b))))) (q (q (q (ReplayFast.packedGroup 6 0x36bc2cf886f0f4b1e943c1564f8ac61262b26c1cd1ad9592eb258ccf049634b431f857b2c9a0eac01a826f185159362e1857b071e019c11488071beb21bc2cc8df48497170c2bd839f071e019c1148d8128ce09ac6488dd70076029446081210c7a201c3b9920710de092c13e564b86fa0dfc64b964985ee0b8464893c11a59426615b9098a6f7149c9bd56478ca60b3aaddc5550be14a0e0b8869d04aa0c720efc4bf07cd04162c0928281ff03fc0ef8104912b1d643fe87ff11522254add86a8ac8b40f42569042908707cc1008190896714c4259884310c5316e6358c5b19c1590e2a8855d0cf9078e1b481e2aba7484c7065503850e02d4a8150e58d261ae27c4d0e51f1120b6ae986551059274eb2194e913a5590e197833313414e9e10793a6ac830494aef563f8b9a108ab1ec9bd162a0c8c5675495a92a0822b1dc237205242cc16f8fa6ac7315ec2ba857f237d58de2ba857f236958d687390fd094a3e329f9d3f3151d4d1e9a39144ac6715942ab85f0ab3708ccacd56318ed60ce435c562f8d260c62b16c6932651511e9c581d0a86302740ca48b5916a129c0ba9447286158ae2be877f297158a65088a350652298ab13d217008a05440da9232ac4b3f148b084a5233d24a6107821312514d4e3039352ac47170c2f542bf8b320bf42dc887b23d21f7c129800b057d568e11580a50ee5015602a95a2a4db08a493654ad8a4614a4597536f816249c2979c4a31c2a4bccaab48a38b02228caab48b78eae0cbc45b87fd295a1fea9a3d17d094645ca8fcc23d220e43f425184a721ce0ddc7c64c9d8242129c31e848a8fe715dc6ee936f1c0d1f9e64e91ca83c70c9415b86870d82078c453934683c71f9c3f881e285f30be43f94c81990247e4aa45621834a087428881d4ac1b13f44dc47b581b61ed2429c691098121264298848835b06b4b0655ed808657b2b0fc0b7084158760b3961b84320642b0cd6072c0213bab0bc58b0ce958562c285f0ac2706bc36a835cac2322ec40183889bcb37942528da0a49f1a44927560f8b160ebab00c39b0b0a5802b06c1a90055582eb018deeac13364c25184a91bb213646f744c983fe132299dc1af2675581e36686d10ad94ab62bf92ac8007148428e8002ac0b12a46f74c2187923082b01c4ad192558062e6856cabff00ecaf4924d074d57f6317874c8b8f148428e80ab0b8e1052af1c40d2bc61422afdd02d1a5d57e63b595f78d221ac2afac0b30096035aaf9c0b301ad103e17b94d48007205c9078821100e103c00183a6abe335d426c8021093157a6290851d2bd1142628e851b0a114ab625183a9255a57be28e851f0c7a1212af6c0b3005522c628e851f094618f4af688b08a131b7c28455eda55a1212af5d20f07951036290851d0b8210321e4c5210a3e0f22af4c0a7081d0e9601f84a5074a579e95695e58a3a147c0908486abc7484442a55e180ba0f2a054d207015209fc0cd8772abbf191c15f4779893a325a042c0850ef157762e08412abb71eec6ee549d903a4f2e3e28ddca733166402d8807293a47a49e544b9a92e4e6425c557b81c655ea308c6710ce61842aecc37f0d261d321d6c0bd0759575e03995d6abab1a4435951c9802e008c06b5089a3920982814d5d505ee0b847bc4e63a112422c1f78e62a02b3c8c79683eb1e81395672a90152051575e2d483e29cab396c72983eb1ca94f1e1a893c6abab3d6c1718feaa97f194c1644b9d973a19545718665172150c62c094309f4b3f247d284271f65195633194be8ca31954328874ca033127c80c5039894640e2258c2f70961574e5d88af10cca2ebaae8c43519d9573e32586490e9922be109875d115e0e2a962c58d0cf9355607192c49aa335546a88208a62f1d8c98b55cd8ec24c5aae5c68f0d1a15b2ae4c38b03ca1ff43d793c89dbb084c19393a71db95036109940cab8f43f488384a321cd571619d9328a81b503408155c38d26487aae0c15b0d0a1d741c587fd0f5e212c454883b2806129c352549f82b6527a9e4c20d27914c26984954899031d7c9c14c678eb60cbc6338c80ab7f106422855bd8eca1c3aaddc7270c5156e610d912b2b6f1c340e955b58ce23222ad9c1d301822a72ad8c691098d124624884f0ab5f15fc3c1863f1fa556b62a8855529b6529c24c801d07c556ae1ef951b2b5316943a655298aa6158ca944b3da84e2cf2ad3d29103a556962c391f2ab47163c8f955a1938a1b249c3870eab3f1db429d559d829e05341c080f1041206849aa55298d8e54a2acdc2310555566694f82aaab03099cac046a78b661a9caa6559780da0f82acac33723b5564e1098388967b2d441b28b3caa9b1d64aa6557b8c0e507cabd829aab2305940c75225807a09049128144ab1f19342494a29947227fc1b28a289f9f3f3c8b6558d93f228cc1b58a54ab17180c997558981ba509261bc551186d337e4fa8cdf1415561e02991f6ab0b175420e55838b9617ca7d7c7591f5d5606134818eaaff099c18e557d8eba4c5e10b931685330a64a0f957b8fee1f6aa42c9d91bf14cbe3b0932f070922b62c184a5115908e6a428238aaf346d41f7917caad720fc8954d878af2361a9c8c62d272155a62c1956aa9131d6ca444b718eb22dc299ec60726795356019823ea97315f4a19545f8d9252e2a24c69d28914f561b793d48763) (ReplayFast.packedGroup 6 0x120cac38f7e890710c485c807b1efe10e4860930106ee154c2aa858f194e430c1fc84d3072210c42cb90bd218e3fc473984830c7a02f4aed83b72105134e03d843109a60fcc85a44d389a60f14ac38f7a89a7561c7be43c59a66111c8f98011002652341f1407b80f600548f8855323ee00841e28c3f09a501ee336859b00f60f1461f83f30b3a430a36dc58b0cf9167601b8ff1217a1b6c85a407b878a01dc61f813b0bba03041d7960f23ee01ec85e459b8b3610c421c859c8cdb166c21884390b3a0f1461f80371fe242f411383950242129c863960f21860fcc6ee866d21691b6e1138ddd072a0484336c05d28ca1eec06187728b3b42e41b990c08b370f1461f85630aaa47c41d7801309a710c4241d0c307e642d47f890b9084252742208914878b4fb473943b18c9a0dce26c8498868b0b8417982f71eed0af615e82df05e242aa15ecf9705b23e12126c22102ca0cdca20424b8d265712124c327189108162a985630cf905261b9824d1bda09246fd8ccf040a35b41258c5302923644027857d06fa0dc40e486d9192200f48e587bf24de486c6e2826b816620f2126c24b18a608140e78d6c84970e041258d03014a0dcc6678039049237ec13587c30f2e031c07c837d040a35b41a2857d0f7e49bc159861d049a179a135c373199e0924a5c8dfa849709246fd8373199e00e42be8345040a35b41be8381187637141b880a70862352a124c1491b220af41028d6d183e380413589fb040a35b4124824b1bd90926700826b0b024d74681806704520df439b81f306fe13cc29d83b1140a27d446889f309ee09e41248a0304764f143dd936d1a590ec61c089dc868b0df41c085c30b82340c61d8dc484d70df41bf9648840b05246c881f303f60d8c102826b0fd60742135c20519220df41bf83811c020bd41b98ccf007a16041d882410f761f043e28879068a37ec3708d871596243c5608aa31bae519c696811f0c7e0d0c135434590fa0d121d8c3630292364439f87370e22161c8e3834486e7052461f8d90868b08141b181f303f60742102c1491b22081415ecc3f199d08160a48d9126020812135ccc11a050816700837d06fe4f0469682d906c605246c8873f0e6e497c6fd87110dc2282a0a4c20504d603040a48dfb03e607ec0e8828f86fa07cc0fd95b706e108160a48dfb1d8a0812135c1491bf60814a2d8c52840b05246fd8205183e09aa102c26b199e081469680410b0605246fd8d6d068a0af414782d904821eec3ef9207014a0d0c13f8c25251e151c6eb8dc50582193426c811b09310d161a28ccf040a34b46b681491bf609ac2c280410b060e0462993db1a060d0c6128dd706db193433e4345999e08146968d6d05b209ac0208583029237ec1c086d90e0e0af462993db0482340c3e083430fea0db215ecded199e081469682d904d601042c1873f03f610d412087791af61f0c6eb8c910f2e50b4a2b84ef19fa340a135c26b1c010a3e9ae8d0284d7333c1028d2d05c205246fd837d070209ac1478c5327b6340c0e48c8b1ad90a3e15e84a91bda59341028d2d05c201040a48dfb06fa0e0408287c30f2e32ec6818c3b0b9e0a3c6e280a10856033a15ec2051a5a0b840208583068a35b40828c970f7610ac6e28cfd057a340a1a2cc97086a07346f6426b999e08146968583029237ec1cf8c91153a12bc08f88a5090637b46b6824b8e1a5132102c37d06fe3634700820505ee4f046484205a8ce375c6c68e010c7a128c020858304020df410281f303f60dfc9e082c71922046c55b8ad11c7a22d46a8414986fa0dfc0a48e0104965174696424b84d60524700824b2056333a125c26b0182092c681857b073e08dc0208a9d068a09043e087f50392072c6b68ded06861b921a2c26b01820e7c11b8a9d05b207246b6426b98a600ec21b824b1a0615ec1be94570fa61e646b6888b2c46093636c83708497092c01d946118a5092e1258d6d07020df461d8dc508520524700824d28c2314c1359459199d09ae05382d928e649da126c24b1ada0e041be8c3b1b8a324408f82db28c210a42bd838f00ce08a462980a7019e1e4c3cb87730f86016c1208c2904de333a125c1491c020e041be8c3b28c2092c0f981fb03a61c2c1b8424b9b8a0524700873f03f607342778ded285a375c266849d24d505260a484af192212a46f6824b0396314a125c149095e32442548ded0946375c0e68d6d0dc2519c696857b086e092c6e28cfd1a06588c8f69454849705242578c91095237b42518dd7039a35b421b85dd28ce34b4125863f071e17041d8424b85ba59320a4c57b071e0df41bf83810496340c61d8dc50b8210a4a308c530076230405388071022203490887ab10f2104c2a7826b1922052417182f51a5a35b41648563296d052641b85c100ce08a45fd8373049a34b4a338dd70c7a0484244955709a60f14437866d02921a14a4f86db0b3621da126c7df045218fc08f886f0ee60934636426b80ce08a46c08d2d0c7e37d2125c24b2c9610dc2198c53039637b2125cc9104d6230493f824b1a5909ae64885c30af60e7c1c7806718a609ac696863f023e0b8c93f9231085210cc6d78dd70f4a08a43ef883710de577c1608cf72872167c2ce8345265a212499b527fa4fe20426d7c63f0b8615ec1c78067045210a42198dc51bda02cc26c841f088e)) (q (ReplayFast.packedGroup 6 0x42bca3e91630b0209043dd921110de0ef420a43c3819a0d142a2839720360f0423e839d22aa0e6c8a68399228a02641c683c308ee11d400783bf80720efa2a2c39707364534266c0a7077d11d61cb839b229a0e3429f840b077f072c7914345819a0e5c1e0932d08ea45843838344801f089c26683bf0776003c3b988410f761512266c227082a1334412882307861f1490085459a121232266c00f104a105223ac3c1265a0e5c80d952f019a11f41cd914d01320fa447185690aae17742be85c104821efc93784750cea1b642f585e71e7e1874087929c88eb03341cb839b229a0e748aa901b078211f4a97838d243a13342af847511e113361cb8399228a165c8af447d872e11f47cf932d0a8a0bc4385911888fb238c0148397003205440e6818d22320b9487343c1872e406c06683c1120e0b6416f9119039a3e7a205c22708150f061cb901b073a45541cd914d073245140668099071a42bc23e916307823e7c46982f3039a4462205c039014e4d8a1e0c63d0b02089c01e886b02421eec3e288370912122c1e083c30f72102c3b9447d872e03342668f9f203654bc2b480290aae0e641cd839d05960b3469d933b08fa20cc46982eb0672439a2afc2270afa17049ff824088fb0e5c80d8227073a45541cd914d073245140668099071a1c2c383911922c20bc42be85c112162424120847d07824ffa266c397073651f40e58f3f1231033604c839707360e742b280cd0dc645348aa901b099a237c1cb855f0aee457a2afc39d072e45541f4801f0032238c04f849f22c612847cf87df215e04940c6855f23c11f7e471818d0aae4f4c8ef82692c59157e1ce839722aa0e6c8a684cd0732451400f855f05a6191c11d87bb23d21f7c41b88f52c82123483682fb0776098490d88ea91eb01842cf825305f60bf48ef90ae8dc702642b28399073a1b8c24e917307d64672371c56507360e743719185206e109c46446e381320e641cd86e311cf45c41f5918a8dc71b8c2b248c98b063402371c4cd11bd03362b288e3072e0e6c1ce80f9019a406c81792b90dc6043c777803b014e032c3cc88112882383a066c565019a232246fd157123923261ce839722aa0e6c8a684cd22ae23d2066c8e301f20e742c1804123961f0c40786e30756127408780cd1e711b8e47183970736043c798456581320e5c1cc915d22ee0fac8d6409991c6009493880988a8b15a42ab867d2659026647380990aae15941cb839b1e7e3cc42a293f481330e5c1cd88e71e7e42ac2ab85650bf20e5c1cd8f3f1e621c1c37182f301311b8e1cb839b2746458a04cc8df0e0e38fc27988e300ee00a400c81491206241c486932d042e14bc09d8151036a219c371809924661e7c98388c8a8030bcc1788fc6a7eb0e5c1cd952a9e7f4fd4a00914d08623c8a798cf3f1e6245342178f22a15742ac473544d872e0e7495c8cf7039a40f2855c39b205e0e5c855901aa88315d481f540188525002a1cd18b08563d02a01c26920d934fe019857d1a7d3cc621384351e61500621b8f30a78b170421485e891c70e5c1cc8adb11c54eee2209492a15710ac8558eeea2a31a4cb1848e3a2a2238a3e5c57b0f953aa674d8ea908523ada9d1cf450856463a93ac57b0bd249d44554f179e2e020a9b6c7390e5e1ad299bc59f2a894cb61cb839d25bf4b7c8b18fc7094a468297ac6b325af1ce4388527789ee135a935c215020149963028626868b18dcb1942bd868a0af2918c2212b3d487634894d6a43718641cc839b01ea11428ffc1f703de07528f6d19b22ba128c8d851a582ce130a8abc1a5277543fe3b79408a173459474e83ef228d42ae08980250032035a38cc0f50e31420e157828a9fe30bcc7f84ff9a28648ac099921c9f0b455c99391a48d4b4d2cac381d288131a14199940308121a927bec33b27453dde2f186269deb08649f34e3da3fe3bd2700c21929a137ee2c285f49beb37d417982bc9beb37d47b482dd1ea937d616d82f51ff137b63a684e50b39375e38086f50e99371622795089b5f169434e946c9b1b48cc0e94d8785e222b2376c3670dd935ee2d2869128d91fd681487f48b9317242e5874c9adb542ca664c8b8b06322a6a5c3d90d3a4b5a699cfc71ec20b847bf4d2d85da0b9489d4d038eca1ae267ed6451ec126de09b9228935326dc4d4832706462b6267bd01b206e12947b04ccf82d62292660c64d093132ee05a80b70bb5329e3a087330d71325e87f9569204215c480f4c918ce219cc2b64c8b808249941d449c3a07e1a8c82149a993520c844e14b1b843256740c949b7957a26dc1968b1a98db3f1425791b698a73ce42518f449877175c1ae4c338b4a1a441f34c29a8b21ada60fc045294919be97a866e97f7029c0654bd580762b2e2ba85991c212a760b883e6921f1c1cb0a48d1a3ee01241d748b582ce229634884c49123173c64d487d842a52d2373c68502b6180c06e8443186612da311c6e71122188a15fc63f05ae0afa43bc69d296113461f884d119d91fd6b1d90228fa7136481646d38da60d82372c369056e2214a0093b880f710dc03d90ae89030a44372439580ba0e549078773090251123d2c449247d1e4e95485b88ef3111c95246e5922a48542d7466d888e575a2ecc0bd0bb20a2a2cec6510931166e05b844b083d134e5ea8c1a8907137cac2407b80f6) (q (ReplayFast.packedGroup 6 0xf12078c00b0522233407844dd8b42137246ac21112091fc6280852e8acf0cc494d446381e654da112c8d50fe2089422c88f906b7239446d88ed25a90896112856700461084a2f88d506b6233447288e911e649dc47c821d0a2a118c31b91c9119523b628088ec91ab091c46a821b044a15642b385f511ca044c46548d5844a145427987f111b64b5447c48cf856223f2465c1d903ae476409a93010e2d23162ac8567112d1fc61ad88db06ca233a1adc235046608941ad88d6868f0ccc98b42b78ed24d9213cc6052ae5091e466829105650896480890711b61d5c61288d718120c7c13983850ff21fc446786c10eae231411a8231044a235443b8bfb066e23bc47f8c6f119508964668235045e08941188233056e42047f4905321520d1c7368279048e377401980a90f75302661288d71202241c46d82350462233c6048c53003e2352629c3212131309611a8233001d241e11a8233001e241a604c56b046a08bc2ac93e897f708d41188339003d241e48388da937310b474e491d90021fdca0f49198076515a486c6471a563092485c3e707f524260b395b0920f0d9c46b48f184265522466c8cd11ca0abc478490383fe0aaa47ac72f281123c615688f10ace15642fa91c9004610842ac801723e23cfa478c0f50c32566a424c84913711056345841491d70ac42fa48e7a282403c17090a6906706bc41948e38ab215ac33e44458eba50321ddc3bb1056211c2228727251114fe29f940691bf18b431995ce91a736bc99448c18b3215dc2dc48bd8d1e16aa0a3c03f0242051c1d446e5959a2d245898b4b16a21b9459a48af8eae3b841c248a39f0a3cec21891869137167c936488b806a3ffa419c23504661b541b047ef8ec23baa3f0c7e11d120fbc88e47e187da0fac74847df841e4c2441d42c191360b023e0c57f07511ee63af94148eef0fbc87046e38ed61ac235fce7f07d63a0a314c3ed07e243ca1e1c68b078517ae30295d32a8d179e3b586b28ad30f3c9a188bc8acb1cec389455787e242322a2c76b056514fe8f183ce899b1a4c18d448d8cce0cbc457447d806a3c5a23dc4a322e911e61d0915488ef1ce438944759ea23cdc8a984311e5510561e188492c19102e675912d223e109c89f44018eee020a1e8c20f2a910f0e2398ff48783482c703439da3ce09d21cdc21718cd0e66a9d8862872f08640e881f703250e3619e9430868b1d5ca06433587764cf2160c7610c51033e2f19624819b10ac89740cb8d7e1d5c3754099a1763c1421590b2805307f43a6402598a63c8a00fc693062d002e471826f001500661a182c10fc24a3a007c1a306b1002e471801f00320e7404c83e9019a002c00780250052027c0ba80cb07d6033c87e90011e1a073c0e590d71b0e3f0a067c17511c60e5c1cc839d031a0e3480a919d1f86073c45682f1226d032e0ba88e307320e748b9902721e2033c0c691231b0e3ea2014c8e3072e0e640879014804b002c04c8399071a009404c800b00520fac1cd918b0016160c01d88e30ad2155c87d87c3101e3854065818d067a19ec99640cb8132003c1cb839926ed00a6005803b001e02641f488e30ad200a400f801907320e6c1ce917122e6409c878842b014e0cd406580f9013e05d40c683371f520b2c8bc84a51f5a42d219ac00b0732409c01d87970f8643ea007c00f004b238c00c809907d2007c04f80f900160e5c1cc839b071a160c02091cb0f861e5c01283eb2316043c80a943917f50096005839901320e3402080f911c60e5c1cd9171021e40542158bfa801f002c1cc8099071a01042c18397004a003c0ba80cd11c60e7413491cb0f861f0440787ef066a40541a283eb233a073c0e591371f860b941dfc12124490d161cb8399202a0e748b980cf2246072c17288ad1f510cd62c18175063e15a42ab8399073a38541a286750d4258b41df83eb22e641cc60483351f52477c85a43bf8b06467483c8c09066a3f0c8ef90c2804b0e641cd88e6801f003c36c800b01320e6401283bf198e222c3e2838d05ca32821dfc39922f60fac8d940258016033404c88e307321c1c04b9637068a00941c6d02707d640fa012c00b0082472c9a48024868b0e5c1cc839d268e0fac8ce84a3236900960058099004a0e5c00c83991c2a035c80a400f8016033404c8399071a003c1a283bda2460fac89b43458db20e74385870d236e0d14820919f0b020bb4979400f819a002c1c686d90af6331c444888b101e1f146b2800e871b0e6c1ce9185205e0ef4894400f801e23041c643bd80821b64385918f09460bb4451438da01a073c7774345839e3d0a067c399039e3cb2007d44d2019003628f851d0919002e06688e3071a0e5c1cc839b073a45148a6915520360f0423e800b08f20034791800f08160184a01400f8ad20e5c2be858122c233548b1400d868a072c066400b868a03341cb901b077e0e5c04c901b001645841a280cd078211f41c68399228a0e6c8a6839d22aa00342e084cd001d00362e0857d001a001423d82410abe1eec1de92110829002e1a280cd072e406c1e0847d073a45541cd914d073245142a283c303963c8c01c84750a7e150c2a382410f761f0c90788370f2e123400583d10802033a23ac397203603341e0834503963c8c01c854508fa089c1ce9155073645341cc914501320e34007812508f6) (ReplayFast.packedGroup 6 0x315c6ff8b2f886e36ea396c72d1b2a1cd65fc84611be21c2c39a858b0cfa193c698472d9bf20e7c61e83e90e5a2cba61ec5251d96376c2528c8a982f11846f881cf17f114962928bf8980f073464a4bf988c237c45f28bf900bf017c64a81cb18ad2fe61788d7097cb334c136813e924730fc6a3474380420a3209fc13f040e080c0fa81fd1aa11cd639a82db05b22fe239acd710e6a1d0c09f82e31ac611846f8870b20fd1d0e39a82b504da313239acd710a4b2f9464a426592460c84492413f8e6a37e4535829305de1494a428ce9027e366461f8da707d6311c408879104ca0c7c60b8c431879149639a829305aa0bbc5358df90a4e14943a18d411d8e30fc9638da704de301c61e47438e6a0a4c16a82e70e85301e9cc88be8e87091418f84611be2148c29287431b6e34723a1c58d0e86080c18d864f059600548f3473588c237c439a8c5b180e3384174949a980f1cd462d82ed05ca35fc5f2c461039a37c239ad485063e2f9460384611be2316c38587350e861ae433c4c5b98b633841778c6a98b70bac1768ca897cb0c7c3a18203048a0c6c62d831f08c237c48ef81cd17ca32c41688cb898b738141768cd2988700c40418c4318b5305e6b18ca902ee30f2603cc07182e31e41728c7a982f0bac1788d42980f32d463582e719712c661918b18964f081c10181f503fa2c9a486c34312192f9e2c082e12acd2ee617195ae965f2f9c6d94b279aa230b40bb8c948e7b29ec27c8a728bcf140c27a8a8688c3148c2308a5f0e7a179c2308525164e362c2308525065a273c27a89cc964f11842928b2693a7274c5ae89bd06622b3a39eccc509e61cf439a81f503fa2cbc3898de303a92cbe1b184610a4a499c593cb5709ea2d522f3c1751996187423084f30a4a2eec2f38d8b164e2ee41f48df9165e19046038d9f182e15dc2db887f0f1e203c6da8c1d0066306c0418c5b80b6366260bc4f31b92305ca2d8c5b19793726279873d04061cd40fa870f1d9632f41368a6b031d367e39e87350a4a14a4727841d273e1c3a62dc5270a4a3b3c804958f18b5305e0fa81fd03a6315c09d805e965f1cf4101873503ea305c597870e982f07d40fe920524be074a603c6a1067a37e46a38c170c8213425dcc5230a520ac42334b278a4614a404e8c068bcf0c7c66584610e8614946c58b2709ea2d541978321175e179c5924b27863e1d0c2928b57065e0c845dc8b270bcf179c12582452909362e57a84f515e1332e6c58cc588c2148c2928c51977631445db4cbd8a4a332c65e8ba71989362e6c58ecf08c213cc39e87350a4a14a46ed8de30e1e3814725849f1b3e37226f1cecf1bb611849808d95093a2962628cbc109fa2eaa5ddcc510a0613d45dd4dd182b650526c5c4f303fa07d4a5681d298a32ec427c8ba891f323e457d4c4d9a620b7c669439b873628d25b7c5630aaa17d2597d301032111862308b2f1b9210bc5b7446188c22cbe7278c4c88c311842918529165e3142230c5250a52118420e8d8b1b91368e02d805d1b31362e31b842d1bfd31866d983f31b29118631b84608e8f00446f144618e8e1cf462685db18a211846308dd1084e368a630c433085a362a230c04f0aa6488423091fc98a33144630842f1ba1314621c842d18a131362928529249241dc7fa8da3087231327fac433086a31827d6c4990c9a1b143894f85a3ee0ebc008855107c53e0e28294769eef1d549a74f758d163fd27a8c6352bf93d3e7fb82f71f053a0e282880487830f04a22466f8b060104251866e98bb3a0c0b584c2835f06bc36a889d06ba1764480c78b267523e6a7d8af709fe2c1a479c6050f4523a628292d491b70bdc7ba46ed9bba00cc3dd87c30f7a47a43c7835ba3f63b8c17d88da848f091c376845906b523962f18c4891b716e462e808291af05640ad85ba8ddb1bb41ad48c786c64c621adc8f9044a0d8c1ad46ed918e239447488db0dda38fc48046ed919a08941b187571c32564c40087fb0fee2234706941f11e610c421788330dda235a79bc1fb03e656ca79ac5fb0321348e0388d228dd31d4c332832f0dd24d5c7a74f2d835e1b54a09849706b93cae6c381d2910b086495f81d085f30be44424f05a0260b8c7f440f381e600aa775c1e502fd3b8610c81f703a23a4606980d50bf53a0e2608d6b0d2a0b2a475c0b3009e035c2c385cd11d533660f8806324850f3666c83cc891704842454b1b8e821ccc3594239844e08e23d1c5051eed1df6106807d0f4655322dec053286d16ee3be93368a7b16f429e85ba8b431684ad4484990920f0a005c00b163532460058c909cff002cb0c4e0f801657b26fac00b2c0d06b600581ac9b5f002ca234d8780164e2a6b2c00b2b953586005959c9a57002c99f461180161842684c00b2ab934060058d6099d7002ca084c8180164d52459c00b116531be0058f3498cf002c9d64c5380164b42612c00b24b9076e00581da963b002c9204a2d80162c722fdc00b145915b600585fa811f002c047402b801600aa013c00b0ad9005e013801702a1302601d8ef097f71a4471b402983f600a2494c21307151bb63ab86ec920f0d8c6fa428fa8b60a3a482c42b2bfd23fe10b8c808fe308443f848fd8ec654f20efc5a503bd041601c8104810b058c0424491842e24a20d4c1a9092123be34695b491db02c49e343c587e6)))) (q (q (ReplayFast.packedGroup 6 0x449e10d81d29fcf14a44414f2f98ce04d2595c6f916553c7e8028fe705c63d5a713cf1f1c4e0fc4797512380be0f8288fc1bb0269444e75b916107e246ca87dc765103d3c7e78f8f2707de389262ec78b18b92d965b18b5509ee2d92879c4ab1929438664a84af22d12c6656b8b19138135fe2e58d338d9e009a4a4d37b0d32009a15fd16321ce42bc8af82bf20d913566998d7f09aa410a490c94b12420c9c4a450df895e3d1285fc3d90b5542ee2ce92dea15754d471550a9809a47f284cc45525c9249610889249637324458d43c18d460f02846c6511f6704c49574b2b8e0a09c2195cb2b06553b6ea928fb29da33b3476d84291da10cae1958b14a11308640e94fab895e12b48ae4f998b420f8a721ce431f4639241f68faa9c873e641f883eb1c853e6672083ef1f311a6e34d8697004d0d3e14888cd07020a041a785fb041142066e680d702e6276283fc5d504e141de8f586b6943b4bf450e4c6d98da4582839c6ad0d5e09c261cc2191871402681f901b07d6409a7ffce57207e0fc480d47f58fea06041f88d068b9f173c0134ff7804205ca0bec14302f93b1e3c681bf03663b1a7fac6530cfd3f4e1a780b928c53f2e37b870304e13efe95894629ae301c46b84fb9816a03da7ced0d7226e1a8c89d4e6984320742732c4472489398e6c88c1907e235da0a5cfd30295155e7318e690aae3992734c3eb07da39a27c3c5f90d8a009a745cd650d651f863f08e8b22253d467a094fd1e450afe3518573057d3d262d58b1c9ccf399c0bb8f709e0b1d943884ef583f207c40ea4edf838a06e41044ecf8d3a1722765c04f23f93b1e0b98208896304842584e8ba24e0fc47454ebd8432480a727d0df05ee3e1a708c45108d538262c385f49c0b068c4414dff8aea384269bc05b0b3234da6fcc2ef202537c64ec80d69bdb1dac94c91510a5209826f1ce370d6e16146b24ddb825600aa088c111020e08221b6c58b06d9375e58e870e9b9317ec91e4db7903627cc4fb8db5865228226d9c1ad09d9369e05f802a9b4704bc0b94d9f8d22536a6ccc0bb016e1eaa6cac2f72275363e32982ca9b1b0bcc16c90be9b1737d42774d7f9a660bdc6bec2df218d069e0d581a700551ad635a868d059535c625f93a49a83060c0c48d41036216b26b6c0bb08452cae19383331655358e0f893409ac30dfc0b282089aa303bc072846c9a8f086c3a642bd857a3c147ac4d43869248aa6a0c24713b23202698c7690a1e14ea691d3a92b0e064268ec27100be34f267ac22102ce064a674c0f10555338614e85d899a7111c9724ccb80de01ac1044659826e19647044cc587e23f5a265c4cb093532f62bf92fa8f0712bc3c18ebd0f8132e60108150996b06c41044cb1898a4a5c0b58150995335f41708d1a992b32546548fbf09523e72654c49d093e3e9a64acfb91f9531ee05c820898f3294452385e314a931ae19e819498cf108420f85d509d931866c38208958f161456382050c92192c62685f298b71a4435c4c57aac2395a02fc05f1a45168602f85a0989b017c7a848df80be237a621c05f297d30f602f8d6c9873017c6c645c980be1722616c05f1bd9167602f859c984b017c77a4c1d80be375a005c05f0015305e02f9494980f017ca814bf980be591a5f2c05f2c4d125602f8494964f017c67a4a6b80be35824ecc05f2a15194602f86509247017cae748b380be56aa441c05f2111207e02f95d88f57017c91946bb80be1aea329c05f0ca51e3602f93e08e9b017c9f3466f80be22ca098c05f0261190602f8c668bcb017c9ba45ad80be49e22d1c05f103d14a602f85a28a4b017c612452380be220a230c05f24710a4e02f921684e3017c3a6420980be0822103c751299d080e10c8d49032507f628a92c083eb017c69183e2827f1db4afb405f80be0fa42d6405f8a460a4c09f8207040607d40fe85ad07ee36cc6fc86410aea17946ed805f259612946238807101247a48fd8461290a149466982711aa23d24195933688c314a4702405f88c2017c6f845298a46128c62388110f5614a22f2c5ad052637e41fb8db30a463b2c76790091c0a325469884af24fe311a294c523007e04fc91645258a4a148e6ca82930a4614a41fc94828b5b0a4c29185292905149e31e866e8a4b04fc7eb42938b5a1494616829319a6149c3c68df90b0604fc29185290c8253543de91fb0bca11aa3c6c13f0a4614a46308df908d653542bb861d0e6b1ef48fd8d248a4f16b4616829319a604fc07c852718c255d46fc45278b5a03e42928c2d0526334c09f85270a520e7c2c1956519d21cb697283fa8b5b1494616829319a637e409f85230a5219046d194d50aee16b43de80f923f616dc30e846c8a4b30b4293852907d23b7c6fc429394d607d4101826d031e0a4c09f8e05192a2c9c4d184af187e3652149cdf904da0a4c292892304da0a4c29287350e5a3b2c3c68c3f1b1d1e3614981771b4600c4041878d244604fc09081448e6b0fa402a8d948e5b09b41498525187e3072292c9d91d9630b4103820303ea07f46a88ddb273254020a0c55d0cf504fe09f826d17f211846f88c070282381417b8cd282832f946fc872d0e6a05046ca83f1185905066ca85251d96050460b84611be22fe42928df9290a30f42bb8641007a1c2c1d4880923f623042db86a10c3a197c61c4c3d9b2a) (ReplayFast.packedGroup 6 0xfec22a83e6aa1309c42d0869e80ff00d403f550582263b2a9fec11323f9484e9fe9213195d540e2c28b6f0cf554062cc84d0a9fb0a84a82530b8c0a4c2a1afc13306bd34b6696900d05d2410a727ce4f1ff553ee80090d705e6441aa74c12f05995396165878b199d2dc6aa4838b16e22fd2a6bcac906ce2c3a573cae7171942f608f812121793e7e7cf901b05be42baa13d0c11f820b7c81e4b739f3e3edc24e8fc0967b12848aa4b39a62e2902575d4d707c92b9ea3b8b4686d32ce41b48b7295c3509c59e8aec95332b9c56f8acd15322bac2f58ae0a18b41047e282df218947368e6954aa9b731bc1554f49991e3d2247cc8f924ed40de81b8f61094e410a8dfc581237d0d461a883709fd70c1c1a58208920f241c17982d92165241e81182dd1fd50af648382bca9af49ec2d054d58556534630c9526a99f518c155544783ee511a0d6c1ad09e123ce0e482248e8b084447947378e8a1cdc35854cd838606dc1045169859a53ac593412f825e45a285fd0bf163943ce30585aaa1c30a4c0a84c95a1c2325425690f2a9971db43b48678a1cb1db487254bf8d261ac2a5bc7450e6e1aca76dcf0b1c7a0bac768ced11db610c421b8f9a8be716142e486ef0be552d683f841ca963158c20e4ae995d24c5c5664d758de619f21b9cd750ac60dcaa56d5230c9e4a6e099812f25360b22a52d07f0845527e3b286b2a93b19f4a4dd4eb124541fe2e8907e891f123c452485faa1a217a460cb0128ee2b42091c8c10aee048aa4ac2052c29524e3799482a9231bc4a41548d8ce6149282bc5d70ba641ca77ccef900f6415a9adc72326b5446e223948d2235523e3b686b08e271d94389485f90be09c2a45d50d0842107c3689072a9134abc96f54858a2607629abd3571301520e39c872f0d6151ce5319467930a28d41a38a5ea8af131c260816b0761515624e91a0a89b161437d85c90be9405e2b195ba806f54cc01b8eee9ddb3bb480b901d085e3ba280bc42708563bc2776ceed202e10d4818544783de07420a3c4a5028d4a061089280872b10dc1ca422b841e08aa6d7c2251b5d29ae10c8a6aa74b083cae051c9840247220bec33102f91e0e01f87829dc3089477044098eba10225dcc4af1771402e32b93a4851f3b1414746cd87f2402a0efc07103bd06a636681a8a88313642a984230042155424c5275812a023404d8247005514a612285288a9b1d4c31143958b8649d2124c54d072908ae3028248815308ac0544387841e0e1a6a5cd4b1ad550e628995a0a8230864ad3540394be4c5c51a4f9185e20bcc7c853ffa2ba458c2568f9e9c630ac41238e309fe70bcc16e8ff2a5ff52243aa8b74a5b70c64a728a2ca2b708946408e68a1e71284879915aa473230c8db4d2ba9ca34aa58ac32f064a2c528bbd0011916439a58ccb19136b45dc4d38321136945de193832d157543de21490f6a2d304cc1044917844a33aa0d5c0210356245a59dce7d086e3a120f1cadf17062cec5c281e31641449668a8f95201a0b7c852502f9dde10c48174e8fa24a3a3a89ec99d25fe2aca759c56d09893aae8d6903d22ee51947594e3198a648e2714ceab1c5210a47184eab886e10ac75550e1a2d2438496d8c94a24b44f480787f322494fd6098859c87331d541cc8530a7d328cc529832f13f1283e5298a330652283a9f3c6911a052646a5d899129d2290a9bac98d15160ccc51f4115822a04241044949929209c266fca2119bd22de107836b116d25fe4c0898d12fe4dd29f0c7670e294f1e72a8e4305e21f829d6ca4f262e28ca9d2c34d0591035605d841e81a7034c06a802aa7474bec53a53a1948a141451a5399869a2c9a6a3cd4706e14e2e26d8516a6f7135c5115375a69e20129b2c6cb13654d8e98b8a8aa6af4c5c4c653558e761c520bdca1702f54d3e4c98505130925fe4c9836712fd2a4e3ae87571525445e25784a7222d0e163ae8384a693297c98c8a34a68f050c51c534394664c645275341a826125c8c2452980ce14a299fca05262e27da996ca33260f499c52745238ab6158c34f8522a5fb16848a2455f8726157a88fd245223d4beea65948ea5f313f45404e8b94be4b5451a4635892e4b7a2f7c5ef0bda18d46b28e8b0dde3132979c585257110460108410a5a32b1c74552cb8596361260fc293183d4b1e5aa931917554ae64918674a5631a642d550bf8d3242fa94ecd87017d4a6e1be8208a51f01c40b383e6a41316649048ee29a6f15dc69b52898aa24be293fc5fb00560a4c0c952798bae0a2293bcaf728ee2b3a44dc391113547562eb82709e2b3c5421891d4a4db4374783843721a1497643b95d71ad5490675b91b3208255d48bd49cb96fe4b545a249bb89e64b524d9c7670e2126c64d989cb13620ca44dd4cfb8dee172c2fc4b238d2205ca4d9ccfb064e0ccc59147b1968a4c5c5bf432ba9220cac4d989bc86570caca45430182b21ec4180523d897609c291cc5db004d48ce0f98201031d48b673c82088d531d64354522381661142456c17711594876213918c936f26dc923521b86fa09c4699c5231a65485e6b286b0a41717242f951c9825e363a8c2c6d52741237e2c288df0cf942060e190809fef006c7fb5175836e276461e801101ad45c602f83e6a2af194495751538aa2220a8a2c05f07c944fe491867b0aa21a7a896c55126e5)) (q (ReplayFast.packedGroup 6 0xbf40a7814d113a086422e924308aa07cc3c1836303660dc41be86bf26520594398874118f604d49a446bf86fa306413a91e70c7218c42a8855522ae1a7c35f813516291e0e10c91dd032d07ce17e8523051e053c0d8827503e6479a291c28f05fa053c44e81750562148c78495f321c5148e33c882d222243bc88790611d0e15c401a805b1e2d0bf644e828f0432564417e8a0f051e4ad410c92bf257a0d8c0b092331ac6480cac8845d0cf2306498c86390c622adc8ab8c9485fb0ac4123828f256a086444e92bf03a603042918275009a17ec15780b321c60bf2291c28f256a086444e92bf03a605849198d632406564495e845d08aa19e41b886390c62455c8e48523192a504c3c1923b16ca438c98b8baa96eb3b1413a4b1f963e2dd244ec637113939eea2d8274913b0a3c13a889d1cc606d49b981f38aa208648ed81f3141d398e0ca828e956f2adc58b832516d12276147889d039a065244ec28f1cc60abc13a8219110a053c0da937320b2154c44e851708ba563244ec89d0512530c6b081ae83e7490c0f983fb00be542a731c28f039606526bbc9e1267a28da6aec05b0b324aaa44ec89d19bd349e68b84f098f708248ab80b718cd2ade5048ad106522ada0fac44f03e9306651f8a8b06522862609c05f041207d4077802a97ab017c10480b500551a6e34d9328891b27ec531893714b628d42468a5896372d145bc896317062dec2468ade942b285453c832914712c5698c89b596ba2c545674903816a31ea317c9fb14c60cbc51a462984264d62147c28f0c5e18a41f4943508b24752132c265124118a6147909d0c5e117431448f9920613323bbc1dd1c4e10e421b90b88d7f0df4a0994b48d670f7c1f0855b1a4d18be4c8909c8c534544884439d8aa20e721a6d02b04e90c6e3bb86290d7d0bf61588b45155a258c5c1875d1e250a3e17e828f06361dac00f84cd0d2605a4359834d22850a3e18d828f0d6d17be98c89b4851f0c6c14782750486004431782430022436a17ec31b0bde18dc13a828f06360bf460c867323ce004418d90db0c5f23e488442fd86361adc18d828f04ea1a8430e858d23ce0054a91862f06fa337c17e462f863618c431748f99c6e2b6c369c68f2a4d18be3b58b1a851f0c6c2f7828e869b0d34318881e8bdf1a4c00f876b0d6613340b491430bde182632792c504e917be30486ba851f0c6c3b582b1048e23e413a8bd50c5e0a3c2c485ef23ce0abc1b88013002a068c9ec8d8f0da64b425eac27506361dac158861d182635745ea4d1b88960822609c8f904ea0c6c3b586a1056218746098bd520560134aea908091f30c6c13a88f90c6e187468d48f98c6e09d447c831b0ed60ac493682af1aba3c2466f81af0a2d35766e6804d2056035caea94b7003602cc0b990e921c523e618d86a10562091c30e8275182623e42f78d1b983240ac5ea48f98c3a39ec15791f5035e187473d94d911f20dac51a4c139826364258dc9232589182615882470c12182c58d4c19a6da26ca17ec0671832398c6bb8d1b00b614f42cc82fd2669304e0338c132a023572840c0d70036420250fc993143e2912296c20d00fa036c946852c9a1b343448f553f930a28d41938a10a9db291498b8a8ca9b32d7c98b8bc0a8c30d54aab531bac26145a911d23729da040a8eac76b1c6e4a6456d86911165442e98c89809a1b34344995109a9b2260a86dcbfb1c6e1a3ca85505985621874a9f8e7ba1b6434473d83f120b143de83f92268eff170c3bf4e9d886e3a7286fc0ad24453c3e72384af1d71388686f8ed4967751848ea8c9a93632cec710431b8c6e43dc56d89b1213a3c3c4cd831b088e3cfc4e950f7a13a3c3c97749b1936209d40268f0f05622b6c06b801b2212512487b5109933642724d8c275009a427478782b113625124318846701ae006c05980ad08a243de1f28551250d427631b861d17aa569c84e4e7d92664c5c4a04777a1d61ddc73e50e9838a276284ec275009a56aa7c7c0b708453c4e494931b1bd53c3e31b90f68f0743a48858f8f0f064272784cf091e1e10d421b91089e1f3c4c2198f0ea1ef264487b95b18c3a2f52ad7d3e5113a5612aa8cb592aa22efa87bc275009a0ac4ad780d7003643dc94385512a15501643388fca1f349aca0294eca1ef51244cd50e3a1f2438c21990f6ab5f09d402683e92b570ac430e80d7016656aa87cd0ed2212109c87c55aba2063a0482e90e7220a43d401a8599085237fa82cd0db1cf6434482c8035159549b6a9f804d24d954fea9f95f324d956a60fc8074ab4f440c74083f121cd4aae95585b6a1c743a421690e29e1343b487484391e111dfe2be877f048156863288492ab3b44ec88c84a32261566e03e853ea7ef4fdc8e55599a1ce36ec80055698e0e17daab3d5870329558622e955d9c7e17da9c7c76f271d555e2eb86d6aa9b575c18d554b825e0b2aa7dcf292a9534b669694faaa9754241fd513fa27e09c2947d28f07f508066b8845083e707cc1008196a54f07c4953554786ee0652aa2c283055554f630c871901ea5662a9dc0db25190c6ea2483df1a9a169418d5537997e538c15555358bb23cfaa86c6192a19549e34883e497ab3a0488190e707e2537482e91031e1a2f5487351898852462270bd1b31c2e3adaa92ce5707de409aa86c0f50555426684c83faaa17) (q (ReplayFast.packedGroup 6 0x2714293443d866e564221dc2bd1bf20cdc165420b8bee38fc12d945b04160af431a420b84b63734a2d80c116de17dc2ee82cb059a0dfc9eb86cb27b632fc8fe8bf705420a7c2c3809504ea0c7c18383090e9a3b7c138820b043a1d3c3618a0911fe42cc64a902d28be0ff43f28ad7161a2dc462488010e4e20a463e843b095210f23f2c5010fca14d212dc25b129e05340a7821916de17dc123809d056603c477693d51e2647742b281d714d6068412b94ce9e27096c4a7814f029a03c41c0925f0bee08645b781b50e021bd465c8ebd1ac2058ca7d4eeda84619fc0b28c24929f3b9c12d9447184a39a40d09463043217dc0fe95811f9e0aca31acf591411149e4fa8a0113f627fc5018f1313e5026606680991dd9096e2fb8e3f056618d42fb8b6f0a4e0c7c19f826704e63d5c8e795370aa2161c235825b129d3d664bd8a05068e27da4a7d1ab256648644a74f578702497c7ab8cb901ea11aa7abc33f070205b41858171183a53441fd4527856618d4762813b16de17dc29391dd08ee494433f899b213e23fc50490b3213a2812293c6351d8a17dc36c8b6f07d2497c28992bb0a4d3abe12a94488a4f34b44c885268c6b3b9c31a858904c654dc15946358c6a0cfc31a85f703b214547738df91412266c15990b31d5e08f4a9b4eaf87022dbc2fb826904b20a9460e869f1d5e161c2fa85cd1c213abe7c484bb07f518d631a831f06fe17dc0ec851509e652147738b6f0566099ca9b85871d5e0a8460e83090d3a0af424992df11813abe0ec85151f9d18d62fb81d90a2a511c7738df914120acc8598255062a5124a9b85870c69393e10c8247213e37e4a11812b0cfe053c0d18d6101e611aa4cac995141137e67278eaf1eae37e47ac4f5785d20b9c7b44e4f9c9e3e4480282f51ead024e049894b811600aa231c2151295096e046825b02da118a757c2eb05ca0bb47cb4e999d323aba8f6d2e704c1149e800910721ce149c87e51e784c209d279cc7312a853b561fd845307cd38ce94781969b2b0fe4aa34995932e0ccc4ca4a9f825e0b1a361ca9f28021b0c7b04af99daa3d142538f38959f099c03a49a193422ad45678a9b04562be2584c723265d2b567b08fc31573391c3f98fa8953f3e546ca900c934b2c2456a8ab9134a08ac54f4e1b9c3a386c17b8e329c2338442374ad39cf2074a559c221032121265618ad51566212456951d587e635aa8ddcfc12362129c8cd51a385c6473c03a5181aaf23ae2708c3f31c210ef61de9118a2ab0054a1f4f939f260bdc890514b86fa0b1a04cc2f305b20262891cbe503a133c66789122a27b42bc887c3ed21693a9e17b8e429ce30fac738490192020b22313ceb909463ab216ec7230c4d0b6e16e913b1f8e0b6c86342e3844a3a9ca0842dd85ba0bd417190a485bb3dfc16e8f949fe73fcc4a44aa98ca22aa2877c2fb067d43a63b69216a1c714dc90550dba7560af457150cb806a00fc71a5059a0b22e4a4a7cb431f7523fe57c894f159e23fc57b50bfa93619ea85cce3b24525202851d2b31d9215746c54f0195a2499c580474b8e963b8a773c1f903e20742449c44f07f51aa69338b46869707dc1a5831c8c4b2cdc0a88a2d02560c721abc5b30c4a224c3544029860e0c241ab802904111cb6229872c819b3b9c78090a10856033417090a280c30184ad140f381de03ca30dc5c90c3609c22b2c7330ac92fe60978bf888ef1cc423b5019a5d2392a7d3c3dd2561104624992af0822528278ec4f105e6395268dcca51a3532de65c8190835306a41634ca9995232da6d3c185041103360668f1c997307040da820896c70bc41798fa6966f004c65c4aa9a576136c91e9018915f2d8c5548b3709ae2d821b3c367115d0f5e1eb844f088e369a3f3c5990fcd42ce4d18ad1068e2c027ddcf311f75428680390a105c2448255dc65727c92a8656b8abb1542269c1158b0ca13b140498b913c86af08241ab94e8a10328b418e506185920af281cc89507a1408e8098dbb22413fce39d90be9e2713ec42447b59e261ed47f950198ca24aca5a1cb4323d93fce80c90229e27412481c901c9d6346ec8b284a323453a667588e99093e3a8a27ccb0509f22bfa5bacaff09ee2bc25a1cb4309522dd25a1d45522c52c2e27a850316152bd67898af509ea2bda1b4cff306d20dac1b28b42a0b313e45c54ff3a9ae2b5a7f8c1a509d53f3ea86846a9f772eac5d68b5511fe25aa78bd1dd1ada0c72789c50109f62c1a753c1d703423202743c67f059605840c84d6d83b24a84a1148e79ada239a6c6c2d91b1a0bcc24e90b28f6b12a424e903a86f70dec3da4e7b892653acad04e63a42a4cda6b6cff320920b648654c7b98f635b416e8ff09adb431c16c904298f744ec85282e1201930f62e68d6c98534a6c1654b75893e45525b2c5a1004d2c567ae8d8f05792ade47e93151aa9289e5388a3706ce289a4cbca9715560cc44cb489d837a37c23c1c1c5037230f23a1d27d1d4210e471246bf83664afa291cfcf25b23eec2518fa289e33a9c8c0914b07de45b217ec5d706aa1d0c5fc428f9bea13c20f9c1f3051e0bf413a434d839a4b3217ecc29032907ce17e8b7505fa07cc1478219257e0d34adb8884869b39ec17ec28f05fa07cc73195b1039607241a6871683e707cc14782fda3b636da0f9d5a70c6e148c9f48523051e) (ReplayFast.packedGroup 6 0x4cac0b08ee10ac230fc1f98113055a5044279928523a245bc728929d043e0644770941b216a13541b787e48ac3087c0c88ee102c6506c22b845f05620fec4218f2903be1584748941122de2cac2d083710daa145a61dd4c31876301a994cf1505ca3c2a98ad2b7140d454e10f8c3f22a647c2974c6b71a0619f296ccd032c8548ce91993a2a5a33cfc4fd52c18ed254628c1c5a107c939b62ae8e79281538a60c28e6c8f633c545234419a5fa10643d848ff9c5223fa8b7c7050ee11aa63548b8c9d8345bc76083ed2305433e50a911e9fa319548cc8a0a9e9f3d3c867904f05be3f4295fc23100e600aa958c58b07654aaeb1c85710af245b2951d643110502ee05d8420a53b3ecca759156828315440a0529b865228da947ca75263228e2946ca0f2759479e54485b3151539b602b8d0086a70ac4a8140b981720d4c6ef94e89ca304bc8f34907ac72241c8b6857922d5241e2b8857322dd01fe72889071cda01fc1708e949cdb241c03f8e6c9ca3401c03f8e508737296c52f839b14c536d621988c896630c841978b30957b36d455e527d910609d203fc035282e01fa90ec433243949b60ca93730aa238ca933cf9d2a3a294a925c67f0aaa4dcc8645215941e2ba28f3d54b29d6363a562c2ef158946fe25d83e4a373138406a4f4d9e2a11d41798e3c8f633cfc56d87b09e3738ec155950d2a353c5678a8f1a9e8f46e47938f4d08663d1a8dcd1bf22d610d48dc51bf887210dc8b2518d981e2dbc93645f38e721cbc2f9517b93f227f450089f326a627728a9d15304e943262ae91e6a16b0c7c15880f909aa490495b8ad8a14316043ba4fd38aee15cc2b8904e961b46045868fbb207d2c36a9282e11ce60fbc85a4ad995b251dc5864eb7a3663adc820946522f53f2675f93488da3424489a90c1235e40f48cd85c3121913a6a09929f051a1b442744fbb85c2430a7d8d0c123620b8481e4ebf887210bc8c648958b662252750c5870bea538c5fe95a50b9a00449e74e978482554c8df4e499d7e392417b8e5a93831cfc3884925a08e3f2416f90c889231244492495f89222704106895e9c4b30cc0da805e9383124449289c08a6b1d5429a4c5da4ce4e824dccea113723a5a5b2c43308523ec247fcea11d2e10c471248ef9ad63172386c1c51be110461398637048e50ec2088585158e1bec377870d0d5a19c45b283fa8e1b104431b9502882308b447f870d1f763f4c2299483191223bc5a1869108213f4e7dd870d0c6e23fc11683fb290632244778b430d22124ca50844708d53eeeab0870d0c6e23fc159822d0eca50ec133831f07f63d74a418c890b421c4c348924b055651c41b788911f753efe4a788c08e1b08b428a8fd30c6e2dbc116870d11fe0acc3b2833d067250ec133921508d61d04348950d0a26568496f8b370cfe06d47df4fd3845a18dc47f833904da14545b7870d09e60c7c85088c091ff08b431b943b22fe3f4c19b92c103fa2dbc38186f711fd3f4e31b822d22fe07f43819409063e18dc19f822d03fa1bdc1fd82b322fe50ec1338b6f08d61134223950d11260f4c7e594a11fa60c2c24982091686070c7dd50a198f619fc3614907920e4282936cbfd0d3e5132830c37120c148f69a7898c924b0854492514b8b1253fa6c7d14b1b1d135e4fe89fb13ba280c26b89f4a4674bec2838a8c89ff2f8427f8bda913b012c44e4b658b922d9290bc9f728ee281290acc1d24171864235520381b6038c49c51ab815a03da8bfc70d03f945c64fb9147a4ce281288fca3924ce29d2853c0571a92074cad48f2a89a7134c48a50999d7239cc1708e569e073d1478182e11ddd2f4628d851f0a422f42807c08b1e693ac6294826088c7118c56b4e99a13207ca580d1370b32419257dcafb16022c3c2838af695f73a64578850315f53a66280850516092fc63af8dd0961744ec89884a71f292c1e80790a705a64362376c5770dd913f68808f0d086a439a27cc4f916162c3c27e8b06847308e43da4bdd89ee14145ee447b8a0213ec2838bf084733a6475887f3228e11ec8bf4079818601e411c511ba7be37e285dc7cd2b5d42ce1fb911a8c031cbc300509d86664e927d3c6151f4d123e3b68c5a81db03b4aa2416b82d6123a6edc2351bb5173e11985ce919f233c12350058e6242ea7e7c01b253938161be8e04879b0e441e64f97836e447a374c36b0dd1243616c890c9cff161473f46018e764e622ffc5ff0c0221ba27cc4f916013e46a7e82fc97971a5495d49d593aa2f241a38bca9e7737e433f909e9aff35fc9f24ab18c062ac276bced71e96129c79d4f8996722a227acc9e1262e27b27abcd8703ad3c4e12c82aa9c9f49440ff93e29953099c5fbd50d05650d7e165835f05912bd6095867f15760b1a421c84315e92dd638c82b28603286418093569433283498b8a18897f12fc1044b719b9a4f5c16742fd85fa09c257ad29107f6506c8b848ff87f611ac22683d32a1120a616582c902664a8a12dc2550565082e133887683fb2dbc2fb825b28b6082c0e5804b08ee57cc8fe945f27ae20a40fe92bb252e06c40de804b01ae02b46b088ff0a4d253e57a8b75160123fea11804b01ae02b40de81cb1c9e239c0c28a2b195232d2414c25b041610ee0258dcd02a1082e12d8dcd28b62dbc2fb820b04320274b0e843b087a0b2c9ea92af0fcb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0411585dd063e0ab4089835709e607621abc2b106ad119619c863486af15ac56c431d8422085c4ce42c58232042c1338113055a08ac160826d0b4e0ce418e82b10bee115c38182c506c60c7c26a9170863b0ac42fb870316de47442ee831f08ca230cadc81a5033e352473c910d063a40143408356918738247678ea08b4f08ac15885f7118a0464085826702260ab4160826d00fe0cfc2d384571c5e3f2c34882b116de30a42fb95b906de06943f245a785622dbc61485f70dee1c0c8e88363063e119499395b9034a067c853861b089a40147df87f50d510b06115826d063e0ac4111845f08b6169c2fb8b6f0ed20ab4717810b11860ce401482bd0581230e1588b6f044601fc61488c3067d0d5e1588a4b14ee0d5c53c45a784560ac42fb91d10e065462278ca510b4e2922115c4f1045609b44f944f184560464156810b04da0ac422f845b09e20ce448b44f188be08ac156826d063e13c21a5c45b08be3e12115c2ad063e0d2c48e833929060d8c485822a923b0d2c03f863506c60c7c2dc935726f2447a485c36300fe0ac448e48e39eb24d247c4860529da178c471890a923b28649ab81591f120e1c0a1911e870f0e1c3dc8a3e870f1d841c3434b88b6117c1a58119055a042c133826d00fe0ac43c9833f0eda04fc72883e11a9a33c48bd801123ee3e5c3fa8a468f271e4c43b83df1a9a39b467846a780fe0ac451a8a47130a2984107889507050d2e08c82ad021609b41a586a7067224744f94ad5940a27dc4fd8f83141527ce18f86c3267d272ea23874c923b0ac422f845b122f1db472888c3857a04fc8bd46a786960ab413686a7118502e618380b90411230e03f86c30c691a9e18f845f09e31b0c160434b84da044c08c82ad0216099c278833911860d8c03f82b101f203ac35384570c6a13541838309058a08248b7834b24564914755928f1f922be2353c363063e4cfc7ac86050b724cb494786670d4d230e08c810b08b61e4c22f831f09aa0b023c9c2b1060e0b143b48d46858b0c1c0979169058a48b2160c07f056228244ee89f713f2281c4bd85b30c0a0b02278c26d02260464156810b09e115ae03f82b1154251dc4ce8a9704224992278c91709e2115c03f833f0d420d8c8e280f9290608ac3c99507185223bc10485631fee108475b8ad5269215ac461422b80fe0ac450289dd13ee27cc503897b25aa08ac95b84f32b7913c603f833f0d42471418f80f9267e1e4ca838c290412155489384f32aee247472a8ea709e1247647791f30022368a48bc0f9238a01fc19f86a10eda0ac422d8e510f2601fc19f876d08b6117cafb917a8f27342c0c08d0726fa165c02e80811fa61e4a485c899265e28fa471d32f18ba28fa421c3fd123920ce77f8e2b2aca3bba2dcd3631485169eac58a328b3f1a44644456b85ee40ba20cc65328c209c21cdca35100a297a1a9c5970b3e41e2171c70f259a3d22129c4571215087e2cc825280f7387c03d8e7681d701fc158898f15122a3c9318a4081d3496c2dc407f829201fa073cc81032503960d98da6812f2c0c58285e315e102164e58bbb16fd01fe04b811307361064ac384190736087c03f80e50216039c042819724860f946b892d90281039e0a7814d043e06144198c250412450c0d981a5285a0c7c1cd821f29de0ab419e826d180e0d4c33c8c971c7e4cfc94686d114565472072c07f083205340a780e510864a2c8ed821f055a516413a88830aa215740a085a725d1039615881f901ca039c07480eb254e33ac8ad85590ad654b4471867b292641ca03fc4190736087ca7782ad122e520403f8085248609d489683e480ff245c20c814f029a042c10f94ef07360cf40c2826d1066309403f820883c731ec574407f843e06cc1718059034a4f040ba82b101f2399403f92bb16de1c5c09a81e319be547203fcb431452547403f8ae2922f0e6c20c810b1086245c35b821f24864a2c04282ad29de0ac474882752192220c9598bfd16862b6c50a8ee19e122de2748c6b729de2a649b94917839a0ac4a77821f055a021492592431d2238fc288845b273a245c85d8ee115b65632770c6b71f3a1f8478a8b82953308f456d8a0e922f245c88d8adb18f22a62748c1cd0d6e38cc48b911b15b6485248bd3730aaa4acc48b4e33a7aa4c6a48bc6b724ce28a46db95c6908705340a7821f030a099c41982090366468a419c1cd122e32e220ccc6b043e0644770819502ca5044995941b073605d4942826d08320ebc468856f0aaa3a1c7d984d513fe13547db9037217a489220cc21f03223b84a0882b126560654136928528360e6c20c851108b612546a692df15b6292a20cc057282247440ca819102ca0c7c948932b283645bc23288430a2e0dc441986d508323cd2421d28506de144c54f87e589aa149a388c7330e761c422b0c2bd242d0e6e1cd821f08ae15843f286b7260238cc1fd85510aba169497447e5867a0e6a2b0cc6b07350f6e1a48a9e8737087c1cd924308ae0ab41ed814f0ac209d497291db07f64a2c8a9456188ae087c61f926c87b750c41cdc337043e117c22b8561030a044c085826704da32e46128209153e06cc0d2924507360fcc8d1439b843e0b8c02c83e902ea0ac407c83fb07b63b24293807f0cb6463409a839a80ff2d0c04c8a2900fd158622b845f066e087c158941b0322) (ReplayFast.packedGroup 6 0x1cc496b49cd96c60b124e5c05b0a911a9e3538ade934b15f49fb49a3848e005400e8dcd1e55215e37b87499b9a0b3239bc6cb27f11bde56981d88deb27345bc8baf12d62b645aa467f9e361c622ffc55b0aa64e7c6eb45d39b9a05ca2b2cfa516ca3e842168f9a8ab3147c28e8bb28917095c159440785660a8e1518274845f08bc159826329b50e0642b83aa86ff55fc19f428d851a0a1c2ad85d3070214921abc7410e921594a26899c863300e4a3a943284a7180c55a40df824200c42cb920f106e17fc43789150916101c06f8442840307fc100422ba0d23f54170905283f7131c26187310e7213bc2ce4109808a064a043d2af1685001e31b85f7000e1bdc03f85870b1216140438f37022e08ac075c6b71965021e71f8559000e1bdc10d807f0b1216142aa85dd010e07dc0fd81a5022e06cc23b8c8901d60ab46b6909f0632266c1ab40878ab2001c37b821b00fe03e42c281d70e060dfc1298087297e03ac0848c1e810f01fc19f8c890d2202640438109182d094e37b80f900fe001c2ac821b03ae0dfc1b785552846161c2c485850d6e086c03f85510cfe491c0858117041205b413a82531c762b6c977823c8cff086c2a88117055a49f21bfc5870b1216141bf8d910e6e4d744cd833f134a272a2acc1130ded001e37b81130dee042c31b85f70dee01fc00395b9166e161471f855502921bd48e8821b0b1208242ac8c1d191253f49f294231345156671f855502920a4c61786f50e021d04591867f1c66156233fc3110cfd15663a085890b0a15644d1cc7b0c6915661888bf8800f18dc2fb85131c7e1b648e886f7043601fc07c85870b1216142ac85550ade07e40fd81b50342068c0cf811700ae00ac24c92df145253a4a8e90db057a4b9c7df89a315a20c9c00346f78c6e161c37b8411063933ce5739059171930f66db823c8def161435b86370b0e16242aa822d1c7e11bc23581fd0dee1c0c61e827507f650ec159825707a60954a7d4c3d845a161435b86371c7e11bc0fe836f08d630f41348cf1aa7a0aca659c991047931f60c18a6a805300a46144c5d8e0e4bca5d3d0d321aa43645d390d0988b516413a4c3d87ee11ba278c185288d08c6a7482cd004213c2033c24500ce08c4a464b23903e2c8a612d60f027d303629d876f08d12fc691083b528212eee44a88f095e71d545798f7695f3219c0f29312829718fc08f814a95e707949e64aef841e1a141998c7c91cb180c4724ae9866640e256cc20d00fa1d7419995c928190eee06e923707761e6a55ac0dd041a0cccaa78aa1989220043d087f72646040254dc5cd1bf529e686182d9226d294603f82b114c2261452d8bf114bd286616382c90042377a13fc5c304fd27ce01d93b526d1272e6c88c451966303467949a79426507c4ef4917922e470a4d2cc45086a355a4d0d1e1220126763999354923b544485f4917922e53148b04917886a10cc7a1490b82620ec2471c51128112316138830918851ed6044928a8a9300cc2a4461b846617ec146828b01e2309228ac26303e513c603180f686a70d4ca899178863b17dc11cce3f08dd0886948822100be1164110941b07c106be03e9356819b16bc74d409984da08ac07581af05620c74089821b055a177419c831f00fe17dc5b78bfd0eca4b7433f93d50216497c11c8357019a115c7178e4b013206d460e8c2f0d22305a04cc8e7013228ac9a440cd8bba0ac42fb876525ba2ff45b7867f0436497c11c835700fe13c427981b50dea2cdc617963f182e1a4468e80cd1e3a55da066c7e1019a291a278c2b10bee1d9496e821b03ae30f404c8a5f1f12573451a4239a7aa1d9496e86a10562116c22f813f0a2a0f7c73d84f1145208e43da8d8d22f513c615887e109e10c7615880eb035e17dc38195f7045603ac03f833906390d5e03f82b106ae268455084f7134906be075861b035e1e4ea418f04835f08ac0758339055a186c46288e30562145c0d7831f0f25238e11580eb0672044c10d82ad0c36231418f82b125421e4a462c13f00fe30bc10d940f036a042c60b479399be238a30dc0eb0456073430d8681a90656f230dc0eb04560734a0782ad063e0d8c15888e2863b30bc0858ec6861702049548e0683c70c744d3820f15ad03ae462822b0d023b141588bfd16de17dc089831f00fe0cfc07582ad0436099c085890b1972497c38086f502da0c1c185861b0f262b6c0f1490b88ee3c5a075c0eb118b1a0443bc2b12ab91a0613686808f2701fc19f887704a51a06340811304560ab43c9810b00fe0cfc10d831f056218d446287172542288447147938d0203ae115821b02760c7c1b181b3021608240a980ea8d0309b4115811308b61e4c085807f067e2cdc6e9841f08be561c10d831f25a2231438b8680918b32e41838c7a8f2708ac22f958708b601fc10d82ad0562099c085833f0f262b6c71f88c3973a31e48db47218bae0a2a1c3cf031d7e3ec2075c07f01d645c41c393568d03075c9509245026a47d434046a7956a2bbc579935315351a063538a628b4f1c9c9d7456b885a4532232cf8902860e1a162cf93200d001e1628fd71fd2001c80942c5858a401a160c2c114c50b1683195651d11081e103872129c10b0603f9466845708ac16282c10216044c08c82b116de272ca7442c1858a0b04136807f057a119413682c5057a)) (q (ReplayFast.packedGroup 6 0x63a64ec20d26124f225b5cb5516d6178c5b34b1da23244e4597900c9387270c80041a7811202440d349b7936e4afa307c60f241520ee9d3883a8ef70e4c053877a912f15dca1948458112024401548378aea4ec2309c05b006a15d42cc83f101d117262e6890e8b27111c91d458f87e22b2a2afd117226512868dd84ad09424682244d3ff1f5612ac8d84405833e139cb2791d88807173444b430b87de017418543c794e255ec4f84373804e2c742e48714823f00641e2917880b351048f88013002a0dca00cd18b08623d048c5842922be163c00c81cb1f85006600c87eb236a013c113918b072600f443587bb241e01648ce91f126964fb4917855307d20fcc75a917900ba047c3b980ab0806424c988884520f1047e08d811f255e430c6b582ca80b300648c58c9d094e101431e812105ee00f4113839310d6157c3dd8593106e1dcc2448059096a0f1c8bc83f307c9163e8c5842d235900668c58429085a00648b28c3f208900668c584310852163c80f8f2700323e8c08982928033462c21484311e4e40ac8c5842908623c9c0e7911d1e3609b487582e72152422c8b686130dc200648588dab04de3a7a6d5d0eb027601dc01881771b56456431f8195132518fe289902c80330bd408f863f00313c6e214843102263c9a2c7c58f23153c5e66792290595163e78b858f207d3c5e21891c7187e3bca782c63108dd327664e88410f8a21aa6d1c07f05624fc26c0cd811fe9008e0118da28b5b05242d64d8d8af64f1233fc0f50cfd22760a4889c97bb14045ee4d4182923502337c1490cdd11860a4846092c31da44b0495f8e82363209cc161027108063a082008e7f03bcadf46138bba4aaa248c95f0a561242300c73f0c0103b630980ec9dff0ac47484cb5829232d276bd12303ad2f560098fce8c4b005c312423384662f52769c2251ead398e73193109d9f3244ade49618d922582145c90305152be657c93ea9d8f089410c8f569d6f0cf435b4ead8cf2307a753ced71d4e3f1c2508f3c9d4f127c2568ed29d433d8c7508f69094240ea750c49f095a3d7a748c007197d39eeab4917e9ca301fc2374dff898a130c2d283e29a6b08647954ccb843203920d7c1af1cf92d7e10a934515a51d4e3a987610eae2f0a3a9cb5b0ea62d7a63ed42b24d5311651a89e50a7e297a5c2cb850a9d30e617b916c974f010c08695f2826351bc26c85630b3612640e2813084d701341354b85a90e2092592c2b10e8d28a60598247008623bc2fd8ede938f010caf94901888e0aea0d4c78b12024cec0d4494ba2e63ab41f7919c899353043e384510e721322477d53900c6019476f479195be0cb44e346a783f207c40e9469b93ee36dc8a3456d9c765434acb8f1a862f4b9418b41fb8056017c2b68d3503f50a4e13693730aa61a6c0de81490d4e4bc414946a78d3630040de81b101620524025814d0c811a6e137826d0096035c0598149113a07fc6e69459039607240de93730aaa30fc35b843b2b2a490c7d98e6d010e3fc45148a15174d0d6e4038811101247a43c8835a8bcf4dfc4ce85248a87179c97c8a8c86fb2824560832915b90976013825d0d350a16477849683d701fc2344093843201fc1238e69229e024c94840af843201fc12381d503b24a44057819f0086252a0d5c1ab067a0654048821903560cf40c981951efa1adc94c81ff06c207ac1cb836f06fa329c5c2876b12461b6c71b868f28320d2430e816102ce068c03f82470d4217ec1a780bd050a220c6f18d17071a51b4100854326ee58d452545439e7e1a9c2a18b5506422c922a1cc972c4a4ecc1a98f9f19ee54bc2a190151bfd2e160d5833d032a02440d58219067a064c0ca8f7d0d6e4a640ff836103d60e5c03f834f056507ae03f81ea86c3068c1b041ab867a06aa2a2cb85168a0dac56f41ab829e05340d1837d043201fc12386410036311463e81ab0d26151435c41ab86fa068c10c814d029e190461c81aa988b30e410c837d034605340a7864123b606ae35b9299252a06aa61cc21906fa068c0a6814f0c82332c05880b505020a149f78d6118720dbc35b92a31889190603f82470c823422665c14d034607346658e511cda39dc0e581cd029e05340d1837d043201fc12380f10502448c6844e7780fe0aca736c1a315ea0d62665c14f029a068c1be821900fe091c1258d61199603c40798fb925324f92728c76b25320d748ef86b49c970a7413a4361a95a0d82717c1f31c3f30fc13a4e07ac864bb26fdc0c101fd12fe25f82708ca71a448f586b08053194c0144ddf8b9a38226d3c0390245368e0138c6f01d92e4696f8b909b231d0439c8731002200545914d8d8e620c246c7466393fe198c50547838e8e1e0a6abc5cb1f0d35360108013050233a265ec4af1979306e21b950e915b0bac45646e79c0e349448a94450dce306a607c5852b06539c8398c0e909f0fcc9a544b791224f542fb41eb808647f2051c84f03d6028c25b47358aee37741f787349a8f15dc1f7805d0a911456137826d0a29308e136826f04c630fc0f945ad836206f42d64543a97258ac3de8543184507d60e181f52999307e75c8999a2c60fc48da4997888e0fea4cac995132e0cbc1968998983b46248d749c18e2e32e48e989c0976700548fb4b658af627ca5b1d3291c792b4e080926b12bd04e60a68138956b) (q (ReplayFast.packedGroup 6 0x129488c4221852a088410c851117960b4471f807f173a19e48d088d125be2e445c98b8912ca50a45714295844238fc10c807f048e05340a781cb039a561c14a8185196e03cc19e8b9d0cf22c6c8b18f45227610ac57090bb231d0a5671f821900fe091c0cb91db1a12058c05082950eda06ac4f48ae122323c645819139086e2d9214acb9d0cf2283c88342219c7e086403f82470442072c0da9587052a38ec5f28fa103e615442ad8c372c8643a460f86b31e7e20b214ac2212b0e2b6a110c2190a222f2c948869f04424a4434f8ada8443586c0b1853702c24cac948819505a2144471f821900fe08847d08d3d1f4a2bac2a8855d03563eaca44829515f90b462888e3f04320b440ca961d2c364a4418f8bcb02ca0e74239869f875e23442a88fa1129511ce71f851105a258740ca831f2c3605941ce816304322f2c29b847303562bac56d4473a522105496f8b6915b608847d08b6b16ce30dca7b4415a5123e8456d439d968e2d245a88b4b16260f0c20a868b108e2cd445381ab29c22d3a168c2191c7e14440a781b52b0e319431e839d032e058c5e591db0a6e0b444f4867915b62d1c50791f885a314dc10c8e3f0a22053c0da958718ca18f41ce91db254e073403f84690dae0b4480b8b030d3e2a6481d42d1843238fc288814f036a561c632863d073a2f2c8ed8197039a11cc7be87e103ba2dac16889b5035647d2168c1dd039a1f840e58e270a6e14442798f3f086e26ac1d68e9b239239b489e82d1109111ce5a38b4916a22d2c5a28b4d08e6178c8cf46d79c7e157430a8451075a39b436b868f15b6283c372439d9c760e747d04c658a2231940368be498cb05340a7807f048e08640c28cb701e6561c0e585110b3611a431b8f3f15b62d125f2c21900fe091c0c2814d029e06d465c80f317c7017c1f046d78dae09c25e5cec926561252263c4c7234a2f2cb0e406d82ce01fc12382192c3632dc0a6814f036a01b40798c131bfe157495d46d79fd2106c36b4b03a92a1ada4f4c1f31c0e1a5615782608c7b144403f82470432059c9218cf5029a053c5f28cd901e637fc95d855d0d2a537a2d8ce3f0cf105fe03e820d10ca219c3d7879f02fe07947c4410982ce08647b18109248512e68e383fa86a30ab44f44295852a0d44a8e429594f60dac4ff40df96060a545f140318422056c3428759292e12e49a6886510c20174454882b02b61a1410884b918ca1d648c892551ba24d3431e85b10062037c9af45ab8afa4c848e54149a6fe16ac0a44afd848e0acc6378d9a854b0a94159423f847e3a5a46dcafd05650b8678f82e11afa3f1a170c2e111b537562b682b295fb185c78944a184d22bf224fc4a123763f1c24f8fb695fb375404f437392a22c0c568958915f905260a483728263052409841fb829207ea83cc149295112fe0a484bea0e70524870464182921902514c1491451332e0a48cca8bcf05242f348ef829223ba6ccc1491b3107d60a481f48f0705243c149038292240a82cc14922e904560a48114981f05246074c5d82923172118c149046108860a48220918b052446250578292460a05cc149017100a60a480289fd705247f5490b8292242a48ec1491239414e0a490be81cb05240725045829244fa1edc14907b510660a48418996f052465b4a9f82922a7a712c1491c491c360a4870c9f2305247c842fd82920bf276bc1491dad40ee0a490e2955305245544cb9829232e258ac14916292fe60a48bf89fe705247f94d1b8292346a81cc14921ed3b7e0a48ede9be305246f84233829208ca609c14918252bae0a48aeaa00f0524a8450058292455a7fac14929d13fa60a494a4825f052409745f3829217ca7f3c14920ad3ece0a48fb29faf0524a66485f8292217a7eac14920fd3f3e0a494b49f970524a4d4fc98292522a7dfc14927e93ebe0a48fca91bf052446f4949829225227d5c14925713e960a492fc965705245954fa1829245127ccc1491f313e6e0a48fe69f2f05248394ebd82923af26f6c1491bd934760a48d1c822305240884c6182923182563c149158d017e0a4805e8b4305242d04c4d82923132621c149188530b60a48c2c8b3b05242ce4c178292305a603c149180d2f960a48be4892b052424a4b2782922c9a4ecc14913b1248e0a489229167052445948838292220a3d5c1490f551e360a4878c9e43052479045a38292168a292c1490a4909c60a48270841305241044f8182924232389c5130e2607f2580d1371d1a446458084d09ef719e410281ab19353cde2558f368ca34abc0a494eb0ca13de616982eb1f023de41f58f7a9f270bb47e34f89841a4d4219dc33d1a05092e125833b0d2601fc71b825a9f0f06ac1b84f85843256027bec23d1d0206541bb90e707e2440a550c1490eda0fa404486b72532123cb07918326ed180e109860301ba2a844784f77829230bc07b90e09a671ce46994c3b829207e414f8c3a8b4f3ebc2d985a68fcf15dc3f340998292026c04c4f698292240c93f4f63829208646304f5f82ca002a7abc01505864b6a7a4c14929393d0e4ff8a0509ea271450146b3888e1aca79ed48124524b923d9c7b30f753cde2548fc69e6b001c2014cf1821a18dc2fb831d26de38fc13493d707ee33c42354f2b8292026278ec0070be93c6e1968a32851705241454e9f99ee0b94b1a4dab8112) (ReplayFast.packedGroup 6 0x145c61f821900da03540a6814f06ee15442a9861b27de068405a8ccb1ac209d4725888280db002c28b941100da002c28b821906ee4c042a98f8f23b2358410481850d6e150c6db910080db002c28b821901be06ac0d192a103a64c0403f8247029e34041b1800b0432065c18f85170a860e6c0368a8d100a291206fc00b0a2e086406f837103ad037e0058517187e086403f819f01aa0ddc98081b30aaa35b424c854311ce27ec5018a0b13ea2814497806d042a22d46418a0081ab002c28b9410815f002c28b8c3f073e086403f958723ee0ebc468960f1346004c2b785530aaa12642118ea11d4e150c4518319230d024e77a829481172f8c1ef88b3034649ea03ac0110036403a036c5070caa46f48c984311e9500ae47894f1195d002e03f800b08ba38fc2fb83e9043200ac0a7809700da227403a8dd301be024c91892a11da6473c0eb845319be022c94580d5015e0fcc567409380fe00ac036814f029a002c22e809281bf01b4005809d04da4baa03ac02b0016117403f814f029a086403681b300ea0822036c02b029e0534005845d1c7e086403f824703fe05940b18167030617ec03680df039a072429d872f05660dc4229834f17aa4b2c9a094b080db4dcc61f806c81bf00ac0c280970016060c35b816503fe053c22e8e3f00fe0acc06f91f10aaa3bb479d8e4b1412003c66f8f9c81bf00ac0c28e3f02ca086400583e900fe11742fb809703fe058c123814f0bf61adc15980df15ea003c66f8db721ad037e33780bd0502337c057cf15105a408a04bc02b029e053403f800b08ba38fc98086792996590ca0788e3285a22d4049816303063b52049ccb900eb03c4159406d8aa23b52031ce690342024a015c063001638fc10c807f013a58740ca8ab325220934136806d11c62f2c015944700ea0af44ff92df1d962c2c1ac8cde80eb058c74391c9245e3ca2015c06d2812002c22e809d2c3a238c0ca807f067a4cac0318e3f0bee0d8c0e7802b1b3617f44d5807514b229cc53d927314ed01d603f8075091a466491c40759412123433192388057002c22e809d032a09b40369409039e47141b182192c3a238c5e5824d067a4cac0318e3f0bee05d41ed802b09aa40dc11f87c30f5201d47e390bd028901d63318a08805701fc015406d8016117404e8ab302c2058c0ca807f04da0934995961d00c638fc10c872f0e66366c03683fb1daa14dca38855d015e021caa08e8706c600ae26a802a80db002c22e807f013a065499587331b362acc0368ecb288d01b6005845d00fe02740ca932b0e66366c1598e3f04320dc41a7804f0a6e5042031c00b1c7e0e3433c402b95a22bc45828aff12a2025c314400b80da09cc0368219005607fc0c9807f048e018c6408d990212073431e81cb01ce01d471f800b2b1a037c0f586b711be1ec206fd52b1635002e0368219005607fc0c98109039a18f40738e4500ea38fc168867901be01b40158063043207fc0c98109039a01fc123800b01ce3ee40fc807527ca39b49b3800f0e72195ca98825d000e1642168ce3f0356037e66f83bc8057042431e807500da38fc10c82d101de064c0b2802b1c8a037c0e7839d14960ef49bb840514290e76036810905a2037c03a826f00fe00ac0e780ef08d218dc64b82af0c7a391410c819302ca144424a84f31c7e05d4b1a8cf7073a0ef474f840529460efc23c9628880b06ac66f439d948e283c52689e3149206ac9bd40df80da042416880ef0432064c0fb8e691c7e0dc4036810905a203bc10c819303ee39a431e802b1c8a0594288849500ea06ac94292df149628549bb402b80da0244084853705a201b410c80ef032601fc22c81f70a2218f471f802b03562bac06f83711cd1037e5148b748057042410c806d05a203bc0c9816100fe091c01584590c7a037c51480b10cfe0aca06fc07f08b201d4036810905a203bc288863d043212542d892df0326059450a80df03ee39a48e894dc85a301fc12380110036058c65c8dc8821301b4044806d043201fc60682d101ce14ec39990ff048e04240778193040605840218e0f005611440588dd481df01fc123814f03063d8a073c21900fe091c0ff806301de039a168c27300d90a5603f8247012202247b140df96f22d545d78bad177625aa03ad3a900db0864036807501be561cb0e929117e208862a88fa081bf037c110806d246238fc4168eac81bf01b487f8e3f0bee088410c853b0e5e01fc6068075088e5504227923102ea04d46e68747052a38ec1f285510aba126c16881952c3615940b291ff2512241c60f808715fa09b41ed80d10fea0efc06f8097141216cc8d442d180fe2274149818504e90a5603f8167113a5872110c06d246243fc71f8679052901d603680752822086429d873300fe303499584512c3657cc02790ff1c7e0584948819528421cbc918822109da345c56d82958bee230a110c53b0e66303422890ff075a489c2a9856315f901d60369421043201fc606853b0e661cbc91890ff1c7e091c0a6814f2b0e19e407984510442356c5a183ad052a3d8c2458074852b561c0a7814d246238fc10c807f048e07dc0b281850bf6285486f81d72596405c18d8ee08443053c03f8247029a03cc22882191d92101439f85fb041101b6288822102ce01b42634221852a065419e822083a307447ca91312696)))) (q (q (ReplayFast.packedGroup 6 0xd47019605078111e60898c4a8783044c701857f020a013462f8c59070310cc1c0850885a3364c1ce8e03078230ac01a81cb192611e425492ad197a376440384d9241e492416884471b6112a61f88df6881f00d401f8c0487830e7408783c107d223bc6a0840f08f301347018dfd1926371c01f84af0745103e08788ef1452002c22592a487830e7470183c1095e072c64943c1809a37f41ce8e030396324c01f92ad074637641d5c1311b8d0e8e140924d28f50e760828c548297313c20741059c0615ac082803b086e22c46ec84a9020a380c2b58579086e0e741d1814b1b8d0e8e01d8579086e0eac406885908f237ba0a5c51d09b22ea2082c4ad1b2612a42b583c11c0601543149587029631a464c86df08f2217442c885b0f8a221c450810507462f9c7ca8c711a8631da0a5ce030ad612a42d98d930782015425686292b0e052c6f784a90ad60134701851b0dbe10e423c885d10b21f14443886b074632b41d68bb112c22eaa0a5ccc31b96321c23c814b10d512b66c985b309520f0470184ad1b8657bc42087c52b0e0154643886b198512b66c985b3095215ac1e08e03078a12b428f93a911a237842b98c26895b015440e88190f8a480442c95ef08f212b44359587191916ce2548e030ad610c4290854f1046216428483c10b66365c28e851b175214445d545b38a42153c41287c52972015466844a98782380c25485b32c0a582cac38d968b6715ac1e08e030b6617f4314c5211b260154ac3805919a2324c6e387b310d517f62578c93025a10dc01d839f0af214842fe85370c52347c6e384d913561672314c6e1039a35ba2fec5210a3a146c5db96091b8e153c2fdc8250f3251aa2d9c5b31b2600ec6ec8437116116ce4688dd88b0f147c28d8bb48ae751146d644a99c060f0425496032b0e364a2b5c04d1bf911e621c8508878301346fe8df708f20f0470144ad9986335c02c8cc8878315e41f4851f1b260fcc1fc8db118560f241e0881d1aa61f141368ddd19a111e61f4804d007612b423c8dfd1b6213ee15d834e88f311e41f48e030afe241402685210a3a146c27d96051bfa371c26c84371742114c5db44fb809a13ec21b8e1289f7146c2788453175513c62908b9e895b11e41f48e030afe2414256804d1c06148428e96051bfa371c26c8437088e2e82256ce030afe241401d804d0a4214743e0880d1bfa371c42c84370a12111c6f784d9174111e61f48e0300764ab46ec404d809a315423c84ad0b9a0f7c78e44ad9c0612b46c9857f08f20fa44828dc6895b161c23c84ad0806371a256c3f307d236c42c394690a42147c25683c90796017461a44ad902e20842e384051a09124e08b8bfe88f3124c993804d1c0611e46c9857f2c0a0e7462a44799c060134993849308f2364c6d88c550afe24141f58df688f34c9c6c98e03009a11e424984ad18a9131e31987010bed12de31694e2895b15fc003839d0946376464986370bee538c3808aa889273cd46e344799e6a371c701804d1e6a4c9c62a84930ae611e46c9449398aa12b42498dc6895b12bc6c944939b3a15fc1ce4479895e0e7621595e9249a385215dc7a70791052e3e2885c809b044c31b804d018217742fb872b0a3a07840f4871f0a3638fca2f8bed24b225da026c637073a380c2e688eb057651e45d395f52be617d4016804d0bee2dbc2b786d90a2638fc159950d04aa099c5b884791b2e40a463f8d21095a052a23cce0308f212dc2498c9f177234e225bce030a36060460a8c0518221f8c56b44938a3a146c1f888bf101a202443c885923f6142c33586a31ab111e625484af193111ce1f583c8873b4f6c157847911223bfc23984b70bee0e741a483550e2511e6aae82af27b511ce77f831c81ab18dc06a440da54a120c29b8f98880b18dc74843df8a42146c22e845514d90e7628e851b15010e1e01d834f8af63702168c5210a3e01741f683ca850310a4206425d89aa3c02126cdcd11c6167211fd21d0ad645820cecc1d22b9064e395819d03262d6a0bcc07d1f121e740bc419d8a422d4c28d845916b1064e2908b530a362d642298b450a3a2d5c0f4823f12b6064c4de877d033a2d7211fc52116a6146c22d8b58833b1db447141938a36002c5ac41619c3a394c21b8e5c828b0294053908e82133ff421b900281ab044c18e406d81aa0ebc2a991f7002601b461f80af09e6561c468960f0aaa108c084800b043201fc9528f0516560804691410984323b9c97b800b043201fc7fa82bd140627d4502892f13ee06749cb940681ab02bc279806d187e03540a6814f06ee4c0492f81cd036a154c2aa8ab525764a5c084942307f205840a280f118f6135a0a2c219138235840a2416180fe05340a781cd048e03ccaca89c1028b149c278909e8213053c0a693d527ae3bb405a861a81cb31cc24940d5813a01b49488e6906de0864995961b02ca2a7c057870b2c3a30fc3f240af81aa0e7c00580af2b0e47dc1d788d103b2004c2a9855506c6108c24c93491146037e28084fb150102be05780df00a6504206fc0af00da30fc8f891eb0b0e0fcc06a85550e2e0dbc16692cd19124ef42a9807f2b2a149c06f841d070e123206fd41101aa086403f824701e6039461e40d5843201fc0a689a2815f02749d4406d815e02740058517043201b492f81d303b2068c1b8406d8016) (ReplayFast.packedGroup 6 0x24026852108a6117454d8509173d064e6fe8009009a04142e684ad2811052e149814b02f312ac6f7414b82da324a082cc550526371c2158c55052600ec1e48dc68013052c0b6804d0cb61ca428e81e103d21c7c28f851b001207646a48363020a14245db8bb5034a380483c89d112de064c1c488010f423e245bf924f177e5544642410582da00240ec804d0a3a146c2c287090bf233ec2e6932503ce2eda004c04d020a052c0b682930a3600240bc81a5082a07dc5d5822d1b62113c75e89d11926050c57b422d882e37f20fbc2930ad631520bcc2930a3a146c5db8b9907422f6a004c14b02da0a4c1cf8c55009a147428d845500122edc21b81f719460eb4687851727ae1c2c5ed8b411af237941a195fa8013052c22a83e909e60a4c62a804d0cb61cac392851f0a36144c0bc81f7176a2ef45e083d30012373c2a685751209002662a82930076148428f857b069e241440389f3001236a20bcc513029611541f484f30a36111c26c93fb02da0a4c1cf804d0cb61cac392871f0a36328c6de8de5045a2f7c3118be0829705b4149839f18aa148428e851b17a6052c5d192a5086e05e426c851317920f746f28ca287bb0f7c0264179a54a148428d851d17a606940b691270925052e28d8521052631540a58ba282db0a4c62a804d0a42146c0b6817909be10ac21b81e71b9e51f42c287071a5207347198d6907ba2cfc6af834319fd0f760bc816d09be079c0268c55052610ac21b8dcf0e0e20fc26183dd082a11542fb43dd839a08942c28cdb051e0f7426444df82f2146c52f44c38986147428d81790a422f4c0b6845503ee2eda261c51d0a3605e45ed829317320e845db4179801605e20f3c29318aa10ac21a8dca82f305b4290851d02f2114c22e81f71742079c290851d0a222e820fbc29318aa01342158437086a373cab48dca82f305b41498c5502f2052e2158437086a373c0a58dca82f314740bc8b7d0a2205e428e81f716f905e609d81790a2207de0b681e791ea55020bcc5210a3a07840f381e91742273c22d817912d905b60fb816d05a20132260c00b185d0b46a65940883ef05b416885090a1605b41688509088e07dc2c3851b1ad62ca20fbc447089611240b682d10a12161c09d8293073e013428d81f7285a139c39f891b09be1304348941d008a130a26fc51b0f56130e4cb8adb16fd130628d8bbf009a196c0f0871f162227420fbc44702da0b44284813b0b0e013432d851d03c21c7c28d84c110a6130c8d2873903ee13b45f78b1113ad12fe2608f3909850b4602685cd095a1614168864d256650b427d84e5044a252462994e285a301342e684ad02da12fc1688455153512b62c286fb0c6617c2168c293009a05b425f8449095a10542e6858505a21c2437782251291105628f851b082a2e5a25fc5cd0b0a40642fc44ad809a116454d416d809a12fc223816d08b212b42e48dfc895b36c420bc4ad1bed05b625f804d0526315428e851f0a3605b45da8be9082a10dc20b8b9708aa15e20b6c4bf088e11240b6804d19de04ec1498c550cb6078438f851b28ae214c8d2873118ba37f421b89d116522c445df44bf8276013467784bf09be05b432d852103c21c7c42991a5142629bc5888986897f137c24191b909c214e429b85110b3626ac25f44e1809a0a4c62a85210a364a945d184371bfa1c1c1efc5cd07be58520b6c04d19de05b491484df8a42147428f8bcf0a222f420b6c04d19de0a4c1cf851d0a3e111c69d8573082a05b42ac83a117ad105628f851b176a0e845ec416d87d233bc2238d3b09be105c270844b089214e429b850f08b6346c6b0881f02da4f0c20a4573809a33bc2238d3b0526315428e851f0a3615cc5ca8b9716f6105c22c84370af3243c6fe4573809a33bc2238d3b0526315428f851b08aa114c5da95690ad710dc6fe450b8a42146c5d145098526315421b84351c1513ee3268bf280130024af544ad98aa0a4c01d83eb09f50a4e6c9804d052612a61f4960e881b111c034840c89270f7c23544798a22069410e81d285270a4c6c9442d88a6144420f43c98bf657a2149c3c9085a30fc66883f308f220741494479a79637da216c04d0b1651a461543c9ac1e01321e0c0510a72002c839439d87e64ac2092c3c9073a30d2006c647024a00321d1c4b704e10b4663a804c85770fac116c2bb188d052e02681058e0e08b2026c10518aa0134168804f1c064fb48fb8c3f07e614846498df7185633440a58db0809b044c16893ed009a483cac383e907e60e8c6108c3487470b44026920f2b0e0fcc1f48293873a0a4c6dc439d8a42147caf04293879236c2026c2d10f760a4c9f6804d1c0630ac6fe8cd124c20e060e48d6e85a3364c1c082d12c0a380a1c0c2d107460e7401a804d1c060e046f743a385a20134701851d0a3636846cb86df0746215428543a39c06483c0268da105a2365c1d18d890dbe0e74290851d0a360f046c1844717922f1c4b08bcc8783148448a8d9c874710b4af1439d9b260b447019605073a0f04168804d1c0611e47058c31074632641498cd703921c5c6b986e105e62c121d1c04d05a2382c1e0803f0746271c6e54479809a380c23c803f070111e61ce83c108f201046688293192511e60268e0307030e046fe43c18782044c082849287830b4408283c108f10e062bf83808783)) (q (ReplayFast.packedGroup 6 0x19c33881a30d9608943398e3f2256023c7cb861118a611aa047c0670eca4f5439b93d719ba06ac71f8d030d26548c00a91eb04bd019e3b292350ce219cc71f811100ce05ec7738293047e023c0768c3f0a2a08bc94f825f9e7e079a076d3e71a061a4ca2e91250a4d023e088876500ce05ec14981d9047e3b9c91a8225043644ac8a781a11982023c149867104363fd4b1781a10de213cc3398e3f055a0a1c07687411aca176c8dc8e6508ae583c56d91092c6a2b9a11fcee7052a22120bdd45900ce044411286710ce61d940bd823f00fe053c12f86f104e231bc146cc530565097e11285e71d8e022412f8274847f05ec0338765246a38fc11f8b370eca4c047f48259826a079a11fc0670ce608940bd8b3702221d9491a86711c7e13cc37883771fd209c43088c6f03ce2d8c26b417ba2ce019c0888765246a089433987390e821a446b2868f26fe1a4c1bb81b5038205ec6178c1703fe30ec2cd85da82f707040da807f029a053c320801b19763b5c13a8261055e392c2ed9219083611a2033c1112056019c0e5937f01db19c433992e880cf03b413480ed0222044c1128673024a101c159825b054a122c12c85e700ce3b7c34881950ba503b6088827502f619c433980ed044a32440869271015a049446d40ed821a156c3639271138e03b471882b282f70444815944b053a02c4938827482230a34088817b1fce326a0bdc12502261ab411286710ce61d941598afd18de08fc77a4111851a030419c833d063e1d9491a82251c7e04ec617942d180206c402581bd199e049c630811101b212449ab8e7d02f61e74080428d86725174133827304da0cf43568765246a089433886730d4238fc14682af18a6168c14482710a4a22f437881d9166e50b41ce8c97260a1b4409a834316010a3619e86ad063e1d9491a82250ce638fc1d4899d0e2a07648ee91cf0d8e04ec59b942d098a0a346cd821b119629421d4c33928ba09b419e8765246a089433886731c7e13cc3788f970c2231bc98681e709ae44941bb8f3e8147086414a944f0cf5024e95e91ff0125000600080a286f700041bd43a5800249a21d0c001111d0e06000878486f3000443a435b8dfe1bcc138434d95b228fa1a1ca2b1e850aee31f942f24550a4ea23870b1a910a0610c89030c350346068856505e2102a11fc6f104e108b66a482190322074c0fc829483f7016c2cc835a83ef1b2ca6341f5869a2ad2032c065278507a60a78f6283cf27ec4c28a5f146a0cb498b41e1a7fe122479b8fc0810b337c205951d0109064e092864b0cf9062e0078cdf1d1e449427c41258562062c21d82b10ce6091c3388c530ed6049435686bb16763e5c3798192833b37fc1f04193a92243fc943831f067220a4892933e83170cf40924179830a062c65a414b847e0672092d2990ce619c43b582b1048e314c138868f103e18dc0928e3126060ac44e387470d2a07ca092c68f01a70ac476580b10e8e49c4a1e81f2812f0694693404d8e8e54e46bd809721be4a92006c3391b1d002601482bc800b06dc0fa400394aa251c03e8992800300046d880d30296064c0048293000637dc6a98cd11bb222b4649800d1bb20fc424e80048007064c668804d02960a4c0928df71bde0fc4001412581a6354c149814b001237dc1f881252ade0bac0f041258012109c2198dc7120237f2069c2930296064c0048df719a2034c6ec81791926049424e800c824b0fc400240d3801201340928c9300964e1c09681cb286e034c0b3818b0362091c4ec95f303f504961f8804d03ce12ac6f780038006049466d8dfc83cf22fc662880705be47a4697878b0cb20bec7718ce68297052c1398c2a8297354c61582931bee15d40c9800919a2052c41287c519420de40f0c2e50702324a0a5c009000236c40b7814b1b8d064e026902b001105e625295e7117d05be05990b282db0fcc91040d3825a012c47981b1037a034c675816f041104963e5924d0501043e1fb80692a7101c6038801d009606c40de8c12820b16b49e140058aea00d41d493cb102100060028dd9009a1934087810507722b6c149816d024a13cc66a8003000237f2092c10f0526103c08283b915b6049490788071bee15d41d48179192505b6004804b286e0134a16864d25660ee4004807f12124ef412387310e721a640e481cb0cf206c473f8714821f05b40048043000a3764649810f1a8250da0b6c293000a00246ec8df708e60aec40b84ab1042000c0a5c5c726de3412001c009075637ba000c5210a3e15ec2148281000648441e5880700010416026858b238e0022002c009009a1fac6c98009000a129424e8c93001b072c6f74005800a201c9078104800b147428f814b2bca00342438485000a15041d483e907da00246498c2b1a5e012c23085ad1bb5052e41c8815020b11cc6fb4009852605b40c98db10012324c25282bb1bed002602681050296002429c816b1bb1064e02681050296002429c816b1bb201340048105088e052c24185370a7246e402f8f9908ba55a41f4816d052631546498dfd086e0e920b5c4d90b36242a0a5cc550526064c21b80090296116422d816a8297052c278416b98aa0a4c0f08193086e00240a581050a3a11a4224844703ce12fca1086f517521db4348816b1859079e62a8293032610dc004816d08f215620f0c14b020a) (q (ReplayFast.packedGroup 6 0x5e41f982b108221d1c042845d08aa0fdc03883e72c3a06c419f423f8e1a04120d8d61d015a004c0b8870d1fae51cc068863482f3021422e845507e60fdc03882b103e606549728179002602cc1578f3d097a1c3431b810482f311541f983f703e64b949738085032a117403882b10c6e18e41578f3d01ee12ec25e8edf05760412042c45507e60fdc158804b010a07cc06b92e5037a276425e82af1e7904160a59472810b012c15880d7015a05e459b407180e21154161804b037a06c411f8e37010a07fc0c29072810b0ac444e40718ed60ac4161807105760414164804b0c6e1ac471b8125039606f40d881c9281e3c14952844f23fa00a4104800f030a50dc7f8808480e3091c34780708593091c1f99221073a1544358807180e20aa2161c2c305623732161c2c907ee11545928c330dc60494b2183e72c3a213c71b876b05761174161863720560c7c09282b122a20abca918309001e337c56a81e712fe48cc7ca81432ae10c261b181cf06e2070c184905885932c9442786370ed60aa415d86b11c6e14540929643063e0f941f1845922a2548c1648363039e0dc400283098c5612f4151c14b05464b1c7cf942709562dca164d12515a90b0e05882c308aa30cc3718125040a420a161c0b10ed634f415482710bae420a15dcfd50b250aa639c869120ad0a967b084af20850a2e1388df51fd10a1e882910108723c32082cd4102090a0e019955484af0ac412383711a663612121d3e519bd08d61758f928267095c535412faa7621f2047c08f164e0084088812e822b044c03f8115055a04cc19f8307273e04641454133821a4e143279167059a04cc8954115821a193c356876506720b2c41480211f210436384864f1cf204540868017028208d412180de84b30c3418382748487026c1fd81190216115c02f8a9d04110436327858b0486043416542438c9e19ec349833925d1045600b8115046b0dbca2e41f1867e547a08ac64f1cf21c240f8835b06120c4418793d30b1a037c08a827483e31c2406f81170dfe07c4156807f0562193c73c867b123a162c56d92ef047a0c1c83c41f183e21134a8d41f18d3a0d6c91487090575043600a91ea81bf193c06f836f059a373406f836f021a193c16680210e163fe437f8017046a07c42ff842483e3037c1b791670c9e1c2c37b81f11ff20b34010810d157e4a7c164835b061e0aac15986ff0de6231400a801d046a34d4121845522aa09d2101cca908d5043632780df06de0b346e6810c82230a7c143410d81be0dbc8b3864f0e160b3400a801d046a34d471f864f059a00548f5825881bf005c71f864f01be154c2c5811124560b344e28021040604342118dcd13223c2c0f3410d82220a0c378872f021a193c3a442a3929e49da141c0df0222459c2a98283133a4f840ec8ef51936366a141c1110c9e0b241848e3f0dfa09c4318860f0565080e3278111059a067c8b38dcd1cd1044606f855327ae068c08882830406005c32d82a31c7e124418f8a3b147e28c452142a39c7e005c18f931714fa29d44c6909d15150a0e141801704060cfc161864f0932517c9eb947105090a0e101801724520cfa101c1a327ae037c2a98017022232ca0bdc63104e1044610c92f11ac252b2086c73722ce0762076c0db16bd037e00b93d281471bec37785850746019e3248585004719ec00bc673002e1bbc3848225004617b46b28c4c80471d9400b86ef00461c2411286731f2e4f9c33882710d1e5804a2f958f103e173c1af93d71aca16fc3838e3f0db2019ca2d92050146253c5159131223244a428690a4814744d48ae903d235a466c86090910aea2432033c22504e21a3cb0081d923ba473c98080a31e62079a011c0170ce6538a00bc6710ce6019c3858023002e05ec06f833d021a0444159821b0f4a03b430a8fc882230ac41238c52821b019c1b78017011e1bcc3388673021a182c718410d80ce037c19e80230e1638fc12c86730ce2005c0bd80670566086ca2f80df067a0ce418f802306c638fc9ab928f02164c046f48293114a043450b846481bf19cc33880170e824ba200bc02300ce1c2c37983630ce61d9471f835b1f2e207c348868f002e080c06f8c3f04de090c00880151a2e044490c905715b644244d086a8822304d408889a1258d037e71f806706c6008c3798f970eca207c1ad86910e1619cc00b820306de517406f8283138a0a368f580151a2d0a0e48b81e681bf563c0869427251e037c0f340178d221d9440f836f1c7e4dcc0df81b32872005c03f814d029e19041238d6519761eac13a8f9b05060abc2ed841b08d5005e12f8691182e166c3488017182e35940ff85db053e301a12fc011003600743208c2e847f017c619410d93ee28147a192d48047019c3388673021a05ec1ad868f047e09a40119270847f019c37986730ce204340bd8f97055a0d6c14888cd1aca072481581951c960a8c2ed8fd71b2257ca086c067036e070c81586f30eca08fc7cb881f024a3e6c159810d04e908fe33886730226091c146417b8522233463741118bde58f2076c0131a21023e15094f880cf1d94033873727ae4f54365808f205602c40e2927129fa3e5c138881f04ea1a3ca5682a91c09023e3b2923500ce4f5481686711e2e06ac36582250ce638fc04791df1fc230bc1bb90fb008a184479492a4811f) (ReplayFast.packedGroup 6 0x10ac2138f0d01aa440201dc077048a09d4040819b220a18dc01d90e70406015201dc1310102066c882945b1e1a18dc02d8d4f0aea10ac01d91a7220203e410d831c82630fa41f8805521cd020687a823d0102100c8824081a1ea091403b80811e1a09ac13a4083a20204c40e596348103020407d80fd0105020601790f507ee016c1f6808105321e220cdc5c107c1020e017857100b6353c87a83f7043e0a643c4880710f6020c1a790e7078a43c446b83e31a4a421c30f8391005e15c42cc805b045202942e193b710e60f343e8847f0336514a14cd0f50b32483c8f485af05220f7487383c521e20e4448a83b705310f761c783b707b9087e01780c10bba353c2a3821f21ce5374565861f07e90f762ec9086843f43d42b8805b078a43c410f861f28fe4e2443d86071805087e87a83c521e2353c10f87bb07b9087e2a58547005e016c90791e9122a511410f85af0532057c054847e87ef0fbc1f890f1078a439a1f6c02f21ea016c0408c1b0f12439c90791e9078a16bc87889150532507c052882f10960fb21f0c3f7072615c42cc8229081a21cc3db8795101e33b487383e11e1a00bca35440d87ee15c4207861f0bd222244078ced08190fde21883f71e19103e6a783f5081b439c12280771c3d0fd62cc83f109a20fd444543f788520f8487342498c7601741c8920f24221dcc12494452bba046c87e84b509950fd634186bd0cba1d441bc90cc87db017490791e9049251147ba821e87c71f342ec844109010f8611e91c687bf044c786910301363a041f482b101f20894882857107be439ca6e8b2f271a494c80043dfa206026c740802f07d203e41f990f100ba02041fa87bd07bb377461f900087b315f487643cb836606fc10443c98082432a01fc03f007a4b821ddcd4925690e8e17b8235220d0676227819c85970b1c55d82ca801300246fc42f585ea3d9a05ec0bd09d20eb2187cf2b04e90b062fa846b0b9a1c62112c09b08ae17dc18782c11a0608948a58c328583080c08980070bea173410d8f312ac20b02187c09b07f6080e61f8e912ac20c3c101830f1c12172c5b793910d9a001c7958f970cf50e865589572861f1b34902827516de17dc9c8821b074201fc08c810b061e497c0ec430faac21c247d786b70c6a2644187925f05c10c3e1878c2887431b349c88ddf2ac2101c708422584ea0ab41d1421b8742115c77f807f09e655842ee821b0776001c8e89569098e17dc5fe84b7044a4b746bf86b713220ab40858fbf23f201fca398351115e51dc4ea8bdf0bd62f6a1ddc3a1013655a479543a1aac211acab483a1000e17d425b85cd0d6e104470883ab81ea0aca1d4c09d25150e8e97284bb1e790e8673d85f6873b189419f435f8a861cf453a435ba14613aa1a1c0db02064b4ca0f42518afa0c6206ac1cf02260354ab486b703f903261fb840c8077029cae888110f320324403921123d215d401d84350b32016c2c7938d1dc60944268847d0eb203ec0ac86870c0a0e8426785c508250c5e0598311809e20f2186c349193602c42b1811103863fd2184c8d1129500d601d803500823872164ca6f130e0ccc51b42c3842608344c042bba48e0f9c2d2831685470ac4123949f03262ad212cc32d064225f2126c991002e0c7c35b4067a6fe019c23b423f8de21bf413841df84e63caa0e8c15b041a01f41dd41938bda378a0c5c5c10726472c2d586610f75008e2c68023258905ce21b87c30f2e2462092cfb325bd025eb078f3e810f2a2498c8a4080e30cb4503404d865a27ea006c2b1009a025c0e4831f06c601c431b876b048e37340e7938f0c6209b4133800d117a021c09286ad06e2486c3e7858b198240e41514087809a0ac40db81cf1b9a05cc04b831f22a218dc038876b0d62520c34692cd25963b2c043417384e6025a069c8530c9a529a04bc04d22a20ac471b86b725321a3434781251b9a034c965404d855e0ac40b987471bda38bc158863702e6329c94c8e371b9a1adc092869124e2271c0268097013a11741fc85170296079a0b9c27303a2117411f833d22a218dc15780710ed61a84158824707f6013c32981df04da47f43a38dcd2be6361c6c78173113a1e0c0c994830e2e13bc0c541939f2e162c0c941df83be3d720e8c23f067a0ac495281d111de503a0e8c631047e4a9419e876b056238fc10e9409049a074211fc31f00e20ac422a860d08b2437c93880d7009e2b6c9d641df87f6162c25c41d180e20ac40dc843b26962b6c525958d03a106c60279076810f1dac1fd8adb0d6257e4a418f5d28121a3480284ed010e33ca082d1e30a6903de4fc8f1b130502161f9863901ee145404240f785621d1c22a85930166491415d855b03be0f9c25d8c67055e1e0a042c2af07e60ac40bc84110c621d1c042845d08aa01c40d880f7020a0d8c0e78fd703be0b22082c07107ee0fcc22a845d010a05e43188639056208fcb0e81050f0605c419f4105ac3a0ac42088104847f0ac43a3841107ce15442ae85a50b4208fcb0d8783020908fe18f830d04b20b0a0d8c17907e60ac420886390c620c7c042845d07ee01c40d885510aba16941ec85a1047e0c3412c8308847f004cb0d823e861b0ac42088dcd0e8e0c7c0f781731d0e0c261618363039e0b2616481e102964b1a164c35b0cf10b0e8ff84f3242e0af437886768363))))) (q (q (q (ReplayFast.packedGroup 6 0x2840cb92a72b2a03bc1068679029a002c3b88f8123922d0c0e5821b004a241caad81e925ca520414e83d683d30afc21b89f2827303bc0559595046103be05583e901de04e413a8c23075504e671d8167027103be1f49587015607a413a821901dd07a61f4805515b504e60a6814f00fe091c03995d701e607a2077c3e9248604e2055c00b041a19e404e807f048e02240558c8101de032405b8f45231e09bc8218d510c6e09448db4231941e00ea106c14d029e002c10c807f048e0f3403b809d0112019464080ef14d6240c05b80d901e64f5ca2f82310076256450a8c19041a14fc10a81030f3e219c43e852f09ea2db2118c08904d2027403f84a1259e1a5c11843cda3b60efa099c07f048e04ca1e2c8cb09190efe6db803a876f2c7478c43ab801639421d4c76325fd0896158822484a310c4128416382c636aa166c68f0d7102c600980b082230dbc16640b5816a0442141c0a301bd01060208282874b00847ab43938b161c6a1c7d4bf16290dee02d86ec830f061c71442ef964609c216bc2d705de3d5216acfc7218e0b54170434f9ef24022192c5e30a0e0c769ad95728633141494941e580fa0d140f28c9c859b4f5415880df26c906c6a11885681ab035416681b0860b31140ae42cd855e0b3404e9431075238bc1bb85510432565444142cda7da559a0d8c9d3007503560d880d4851b54fc01d40d585521adc9808c3f006e0fe41f983e90d420354146803b059a0c6418282eb15710c667e1917923663ad402e95630bc10c169b885771d4a3ea48b98177077d0b3662b9041204e40fc72b956323810a361b693e705190aa6b0786b685330aa4358428b92be3612058c021016233a2143c0db1bd64cc43cd871d263d092622392a52372120c29c853700be3e62106c20d152a2a9c504420d954a2a5c1928aaa83372cc455e41399c762b6a096c4571e7a0fea094c32d1489039e224828a813f039c019809f1ddd039e0168e2b013f00b401780391cad00d601a8d131ca600bc774402d813e114c22c8117006e00b426083ab0335027e1398249022e039c8aa92990d6e0fe401b8127025a00740108247013e00b410680170252112c2118cb91b6504a601681ad0faa04e409a8c5081cf09cc01b82490252039c3d5413982723c9401c901c82730104604409f84e600dc0168117049204b4095801d0272027c22a85f704d7005c35b4249822e00dc016824880cb060c0324249848e03cc0a8823d83060a5210fc7df147d064e12381930565083600b8204833703bc04f403d8aa2157434792e8806f54cc01e80368317004c00d8b371b5d043e109810e82ff1a4c6954179a89226dca0e416f8eaa1b640ba816f00fa4d849c190b702f2338c43380c1063e26441968a370f3e28347c4869303ca036c50e89e10276186492882551c9e511c812801e82df08440b7832d1266062c0bf416f842214ac0b795cd1cfa062e51a85e326160ab44f0416f82de05fe52082b1126505bea5e816e82f305fc9c1416f92760ac453b415d94c20ac449b410f8eae584406540c99fa2495a023c04700a20652059c64f021a19f2055c07f1a81008e3268022814f1d2c45f4083933600ea040c0211a9a0b3203cc07f00d3093401d404380fe093201dc03b1d0209a401d8e8120ba020c8008117010244142be910300f2029c87380431b4a187431c87bf0f7a49bc8fd8d8d28fe43d49bb80c9088e01a40b791011f323c346da91e102e613948cb9086814f08f401d94691d01010e03c8083200200ec74081170102441487380411b4a1eec3e19211101e010c786834f26ee11a42208447014d010e0419001047a00ec740811721ce36943df926f0f86203c3dd921100820e3c03c905d2206166404091050afa08a402195f321ea10a42e0947b198e062cacc886f0db2441c9bb863b0cea043c7bd8aa1210e4eec23640798106400401d8e81022e020488283e907f2439c59780791e19029e2a790f4810300ec7408cf10102101431b821b17ee11a2040cf0d00763a043668083047a13f4201808121e9020e01d826f1d01020688190e70aea0c648004079a1ce44141f491772b3210a4219808321e900ee88180a7047a01e491090e7015600ec82e8263200202048828ddd2b323fbc21490f10cda43d203cc0ab00ee00ec82e8263200200cc0538081220a15c411e8f0d1bba2cbc47087bb0f861efc87392110f2e49bc1d98a47060a3e340ca828721ea260c02c960f0cda43f41d190f1024201e4aba40ab8076417413190010066029c0409105047a0fbc1f883f721e2439c87a95d7244211045c28f0c814f029c87a83df07d202048828571007641746a7826319c2400484382270066170c6ee87bb0f861ef4907878f23f602ac878839100ba165ca3287f31a8e1cd448a94450dce02a4437820d0c42187c06e868502b6190c1d240ab87d244141e2844721ce5664a6e843302f202cc880842d08d5029e04091050b820e4c1ef80770ae200ec82e82632002089c019819b21e20fec2cb80ab1e1a377421880a70f76092443740ab80ba40040198227010244142e0839301823b2c8438ddd015651946a387bb041a481c90787730152227ca22815d06f5066e1f4910507e6439c21495988103020401d9252826302141fd40818102035631b8203264d020611e90e707e2100c87a95990c6e) (ReplayFast.packedGroup 6 0xf403141df8cf2077a065c6370195080e01e85bc8197080c06540a3814617da119c1fb2ba1032e065846f273a028c0ef422d8b3220da065c007019608cc2fb876929c608b422d8239855a414a119c1df019708cc0658cbf195211a2119d3270407080c065423188325432116c5f31f2d08ae01e8396844b071c11c41f78eca4bd20e3c0170c6e071ca418812838f005c3b2863703ee18c471f84f31846089410c81c1038e0934151833918861582112c6370c62308c71f80170eca07dc64486b70b3e520c3478ab5063e09cc462836303763e8499f8b0d2685086e01e9410841b00f4b0e420783f24daa0faca4f14aa260c7f18a4c83d3443c7388e7483af00f463541d58e8e002ca9c41a794264a6c537419b93ee2824abe8a04831f00f4b0d415b80b61f2412740cb810e104204dc57d2ad9021e112809b1e560ac404386ef0e121c1c1ab8f972a05021e1588c0e808f011c9cd4071825600f49ee40679482021c0338071131d019e043898f00ce29fc0ad80cb15221d5c53b81d51075040e36083668197298471f8a8903d251da043ca7700fe250c0338a7f119e002c01e821915120854520808711fa4c5c1b1886510ce0c7c425879f01962a4404985131506320c1e18a2f143605940c740cb8016069a033c0671512032c005898e80cf019c2798a41020651dc34e86910335019e03381038196263c0818e771482487c19d8a1b151e0ca498b40678a56040c0338363010d040e54881030a0629da081ca9102060c7ca3b8a408207032c4c7803d00fe250c10a8167256a29dc03b94ab10ce1e7c08180d90529032e0658a8903ae2a3c1a38a4083d3140453b41d78196075c3b28a91034f29040d3808683af032c5448c5b063e2ce20eac143140d032e5208e3f152229dc06581a786d6281a065ce3f15221d5c10783890ffa1fec454888d034e0754547876d11c62a0c0658669140d07561998206834f38fc548850714c1063e0c78077034e040c06c8208837b0b8416a82ed05ad06ce53b8a7b035b178c52c419d95b6092479f4193922e40e40a54185807a08640ea414f807a0e320a6c00b147d050601e822c816f1d0c05b4133892239f42dc8f5901b62b4c3cf88670ffe21f46208a3e820f1664906883681df4a0c19f404b837a00f4025907303fe041c44e40e18c4e3a6a05bce2d1d3a3aea057d11d20c63a24050c59906f501d603f824700e901b61418678807b0534005803d063e0cf419b80a1015e13cc07082cb00da51447628c7b242d01b6050814d007a0cdc07082cb1cda01fc123814f030a02bc65c80f301e206d40e584f3031a0cf418f813b001608640ba826d04ce0acc0368c9701de0fa41fd805f0c6218e46408aa9016e04cc94b87390faa06b455a84d70cb6050478a88ff1c7a0b644e58ef8828328d45128365028104ce79f848c81c305340a7803d030a02bc65c80f10432240c39080e081df4eb4318863915b62aa402f819c80db561c1f4803d029a053c0c280af197203c403f82b304ce09b40e584f30142063419b833d063e002c0ba83770c6218e42b7858b1b0238ccab8806d246a2b5466f80c90456404c4e58e94815f028401e8185067a002c10c807f113a4a848e781d7034206940778133055e06cc05781928367518c2fb8357055503be07780a1043201fc01e8185113a075c0d292a1067a05340058e7703264f8403387671f5a1b1c26283c48327337c33c80c906be4502070c0a1007a06140c68337029a053c10c8281180e158c0d18e8706b902be050803d030a0cf40a6814f0e2e267473b8267273e0a0467440a1807a332c03f824703660864057805f190202dc0a7814d030a08cc13380a101e607240e68363066e0cf418f813b00164a941f98411026a11ac31c86311b0203842c8865b0cf20dbc987814193f6284452e82f9144903861b1807f048e07a42ce80e104ae0f9ca948ff281c305045a190ce815f00f403f8247029a053c66580f3031a002c05780b7254a0fec0708420815f01fc123814d029e00f466580f3036607240e68363031a0cdc19e800b03264c3c23383fb015e433a0c9c03d039a05340a78ccb01e20cf405083370016064a0f4c07f048e0d6c9648d8a83270d8c73b83710c7218c43158d8f0cf21a6c1af8fb081df18dc73b40a184da00f60508eb7002e2b1c0a680a1007a3adc10c801700fe570c0d5814f06e203c411e92431a2e4a2ca2c8e4b04ea337c94c93c101de002c157846f03260fec0cbc58b1b29064e12392e507e60f5c66981cb0f8e2c1c2058c50807b0864050803d03563adc8b392e3015601fc0c9800b19be0dc4a2c82b304ea38dc04e94431af60ef49a14193802e527c0c981f481df03bc05081ab001601fc75b8017032e2c3c56e895519be379a077c0ef0db202840d5800b00fe3adc32d819719be07a436092d5158507a63aa86eb117221a40f484630a6107a645d8803042e0e220cbc00b15f503be36c800b15ae1d5c05081ab15921b041b4807f12a63adc32d95930ff6223457d86ea8157220c3da8260814300ec05591db014203bc055820d0276002c03f8a0f12b2285460c82150752065c32a850309660e7c1fd419786fa2c7c190832f1665028605582192486028401d41398432065a050c1390156565450a83f3027202ac74c80ab02720864945825f1e5201fc123814f1a12)) (q (ReplayFast.packedGroup 6 0x2ee05d807b00aa297c97d839a81770464085811306c6337c97b874d0276054c02a807f043d022e0d18cde80f7015403f807b03c60ac40338a0514161e8c30282ad13b901ee02a807f0562019c03d80bb0116196c06380f71302263491e836b25a903de1968a3f274208441cc87230f45031e522832d132502ee15880671b46178c094408b80f6015403f808b254a03dc05d82e901d60cb451f816f148902ee03c8087022e3b04089844708e9022e03d8079010e015422b923302260ab4045836319be0ba485d8474811701ec158806700aa01fc06380eb065a28fa03dc07b00f2021c02a808b022a44440898f0909e653b4334957081170ac403380550212196c0a286a100f601e40438055022e03e474290ed0226046414e8f0902d63c447f6861301160624156812c811729545278a332b1a3a0a03dc31f00aa2b5408981df0d4201e40438117055a09b4133819d006a079c04580bb016e01ec0b088ff01d2048c16c81eb1cc1022e0ef8113063e015456a81171e560ab40ce807f03ce1ab435782b100ce01e404382f91e8e3f542798ca501d207acabb835908ae288404540e987d2092456d40bb822e021c03c805502263cfc05d83e90ef22b6a05dc0f9022e021c03c811304da077c64b8f3f0d4200d418580bb00b6166407440bb83be06740898055022e3cac156826703ce07ac35686af1faa0ff4158806700f207d422b80bb078e0d642f18cdf20cd07d69528c79088e41d20f5c05500fe0ac41b183711b0a4614ac2845718f207d20f3c08700f254d20cec1190216045c19c94ad1e55051602a807f0562019c08a8ad529da05145458f83148505160cc8a3f028a26020ccc6e906d62c220a2c50511aa1c9c44c41158562019c02a81098bc653b203cd39d019601e2071cf2b0075022e74580c70332022a063d2d5130227843a28a44817f28fc4f68a6d14be0f444218f0a8167354405f409980fe026419f81150415022e51f808b041e2632045c2790741021e0458087187e02cc06380991385031e0458087022e0fcc1f480f9018e3ad48da917900ba4282063c08b010e045c05980e3018e3ae2071c08b07e6021c05980f901c655d48be80c78d46031a071c08b07e6021c059809900761a8c1988d4722f902ce045808708ae30fc05980c7813200ea059c055022e0c7c35b830f055a091452189ef15162adc53740878166162c0458457002e021c37f82b10471021e08c810b02264c0405982930412022c22b92450e9a01fc1268117187e47141f9808707d203e4084803b022a44940719563205e08ec3e18267055a1e5c4198c07028a031a084c05500fe079a075c05500fe442c03f898c81a71a4406940b3987e044c980858b01160fcc043805501d655ac1b180b300aa045c15880f901c6019c0f5934881d730fc08c81132602022c1f98055022e03e40e981a506be3aaa071d0c52481022e04581172c1e3caa045c07f075e583c0754055822e117c156808b0212038c1a5805504ea35aca4c82610aa20eba071c08b044608f4071811308be045c0ce8916821308f4071811308be045c084887715b61acc79f41098116088c1a5845f00aa042411e80e301160ab4089845b022e01fc85582d704ea0914127832f07fa0aa64ca957b0591093e08b834b01c6117c156845b056214dc17e8308847b038c045845f08b6045c127876d0552123c11e424f821201fc4e9423d95b64a6445940e388be022c0718b4500fe1e4401d40e38116038c111c07927390426045803a81c7093c15c876d01c6022c15681130446116c08b82b101f20b5c7848f0b1362042424191b9047a0b3491f8cf9103e3e6c0c442d781160b5c35b40e3849e038c15cc45f011601fc872910881c7042c12780e30a6e117c02a808b0226088c22d807f1e16008426c82e1078258d2127c08b0076117c03f92ee81c7117c0898055122d022e22f81171e56088c22d824f063a14dcb0780e315b622cc5f186f109c6022a071c45b08be0ab408b8f2b0cb6093c07181132c1e032c11182b91e7e4e7c33c8d3108390ae622d845f055a045c795865b049e038c089831d2c1e14dc065822306721ab479f807f1f9e3f542108ff71e41038e18f807f056226145bd891112262ab45bb8b451702083c1e88aef0c0a038c62487fd10022e0c3f785710fd21fdc19c8443267a2c8456f85c10b2e4ee415c8870863b088cacf92c106390cbe75f9514863b19e4795424f849e117c08b8f2b08b601fc19f925d022a19e2127c1171e560ab4111845f08b60ac43b686ad2b3e0c7413895111f9613741278f48863b3cac158876d0446567c3569491063a136cad68f48863b3cacb218d9e85fb2ecc32842e1844601fc1588b8f05c20d42010c4832372107c4d5859b0412006c01082ee85f300648ca42e193922e1c5a3820f07a223944008b930fee34c47068b8a85af117cb07421f8562019c9ab87b9043d0b5601e824c858f00f47f040b582560d240df80b501720b1a165c20f063907ae0cc85e3263229120c6c5b9275a169c51f9549112a16e20c4cefb20be10dc82d41838112060c0c48045031a01fc13482b303d601fc12380f51ed2543215fc495093d0a8e15082fc8213042477240d7809e035a14ec1131e150a0601e8194842f084c10b8940807f00fc7ad425fa6fe168a127cd31294d08f62c183d880c7) (q (ReplayFast.packedGroup 6 0x135a034c069063e022400282b11b9a18dc0888767055e073c0068c23246a38fc0e580c100364d2c952860d00d60cdc593961d2a3a3454293406b9c7e0ac40994069811200140e58068800b18dc00293e10d92097c91387170ece267449182b1048e308c71f806b04ce012c037858b02da0522037c31f0c6e500c068831f267d01ae002802d025e00ea002c005039200b4034c19500d1001603786f30ece09cc71f80d700d604c42d081b703864a9468e8005088e0802035c637056238fc13981c92056037c18f80eb00363954721806b05be4cfa075c2730261035e3f5806f863e18dc1b182b110264b3436286c90d96308c0e4827304ce38fc0e181b7036201bc06b80ad0d4a021404bd4a7057e0972037c2b10c6e204c0e186c50d9606c471f8dcd0392308c364824706c61d9c2c88dd705c6021400d92a50fea3e9c24d8c951e0101ae0f490b1215a0fbc7374039892216e473e9357035e0d3457c92c2806f059401681388037308c00ac2af002a294c037800b1306006c158801514664fa401b8363007220043d087fd115201bc0058e3f012e084c22c806b0ff622344fc80eb148d006e00d806e81d7532421c88b6812f005451982b112ce25344b1892712d2159c0a2406f802a28cc9f4803706c64c1a035c0eb020100de5198097006d00e61c283830426259a01bc0390182005451982b1126a294c01b89e28073005451993e90c6e187403589f914a601bc04b91371e0e3fec86e90850072225c05285c30f7658ac4d2920708721994081827e812f27e431b809680df18dc4fc8a3300de025eac683650222288a037ca33056224d4109801527d2294c62087f90fae278c06d861d226e40342bb806f28661ef48fd85b728fe165414d406fa26e15dc00a861d04e6099c7118efd0066025a035c5d9002a4fa431b8155051249e4055958d00de01aa055c637273e26ca037c1550512176413b80150c6e563432f91371fa640340378039015609445ce912e82ab176400a93e90c6e04440d1958d00d64034ac691370bb209dc00a857700de00e40558b2f04a244545ce86310c7244bc2f29616815718dc89b80150c3a09cc1338e9320ce025e6ae920902ea43ba037d1370aee28cc30e827304ce388c77e80331a6e0a1c9c4406b9e0e3fec86e825121a500de3ae8e18803738fc52a40159466071cac68015038e006c98c8b8d16fe141c5cd401ba5aa293a00ac1c7002a534c19e801a802b1874006958d0c6e116452386a1043a00546e991370316107c29e8f15110230fcb0783af2b0e40343e280370d6e3f4c2aa92f704820ce48304015843a11643b588e3281e00840068a470c6e025c8a8876b0c6e1ac4a418f3f0d1a0ebc8fb85530026005484192ca803703dc71786b72c1e123c22c82af0ed61ce43a0868f0d260034758801b003a01bc035900502aa14e40558a4b19724424b1a41558c6e567c0f68f2f148d05161588964825f0c7c12682d5257904169ea836f05061c5a079c03108dd024e0ac868906f2191417f4091807a024a044c273005b041404e80f7254a00ec08280890562091c0488d87013a086401e8637005a36dc31781651ac237c43538ee7250a4ea422580f2820b00ec4c882af022e115412680f7056201dc8a88104825b08549ca92368253043433c4117805a0ac415780f700ee00ec2489375132a24ac0978116820b12446868a1f1632041491140f385f23b445628474805b4fb401640618c3a01dc1578304805b00b401e82b1005a003411281ab06e20e5a016c0f7001a4a9415886370d42091c8aa826f04d200b471b915117f61adc6bd94f5051a04a401d8061008a03cc65c891680c318dc8848f3f122e0ec403041298c6e003415791512a6a0a3207bd3ed01ed018680490150c6e325c30e91cb0f761ef48fd8061086e0d4c2da91b28247264401d40f7855e09a4091807708b2117401d82b103aa18dc30e8f3f148e295c51a815d13ca0f3c3cd882b066a296c5fd94492c51018607b914920de45648458fa307220182091c2b10ede117422c812311c6107a091c00b23dd04661a18c632af5045e5218945151614fc4f741159f2e19e2089d44902e200f47c2410b966e3dda084c03d077503e601e8e0081ef16d42cb859920d503ae06d80dd155d038e8d58ee6817f0abca4040618242018205dc3a31f19009e35686af0b1608fc49182052c86009a04dc5810135026619e8099032e1ada04cc6b72562162c1da8194810f05540ab878080ff157c7ca407b9e1e3a6a03cc28509a90156152901a809b512424b801e80870b741cc4031808600c408b80e28063013400b804300f6196c03c80bb0562010c018804d00aa01fc4ed8bf515de2fac04c803a80f3010c03d865b017600c402a807f131a2a2c5778a7d00fe01544c684570086013403c808702260ab404c80be8177010c98b80308087010c026407b807601fc18f805500620ac498b8067149e263454591e715d100c60188055147d00c6018807f130100c64fb82b100ce1d7c0188a0d064605649a394148063013401886930672340a018c2fb0562019c108807f01f2264452185a71466115c1568211146e4b0c430882b0fae21943d785a711b223744f08d771aaa235c2dd92810061013603f80f7009a25ec4c9836b01d5013605d80f700f6013207bc07b1469031e502832d1319) (ReplayFast.packedGroup 6 0x914157817b26021adc154803a82f710c40ed843918ae05eca5c87bb240e09f4a29957b068229b451b81dd049a51da0eeca37078e289c47441db930e55ec4bc40f78c6e46ca06ac02d050102ae055808580e6021410440ab80e618dc17c8f47005a07cc1fd81f7017d01ce039806181ee0182039c0d503b602ac61182af146a279403980e307d2091431b861d2bae295c0ee8e552af6181c2e08d3f0ad101ce22c8a35055e02ac0398119930a279452f959b01c501ce1578c23015601cc089c60d01aa18dc30e81dd0636395401e803f1c86358c17584510efe17642ab407381560fa40ed80bf00e616a408983e48157308c05580d503d604647798dbb1e4d07ae31b916b1b76412a08cca35055e006c22e80ab08aa035430e81eb203e58ac4f28a5701c6085c2e0811883d700d431b8c970c3a2cbc1d38e5b10160e549378fe50bb2363481940ab83b60abc00281eb0036003431c863114c600ec51a845501aa02ac1998037130902ae130832b0aa24b2401e8219015628547d58522843f0fec56d8008841300b431b861d0412002401c831715b50826016863707f60c5c01c4207863e18dc7a091b3062e0064a0141f7888e334c91492e70fa60aea0fac06901ee4a920f0cca51a36587c10441df8a223cb20edc0d503e5072e00980e6836f09cc1fd41a3807a00540ca40f98a2603e20cdc3e90449066600b819901961e4a0ccc017008e07da0bdce67210d0496253812482f300f44424167828250e20a5c03d1cd1035e06b81419c7e001a076c52b01d904ce1b18dd281cf039c42f41258b0212c208bc07d15e5041634e817881573e0412f9004812f0fa41d58029811200f4995833d00164a943068097015600f418f821904da18e4014928509aa066a055c33d012e13cc01e831f001608640558105000a06e402f811703fe059c0b283e50aa2157494492211852049416d88c0822f02ac082800b254a025c2278ede820b00f410c8e69229e068413c803d252239a2055c00b254a183401e80ab020a39a4103855328d24a42082d34b0157002c952860d0c3a002405590df24e22b6a055c60d007a0864734914f1dce0684103827908a217543f080ab011503d631c817a812f025c0028140812f03d401e821906e2068c04b81d281eb00f477a91ff052a00f49488184814709cc08b4083932210f46db4047808e18dc0d84047880a040431b80472a1a01a2023c2690146032c35b804704ea09541df4047819630fc023808301ea162431b8cbf16de087a041c0cb0202028c35b808315b64bbc08240838196553404141159e46406c8af8da720d90416065803a8203558400340d9910a0932003c6370bee028c31b80cb01e6101400386b703ea1c0c31b80f317fa088c25b8b6f01d606c412d80f527c60f4c80340a38c6e028a068c1db04ca0cb41918100815b337c1b88f948083192c6ba403f8792010401f4015815a032c0e780d71c7e0054136804b06c60c7c075820b2a0a0c3464d80d103c20972068c017273d02b604b801504e609b40db81cf0096070c06080cb063e02b41fd83b9020a16440f08a5903660364075820b07aa265c0ef80d1061a249446040d98016114ca0794090e9e019c1b180cb063e0dc4127833f1e9e3fac06c8115242650945b04115825e04cc0cc8144820b073c082940f0cf1041600a81b101d6091c10588ed022902b600a81b104ce073c027831127fa02c41058733281203aa04bc0150362073c02580cb01e601a471f8619041603d447695051fae025c2238d7104e21db40564097802a06c4034820b2a0a03cc0058e3f04ce09cc13681cf0096032ca9e8719069202f42388adb18f2503c07780970cb64314504899f15ca1024566409783c23d3c5714015812e0034002827304da073c02580cb21fe04c400a92a515b6111c056c67903c2052c52c4097836e073c0e186a5039604143008739062202b40e790ff2a0a18e4002826704da012c0e18363063e0214879837104ae1b54367858b012d0416a8286310c7200140e5828b04e100e600c91b2806300c401c40d780620412013c0d7004d042e018810a842f00c410b406d806201b2132c03104c909e606b8844844b00c4112417981ae05e2073c0d701cd097e01894b284b700c4160425180620a0a001c031000503b601880ec80cb00c4032424f80620dca124c0d71ebd091e018860e8483035c767423d8062096a11dc031278506be01881ae847300c4203422f81ae4202111c0d71aad087e018822e842300c46cd420b806232a20c3c0d7030d0806018849083fb00c490141f5806207f20f6c0d707ad07ae018874683d3035c14741e7806239f20f1c0d71d65077e06b8d8a83b700c449041d5806237120e5c0311b990726018892a838f035c0ed41c581ae28b20d8c03105650676018893a832f00c44a3418b806224ba0c4c031128105c6018891e82df00c4499416d806225120b0c03112610576018892c82af00c449c4155806224d20a4c03112c505160188974826700c44b9412f80622572088c031127d040e018893c820300c44ab40eb806211aa071c031126d037e018897081af00c412340d188f62f7427f406fa6020652035c051058d01a601884688013006c0334005800a072c15887470c6e1d9c15781cf00d211540718089184648d40e2811109e604c43f587110012)))) (q (q (ReplayFast.packedGroup 6 0x28d44f08a37048a099c008957b1aaa290c3ed875b10d21e84298842f21f10006044861d000a00241578639001a000498b831f1c5e004410c803d0105004675b824b059a01bc8f64001801a05d430e80050012117410b83750112000c15780190c6e29b40c488f713da23ec52f80dd0036004440087f90f421fdc3eb9393246e507c99e8d55018a030c218805b1a8a053c10c803d041a10043c48a8b087a3f145968a7d023a000200dc61d000a002422e831f029e00dc60c400d8c3a0014004845d042e000c157800d14da06244f68a5f001e1ffc0638011842e0e2c62083830eae2a2c1b181991519003e30e8c23003218dc3cf8831272648dca0f933d08621cd4820400d8112000c15794050fb220c4006815d02ae35541228e2f063e038ca0f83fd1c1a0444a2f8f83032d0036a02879f00060abc87c87630c3a0014004845d042e022400182af001a031498b831f1c5e09140078431085e14c443087d7002226546aa82c8802318740028c23003218dc350853d11021f146559040801f022418f8e2f048a000c15782a903b60c9c7999151134d0036044861d000a000c157801914ae27944c28607068e14f443f8797001a04b42b4831f048a38ba006c02f1e6651aca0f400580060fa4002827303e9001600182af002200140ae8157001a38bc1228d550fb621a43fb8335020600ec47e81891b7e123c0e4400d87d200a418f8003000a055c157815d002200640b881e7041e038c006816d18821ff440087af0fee4cf41f7819d02fa062a006c20f063e0ce40b0818b02b238fc0cb87ad0339001600883e900060abc00289e701ba003418f802912f22b6403e89ef068a066c4f8400d8076000c157800513ce0374008800d001e25e40e88f8913d61e7c247886711fa27b2007c00d055e0014008824b13be0c844ee400d855e001400889ef132a0ca401b89de800b00441098003055e07f4006800524461e7c3ff800f063e38bc12285690e3a0e2400d82c9001614fc536401b8006066c538836b13f9003e1a2844514e2066c5374005801a000c1f4807d130e00a4001800d000a01f44c3801907de004410983e91c5e0914aeb80371426003c5348dbf121229b40d39316801f29c43ab81fd26721a2c0af884d10a21f643f68803052e0c0c1c48277056a0d8c0078a26800b0034001807d130e0fa4002400d8022084c00c800d07de01f499e883510561f7440188611aaa23f41228e2f063e24a41c18757003638fc3ab8a93067a264a006c607000607f40088213055e18dc91183430ad21e7c12287ff1c5e0c7c84d8345125211141c18363003600c45328a9307fe00340998a868063066c15b8a6307fe2a1200dc36307d200e45464011946a05bc15789e1000628dc1f48637254a14ac008814d0586260403e8343086210bca578a3c80230fa400192a50a5605bc15789e1146e006431b814d043a0b0c4c0939300fa1e6c1a1882b07fa28f499e81a50a220fac35289b88007115422c801b0022000c522819b0061000e008845900062a3422a801b03361164018c089000a09340184005800a0abc31c8029007a086401b8179021238bc0b186f91d61000e0018011262e4c640198005032d00ce1b18011032e02240194003918e02243b1801108aa006c22c82af007227c406d9317063e14fc0018c7d018205e201cc005044a00cc018802902f100ce18f82d501b1004622a801b08b20abc0088a350232115401480110066115400d82af184638bc0898037017d00ce13980608023022400882810022115401440118022115400d80a315b6111c00882af08aa028c019801b08b2006431b8f3f1d52030400683f1035e45844ca81c926ea1b740764011811200441b184552b0e00cc01481948067115400d8459055e080401989e102de28fc296898080671d5c98c8389031227b44c6880101b61e847c4401188aa561c04480330db2115400d8459055e308c3188639003218dca238ee703b213ccb0780490072004485c8e2f063e00c414c801d071e485a008c3af23ee4e2c2a88011237e03d201cc45100b200e2024c029027100e6a9291811c2e252c37081251f2900ce22a934a805b0d8c19f808b19be090c10e835d27a202e200cc03300320304024802d08ba081a019c019005a09cc098804880330064024802d063e1174a0140199e82012422a863700321f3401c4019809218dc00c83f31c99006607b8439235a03dc21b8019023e452200cc0f7003201241f4802d063e0e440db83f904da01648ce8df3207e3ad48499563044e00cca5c805d0b8602943dd87c30eea15243b980a9010e03f407d812107010126039802d0052012407b861d001243fc95280850032111c56d83171e8210e48d6408580921874042800880e700b401480490c3a00240398085930a3ad403e80e280e7012407b861d00120064074805911a24672024c273005b1874042802d1c5e01cc07b8019009219b410f404980920c5c7a040498c6e46cc042802d1c5e01cc00c866d0c3a087c0248085075d0126042802d1c5e01cc00c866d0872187400480c10aa6155402480ab00b246b2055c6372be21dda024c0730032021402491f700e60064042802d1c5e19b430e821e809302140168e2f0cda1874004821f0092252a042c0ab010a3d0406a845508ba03dc611807300321f34218802d1c5e) (ReplayFast.packedGroup 6 0xc476d402f89e600140ca805b005e3a2a000c0450122193c73c810d0cf208dc002827500ae06543278001006e4394884803a80032b6c71d866d091e5394000810480d708dc002827500e6020c03f4045808a0054079405baabe3a6a02cc00902aa2924ac48a32808b016c079805901960114645405b81e60164065800522263d4460f8437206a016c1f88fc280b7001403d88c880b303cc01c806f046e001401f805904ce01ac17b805b20e101ae01c826700de01647b58237000a00fc02dc05b01561f9a02cc0051c820bdc75140518726005c1b640459c422cbc6364019840203aa002c273007201ac01d800501120b949f682ed020208dc1348c97226e0b540248291008a19e400c804904d2329c074404582020fa435b8f9d236e41a48908051020d0066035803b0072001417293ed02020fa411b83b6800b01ac1fc806b013a01640228005007609a401c89af058e2cdc00c4059807600e411a800505d60b4c0948f7e800b01ac02c8ca704d64a64134808d008a01241b88d4d24ea376c002878c80b301ac04e806b194e00e403b803b05ca09a404a80a3018200e402481cf0162503c0bf820101a2016407f879f0ffe4c7405440a380d61a8401c803b05d604041f480a30d5636ea051cecd1f46369c7b5406b80d6028c05f406b84e600e407680f500d609a401d803905d636dc9f488d3294503d6035812281e702ec01c406b807201ac077c0891f1a0bc486b406b80d609ac7c340ed8076510c11a408f846e2732035c03b1ace00e411b80370eda439435c806b011e4422044c2e5011103ae0c6806681d302c493840e396e62cf48ae402b833a28e40158a6681bf19a4087407d80720af43c5807c80670dac01940a7a042029c82540dd8136472a06dcf2f14b1036603381e726ae4eb4a7681e5022e28fa05dc235017503562f18028818f0b7c73940a9a9e6260202fc05f07cd02460869024811f35ec1a7937681170fc47cf408985d63e5203fc1c3295901f68e6940100fd01aea9186b4809b09449ea4043930a00be033802f02e2263471f899313020b0c4c48043064900be0b88215005e264c3d187230632264c4c0804386d600e2017c24d0a5600dc017898b09ee51dc4c0403993ee00e4021845313fa010c005818b00ce27ec4bd82530c06282418f90e523ad00e60358043009a28243b680670ec2062c71f8089001626b4055807d154608740548edd063e2b0434980831a3200e4928801f2a1a18640b482ef06aa023a044c9ff0092010c0268a09001601ac3b6818b00ce38fc10989fb064a0d8c66f897b03ca0c7c8eb8eaf0d26020c50081df003e07444fe8619046101ae0c58067008638fc1098aed15be2b8cac68324809b27e40c5804315b2002c4bd404393fe062c0638a0500860d8c6f389f6808727dc50280c700ce062c299886d1006219c3cf80ab13ba379c478831f01aa28240cc80910116337c4bd91d70d260954928804d03de07fc06c806b063e0e944bd8a0b140a031c033818b0a66218c4138215000e03046008519011227ec0bb843f0086128c7de40d980ee37ec76b40d5863e1a84a5d8db7007a08640b18248818f281428089fa812306640d5833d19be26ec048402f805e517a062c09d050101ae266801f04ea01aca2340bf985e08ea05cc609003d02ce8ef8f5d1b01029e0538fdc80df30e47d1402f9c7e00bc18b8ba70063265c00d402f809202e4018802f03f2067c0d081a524ea2afc03782ab0d7e02ca017c049028202fc3a087330e7600bc22485d10c2e1c3c1208251018a09340638b37007610940778166818f35241bf803a818b00f484440bf8062012405c93d71c7e02fc04e820d01f200f410c843d03a61c2c00d87050b36149c034950d17f2098c0de40bf809202e471f80b32a1a006a059c24d04ce00ea018c04901724f5c71f81410166031405f814b018e00c400d85130b3601a4a8693e304c6446c99f40c7816606640248e3f03b2473c09d82ab27c6091410083010b710316017899c817f067c0fc8199009202e49eb8e3f00de0aac9f1822b04c647642b182cf0c6a4e7c84f40b999ba035c94f40b3863e08ac12640ab85220122054c20f07161ff43d78eeb281900ce0058bc5146a261406f80330666114c5d2802b07720fea052c479002a5882000c0010165028e0008182813300040d940678002019a044c0012629021e0008b6a810b00043a94083800208f2039c001047101be000821080d30004105406180023f2a02ec00118f1016600089a880a300049f94049800206c201cc00100d100de00080f2806700045e14031800200bc01880330a1e166c1d682ab036100ce00080eb089600c401781b119ba0aaa018c0010dfa00cc07580f3002e1bc4294939f006209a44cb4033802e4e7c017823f038e1bf4378850f0a7210740b581e1088e0c4c82291a503e100be0008449005e26aa018c58b23d6071c0e5402f8a1e03aa011c051004632c2014c00114b2019c5e68b6b0c06051200dc00101d500660e2831480230fc489b400f802e1a02006c0992509001614f8d8480074c941af400180060abc30e8005001211740008a3713c205bc51f8a35042a00344c0800f10ce1fc451c400d80021874002800908ba28fc00182af146a022431c800d1c5e0c7c19b833d13ee283452186871c7228e2006c16f042a)) (q (ReplayFast.packedGroup 6 0x14c7f09301039a06d4a41900d06ba337a023c0d3027d010e18f803904da38fc10e940f0eda009402786db004e192c03082a1054e0ce41b08043028602b2016c00104da0fa419f82fb005a006c2208046805b000419f91d504da0c7c71f821d08a619e4012804f00a63f84312810b06ee41cc39c8553053e00b46c2900c809f000423c80e5206d0096000806714b20354820400d84da00e418f803d00c6086c8e2800d07e60004279803d001605d40279037050a341c0128180809f002cab840479fb2398c81340458002325c8e28e351ea63d9c7b28ec31eb607ec1c3403180020bd4827402f8002029c72e402b8002406a014c001207900961f483f30036342c22084d2802f00044cb933280230004806400584ce5352000c0110072005c11b8011000a09d400080490106392c1df826b2532361200bc00100760b9416990a48023004400b804b0055005e00a8011802e099c01c8001000a00446728039000229e401c802f00020014a8e83f105b242ba008c0170022099c01281cd0062001406580b7005236ec74d403184ce004400b8025039a00a40658917006236ec8af40319b760284836402987d20b4401b40258052009401c40298072000411b93b3011600a2017c039000200bc0508a78805f000483282d920a900ae01c8001046e449200bc011260200e4012801704ce00a601c8001046e4ecc05093be804b000400280c71c8d005e2548011802e032c00880051a26099c06e87c3101e032c04d80390002001411b90991e06548401284371c9a444c050907a804b000400282372132548445583f11f76307a00bc01500960092008c039000208dc63d82670022080c0298001009200f40e681bf002e0dc4015940f0a7600a419f402b809200dc00d83f300d202f438c40298e621ccc6a6822e802f014c0e682670196003c966839c802300e4000823709a9000600880010056005a008c01700220054035401780520004008804f0072005c16380ba802f0054008c0110c9e005c000402b8b16016200bc6db002e4e02008c011005300040388025807208dc36140118022032c000826700920094029812b039a02d40788ce91eba323c1b8803d037e3fac19f402580920a4400882670196026c01c8005046e009417d80291c9200ac17b91b480573b647b7815b286500a6008826700920a440148005046e471406580dd0f7647a401540298022099c024829100720bdc0028237238a032c06e87bb23d2391c2d78f6c804b001411b91c5019600e401480dd0f76481c01291b505ee3b647e6827d1ee500960028237238a032c06e87bb23d20094015d07d0b5e3ae2012c7bb23d2481c0658039000a08dc17b80251ee209f43c38e1a80530d2450c402585ee3f1200ec067035a00a2008c039000201c405d400180621e2c01580010022009400e833d00d90076018802b000201243c58011004a548c00e91df0c9e00e411b80cb192e001419f81990d5e1ab4b2194e5054601a41f393c707f6563402340258072032c002823700fa012cace80e12ab60094179899900ad00460188005005e004432791e5031d00460178039000200f4008402f806200e4015826700020cfc0cc804523be02cc3b6805b07d2322c01782f322c5016e18f80d8808b0004015804900620cfc0cc878b007208dc0658c9704ce0a44002803f0022472c32786af0d5a1eec8f284c5054647a402283e9191601ca022c039000a08dc02d856d278d00c6018802b066e0ce401c826701960c7c0248291000208dc022804b166e01b403783e900ee38fc2298dd32332107c8b18f4d1b7501de11b8c97000a344c8e587bb23d216e403986671b7646dc21b8f4480df08dc64b80051a26472c3dd91e900920a4400080191c7e374c0399199205a55647a28c1f165d0116018802b067200e4000806d008900c6015826706720cdc01c82370196325c02482910002001403783e9191600bc17880310096344c8e587bb23d201ce83680cd22bd01be01c831f0002001400c8e3f00b6547417985b1183d016e645958d005d00ae0248001000a08dc13a8255007200ac8ef8d2c80230044645808e80b34f4c0cc8fb480af2cbc8b140479f2a050c88c814722610116a0093aa806300147b58fa301423902017c005015d0046002823728020b140088e8c805703bc01c4001800200bc025804704ce00ac8ef93c10f16541c1a480492a1a0b1c00981cd1686036a015c001008e08dc0178c9704ce00140258d13063e0ce401883e907f60ee40228291016a54340e6806d0b22472c03387bb0056481c5a1922b092e0d0406b8d4b019216fc13d909720a20284735404580020014017803107f60c1c16381d5079500c60178339066e00040238237192e00140258d13063e472c05a80191c7e0734a0494cb019246dc8b1909502e63d12017c02f007200c440d803a806308dc002808304e900be0008005046e09d435b808323bd0006022810d0cf2000413380450122193c0868c0b06c6001435083390d5e548c3c5900b29ca00747cb8f2920ae2b6c10f8a55006200bc060806900b100c664580cf1b7500be11b800515b60452000c04500d601140868679046e0114002827500020fec1f48c0b0122015c3278e7906c600c4017801b132e07b409a813714b236ec0714031891e1cb2017c00507d208dc01c802f1b76) (q (ReplayFast.packedGroup 5 0x2954004800f00721db4a0788e309e600542f1958d2021005652a854514b205245a280df16f9004e0018005063e09b400c80011c7e19e45ce9042801f00040098003001e08941368005063e3ffca8b801501b1005e59b8c2f0766014c10186d30aa2078c1f24015843a503c61283af03760882009c003001e0894002831f01b2003c001822514aa00241b18005281e13cc4c18a3300ba0b2a007c00500060c7c00c80011c7e09b433c80c92085001619e809700060cdc005928c800709cc00282670006012c13683e90072005401083fb007e003c35081990026081435786ad0b26005c00d8893089a0ce489291c903523b7c0c9801c802f00540cc964300960874229940f014a06e402f80170c9e40b478b4017802a09b48924013800200540cc804b04da00e402a8011013200c2007c001007e325c1f4831f067e0bec009801b2082395c80d800f002e22aa010c01504da00e43f586c2800b000c025826d00720c7c0058219041a4a4403a932b0346061402484f303ae00841fd800500464e7c33c804d1935008e00080552ae100860c881650fd648bc74382bc803b0004010400f800240fc72b81fb1fb1000e000800307d2099c00e86a1001e006c4cb826d006a38f4010d03f1fb208b480d400f80020074133800f00060fec1f4831f1c7e08743b68453281e238c0108025027630bc712948f2c8650b476a88a50046054c71e8a35130a021441d40259c7e00e41368001063e38f402280250286261200ec00104ce003c0018039063e09b419f82fb003a38fc0098b37004e073421680111c7a00cc51a402780020fa464b8e3f0cf200ac01a80c9209a397c7ef904904663bda00ec0010036265c71e94728027000471f84530cf2015400e802e801f000c01c803d001608640c8932b00c6086c00d816504da265c0eb8187250a0f6c26a400d9f6a4492001c3f3001a099c136802d0086006c220809f0006014c1019301166e0ddc0a894830aa6046c093800f038207340f081990fa9003e000800f1ab60d7c2118e591fb6411c77890311f1608a43bd400380860034133802d04da006c04f8039008e000c0138199107e004a013c01b0376004c024836f2a79004e00d85170026590c02880270b1611240f44013800201e481b4003807209b400d809f008e0764007804f23d6590c2c586af0d5a004c014804101ce000a027c00119f9011e0008201063e019c52c8a750ebe011c27994770a6204bc4df886510c20ce46668eef207e41047ec90271ec2558c061813d0fd22c5c2ef861f0126226a023c00114ea003c8209317010d010e000800d04ce00b41368e3f281e114c28880470086) (ReplayFast.packedGroup 3 0x10016001c0018001018a00da000c00d02460004131826f007609ac35b80390172003a000c12300721adc6538001000a003c01d40058106007c26682750c9e001404a81c4800300ec65386b70072003c041801f099a002413a809100ca0002007c2590151000601d801105ce0002006c0cb0005002647c8048800b0204024400180023d82001c27304da0004004800f000a000c01c8fff2a2e004c11280170d86162c00640138012003c002800300720c7c00c80011ffe38fc33c95870d850026136800300260894002831f01b200040098003044a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34994 : (runProg 6 (evenMask 217) (s34994,get4 s34994 0) p34994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106 h108 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R (R Z7233 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1874,Z5956,Z1874,Z1874⟩,⟨(R u63 Z2811 63),(R (R Z6686 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z164 u20 20),Z3800,Z7412,(R Z164 u20 20)⟩,⟨Z1063,(R (R Z5408 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2099,Z6132,Z2099,Z2099⟩,⟨Z3018,(R (R Z6824 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4310 u22 22) u86 86),(R (R Z7678 u44 44) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,(R (R Z5568 u90 90) u106 106),Z1366,Z1366⟩,⟨Z2359,Z6326,Z2359,Z2359⟩,⟨Z3217,Z6960,Z3217,Z3217⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z7795 u116 116),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5758 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6534,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R Z7104 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,Z7255,(R u65 Z28 65)⟩,⟨(R u79 Z791 79),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1920 u102 102),Z5995,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,Z6719,Z2870,Z2870⟩⟩,⟨⟨Z194,Z3848,Z7578,Z194⟩,⟨(R u88 Z1159 88),(R Z5427 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,Z6162,Z2143,Z2143⟩,⟨Z3071,Z6846,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4737 u90 90),Z7696,(R u1 Z415 1)⟩,⟨Z1395,(R Z5608 u102 102),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6411,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6993,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z4970 u90 90) u102 102),(R (R Z7836 u44 44) u108 108),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1723,(R Z5791 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2632 113),Z6563,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7133,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R (R Z7285 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z889 u22 22),(R (R (R Z5370 u22 22) u86 86) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1977,Z6034,Z1977,Z1977⟩,⟨(R u49 Z2926 49),Z6738,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z247,Z3884,(R (R Z7623 u44 44) u108 108),Z247⟩,⟨Z1260,(R Z5520 u90 90),Z1260,Z1260⟩,⟨(R Z2236 u108 108),Z6202,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),Z6883,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z469,(R (R Z4795 u22 22) u86 86),Z7729,Z469⟩,⟨Z1447,Z5698,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6448,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z710 78),(R Z5008 u96 96),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1773,(R Z5813 u102 102),Z1773,Z1773⟩,⟨(R u49 Z2706 49),Z6598,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R (R Z7163 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7342,(R u1 Z104 1)⟩,⟨Z969,(R (R (R Z5387 u22 22) u86 86) u102 102),Z969,Z969⟩,⟨(R u104 Z2075 104),Z6096,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2971,Z6768,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4275 u22 22) u86 86),Z7643,(R u15 Z318 15)⟩,⟨Z1297,(R Z5543 u90 90),Z1297,Z1297⟩,⟨Z2330,Z6232,Z2330,Z2330⟩,⟨Z3195,Z6902,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z539 79),(R Z4857 u96 96),(R (R Z7761 u44 44) u108 108),(R u79 Z539 79)⟩,⟨Z1499,(R (R Z5725 u96 96) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6488,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z7048 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1813,(R Z5849 u106 106),Z1813,Z1813⟩,⟨Z2761,(R Z6663 u116 116),Z2761,Z2761⟩,⟨Z3557,Z7190,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z7239,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1887,Z5962,Z1887,Z1887⟩,⟨(R u127 Z2834 127),Z6694,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3816,Z7444,(R u84 Z175 84)⟩,⟨(R Z1071 u86 86),(R (R Z5412 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2107,Z6140,Z2107,Z2107⟩,⟨(R u63 Z3031 63),Z6829,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4400 u90 90),Z7683,(R u104 Z386 104)⟩,⟨Z1371,(R Z5578 u90 90),Z1371,Z1371⟩,⟨Z2369,Z6334,Z2369,Z2369⟩,⟨Z3221,Z6972,Z3221,Z3221⟩⟩,⟨⟨Z602,(R (R (R Z4945 u22 22) u86 86) u106 106),(R (R Z7808 u44 44) u108 108),Z602⟩,⟨(R Z1630 u24 24),(R Z5768 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2574 113),Z6539,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3351,Z7108,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7262 u116 116),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R (R Z6010 u44 44) u108 108),Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),Z6723,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3860,(R Z7585 u116 116),(R u1 Z211 1)⟩,⟨Z1167,(R (R Z5457 u96 96) u106 106),Z1167,Z1167⟩,⟨Z2153,Z6168,Z2153,Z2153⟩,⟨(R Z3096 u44 44),(R (R Z6858 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4747,(R (R Z7707 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1401,(R Z5621 u102 102),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6419,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),Z6999,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4976 u90 90),(R Z7840 u116 116),(R u79 Z657 79)⟩,⟨Z1736,(R (R Z5797 u102 102) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2636 113),Z6571,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R Z7140 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,Z7289,(R u65 Z65 65)⟩,⟨Z935,(R (R Z5374 u22 22) u86 86),Z935,Z935⟩,⟨(R u104 Z2006 104),Z6062,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2940 113),(R Z6745 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3996 u90 90),Z7628,(R Z269 u14 14)⟩,⟨(R Z1283 u90 90),(R Z5528 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,Z6211,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6888,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z483,(R Z4813 u90 90),(R Z7738 u116 116),Z483⟩,⟨Z1478,(R Z5711 u96 96),Z1478,Z1478⟩,⟨(R u49 Z2520 49),Z6464,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3261 127),Z7032,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z5014 u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1786,(R Z5819 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2727 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,Z7168,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,Z7352,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5391 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6103,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2984,(R Z6790 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4282 u22 22) u86 86),Z7648,(R u79 Z334 79)⟩,⟨Z1301,(R Z5547 u90 90),Z1301,Z1301⟩,⟨Z2342,(R (R Z6276 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3199,Z6907,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),Z4867,Z7765,(R u79 Z550 79)⟩,⟨Z1507,(R (R Z5736 u96 96) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2537 113),Z6503,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),Z7052,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1818,Z5853,Z1818,Z1818⟩,⟨(R Z2776 u22 22),Z6670,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3575,Z7216,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7246,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1894,Z5979,Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R Z6702 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3827,(R (R Z7479 u44 44) u108 108),(R u84 Z181 84)⟩,⟨Z1129,(R (R Z5416 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2128,(R (R Z6150 u44 44) u108 108),Z2128,Z2128⟩,⟨(R u127 Z3050 127),(R Z6836 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4553 u102 102),Z7687,(R u88 Z393 88)⟩,⟨Z1383,(R Z5589 u102 102),Z1383,Z1383⟩,⟨(R u78 Z2378 78),Z6344,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3225,(R Z6979 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4950 u22 22) u86 86),Z7813,(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5772 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2593 u116 116),(R (R Z6550 u44 44) u108 108),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3359,Z7117,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7268,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5362 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,Z6015,Z1934,Z1934⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6729,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7594 u116 116),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5484,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2157 u44 44),Z6184,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6873,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4786 u22 22) u86 86),(R (R Z7718 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1410,Z5650,Z1410,Z1410⟩,⟨(R Z2477 u44 44),(R (R Z6432 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4981,(R (R Z7845 u44 44) u108 108),(R u78 Z702 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5801 u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2658,(R (R Z6583 u44 44) u108 108),Z2658,Z2658⟩,⟨Z3437,Z7148,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,Z7306,(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R (R Z5379 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2029,Z6072,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6753,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (R Z4259 u22 22) u86 86) u90 90),Z7633,(R (R Z273 u14 14) u22 22)⟩,⟨Z1289,(R (R (R Z5535 u90 90) u96 96) u106 106),Z1289,Z1289⟩,⟨Z2304,(R (R Z6215 u44 44) u108 108),Z2304,Z2304⟩,⟨(R u127 Z3164 127),Z6893,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4819 u90 90) u106 106),Z7746,(R (R Z509 u90 90) u106 106)⟩,⟨Z1482,(R Z5716 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7036,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u78 Z718 78),(R Z5025 u102 102),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1791,Z5824,Z1791,Z1791⟩,⟨(R u113 Z2738 113),Z6624,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z7172,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,Z7361,(R u65 Z129 65)⟩,⟨(R u84 Z1010 84),(R (R Z5396 u22 22) u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2083,Z6111,Z2083,Z2083⟩,⟨Z2992,Z6809,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4292 u22 22) u86 86),(R (R Z7655 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1305,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1305,Z1305⟩,⟨Z2347,Z6300,Z2347,Z2347⟩,⟨Z3209,Z6913,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z557 79),(R Z4875 u102 102),(R (R Z7771 u44 44) u108 108),(R u79 Z557 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5747 u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R (R Z6516 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u96 96),(R (R Z7077 u44 44) u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5326 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1834,Z5865,Z1834,Z1834⟩,⟨(R Z2800 u102 102),(R (R Z6676 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3589,(R (R Z7222 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z7251,(R u65 Z23 65)⟩,⟨(R u79 (R u78 Z785 78) 79),(R (R Z5348 u22 22) u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1912,Z5986,Z1912,Z1912⟩,⟨(R u127 Z2852 127),Z6712,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z185,Z3831,Z7567,Z185⟩,⟨(R Z1153 u24 24),(R Z5421 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),Z6155,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z6842,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4596 u102 102) u106 106),(R (R Z7692 u44 44) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1390,(R Z5604 u96 96),Z1390,Z1390⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3229,(R (R Z6987 u44 44) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R Z617 u108 108),Z4964,Z7817,(R Z617 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5779,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6556,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,Z7128,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,Z7279,(R u1 Z41 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1944,Z6024,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6733,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R (R Z7607 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1239,(R Z5516 u90 90),Z1239,Z1239⟩,⟨(R Z2214 u44 44),Z6192,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6877 u44 44) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z455,(R (R Z4791 u22 22) u86 86),(R (R Z7725 u44 44) u108 108),Z455⟩,⟨(R u84 Z1429 84),(R Z5659 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2495 104),(R Z6439 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3253 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z706 78),Z4989,(R Z7849 u116 116),(R u78 Z706 78)⟩,⟨Z1765,(R Z5809 u102 102),Z1765,Z1765⟩,⟨(R Z2671 u20 20),(R Z6591 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3467,Z7159,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z7332,Z88⟩,⟨(R u84 Z950 84),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2064 104),Z6087,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2958 113),Z6760,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R (R (R Z4269 u22 22) u86 86) u96 96),Z7639,Z300⟩,⟨Z1293,(R (R Z5539 u90 90) u96 96),Z1293,Z1293⟩,⟨Z2326,(R Z6222 u116 116),Z2326,Z2326⟩,⟨Z3177,(R Z6898 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4836,(R Z7756 u116 116),(R u15 Z518 15)⟩,⟨Z1494,(R (R Z5721 u96 96) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6479,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z7042,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u78 Z722 78),Z5050,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1799,(R Z5839 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2745 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R (R Z7183 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z146,Z3774,(R (R (R Z7389 u44 44) u108 108) u116 116),Z146⟩,⟨Z1038,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1038,Z1038⟩,⟨Z2090,Z6124,Z2090,Z2090⟩,⟨(R (R Z3014 u90 90) u106 106),Z6817,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z353,(R (R Z4298 u22 22) u86 86),Z7665,Z353⟩,⟨Z1311,(R (R Z5556 u90 90) u102 102),Z1311,Z1311⟩,⟨Z2351,Z6312,Z2351,Z2351⟩,⟨Z3213,Z6919,Z3213,Z3213⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4937 u22 22) u86 86),(R (R (R Z7788 u44 44) u108 108) u116 116),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5754 u102 102) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6527,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5330 u22 22) u86 86) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1857 104),Z5882,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z6680 u44 44) u108 108) u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3614,Z7226,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,Z7236,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1875,Z5958,Z1875,Z1875⟩,⟨(R u63 Z2814 63),(R (R Z6687 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z165 u20 20),Z3810,(R (R Z7418 u44 44) u108 108),(R Z165 u20 20)⟩,⟨Z1065,(R (R Z5409 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2102,Z6136,Z2102,Z2102⟩,⟨(R u63 Z3019 63),(R Z6826 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4384 u90 90),(R (R (R Z7679 u44 44) u108 108) u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1367,(R (R Z5569 u90 90) u106 106),Z1367,Z1367⟩,⟨Z2360,(R (R Z6330 u44 44) u108 108),Z2360,Z2360⟩,⟨Z3218,(R (R Z6966 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨Z593,(R (R Z4942 u22 22) u86 86),Z7796,Z593⟩,⟨(R Z1627 u24 24),(R Z5759 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2551 49),Z6535,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z7105,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,Z7256,(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R (R Z5353 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),Z5998,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2881 u24 24),Z6720,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z199 1),Z3849,Z7580,(R u1 Z199 1)⟩,⟨(R u88 Z1161 88),(R Z5430 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,Z6163,Z2144,Z2144⟩,⟨Z3086,Z6847,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),Z4738,(R (R Z7700 u44 44) u108 108),(R u1 Z424 1)⟩,⟨Z1397,Z5615,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6412,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z6996 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z4972 u90 90) u106 106),(R Z7837 u116 116),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1733,(R Z5792 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2633 113),Z6564,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,(R Z7134 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R (R Z7286 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5371 u22 22) u86 86) u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2001 u40 40),Z6040,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),Z6739,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z251,Z3885,(R (R (R Z7624 u44 44) u108 108) u116 116),Z251⟩,⟨Z1273,(R (R Z5521 u90 90) u96 96),Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z6203,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z6884,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z475,(R (R Z4796 u22 22) u86 86),(R Z7731 u116 116),Z475⟩,⟨Z1452,Z5704,Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6452,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 Z711 78),(R Z5009 u96 96),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1774,(R Z5815 u102 102),Z1774,Z1774⟩,⟨(R u49 Z2707 49),Z6607,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R (R (R Z7164 u44 44) u108 108) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z7343,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2076 104),Z6098,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2977,Z6783,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4276 u22 22) u86 86),Z7644,(R u15 Z320 15)⟩,⟨Z1298,(R (R Z5544 u90 90) u106 106),Z1298,Z1298⟩,⟨Z2331,Z6256,Z2331,Z2331⟩,⟨Z3196,Z6904,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z543 79),(R Z4859 u102 102),(R (R Z7762 u44 44) u108 108),(R u79 Z543 79)⟩,⟨Z1500,(R (R Z5733 u96 96) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6492,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z7049,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5317 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,(R Z5850 u106 106),Z1814,Z1814⟩,⟨Z2767,Z6666,Z2767,Z2767⟩,⟨Z3560,Z7193,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7240,(R u1 Z9 1)⟩,⟨Z758,(R (R (R Z5339 u22 22) u86 86) u90 90),Z758,Z758⟩,⟨Z1891,Z5964,Z1891,Z1891⟩,⟨(R u127 Z2837 127),Z6695,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z176,Z3817,(R Z7450 u116 116),Z176⟩,⟨(R Z1072 u86 86),(R (R Z5413 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2108,Z6146,Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z6830,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4404 u90 90),Z7684,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1377,(R Z5580 u90 90),Z1377,Z1377⟩,⟨(R Z2371 u14 14),Z6336,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3222,Z6974,Z3222,Z3222⟩⟩,⟨⟨Z603,(R (R Z4947 u22 22) u86 86),(R (R (R Z7809 u44 44) u108 108) u116 116),Z603⟩,⟨(R Z1631 u24 24),(R Z5769 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),Z6540,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7263,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5358 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R (R Z6011 u44 44) u108 108),Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6726 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,Z7587,(R u1 Z213 1)⟩,⟨Z1181,(R Z5462 u96 96),Z1181,Z1181⟩,⟨Z2154,Z6174,Z2154,Z2154⟩,⟨(R Z3097 u44 44),Z6861,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4749,Z7708,(R u65 Z440 65)⟩,⟨Z1404,(R Z5623 u102 102),Z1404,Z1404⟩,⟨Z2454,Z6426,Z2454,Z2454⟩,⟨(R u63 Z3244 63),Z7000,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4977 u90 90),(R Z7841 u116 116),(R u79 Z658 79)⟩,⟨Z1737,(R (R Z5798 u102 102) u106 106),Z1737,Z1737⟩,⟨(R Z2645 u116 116),Z6578,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,(R Z7142 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7290 u116 116),(R u65 Z66 65)⟩,⟨Z936,(R (R (R Z5375 u22 22) u86 86) u106 106),Z936,Z936⟩,⟨(R u104 Z2007 104),Z6063,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2943 113),Z6746,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4058 u22 22) u86 86),Z7629,(R Z270 u22 22)⟩,⟨(R Z1285 u90 90),(R Z5531 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6890,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4815 u90 90) u96 96),Z7740,(R Z484 u14 14)⟩,⟨Z1479,(R Z5712 u96 96),Z1479,Z1479⟩,⟨(R u49 Z2521 49),Z6470,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3262 127),Z7033,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u78 Z715 78),Z5019,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1787,(R Z5821 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2731 113),Z6615,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,Z7169,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7353,(R u65 Z126 65)⟩,⟨(R u84 Z1004 84),(R (R Z5392 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6104,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2986,Z6792,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4284 u22 22) u86 86),(R Z7649 u116 116),(R u79 Z335 79)⟩,⟨Z1302,(R Z5548 u90 90),Z1302,Z1302⟩,⟨Z2343,Z6280,Z2343,Z2343⟩,⟨Z3200,Z6908,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4869 u102 102) u106 106),(R Z7766 u116 116),(R u79 Z551 79)⟩,⟨Z1513,(R (R Z5737 u96 96) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2538 113),Z6504,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),Z7058,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5321 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,Z5857,Z1821,Z1821⟩,⟨(R Z2778 u22 22),Z6672,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3578,Z7217,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7247,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R (R Z5344 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,Z5982,Z1896,Z1896⟩,⟨(R u127 Z2847 127),(R Z6703 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z182,Z3828,(R (R (R Z7480 u44 44) u108 108) u116 116),Z182⟩,⟨Z1141,(R (R Z5417 u22 22) u86 86),Z1141,Z1141⟩,⟨(R Z2130 u106 106),(R (R Z6151 u44 44) u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),Z6837,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4555 u102 102),Z7688,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1387,(R Z5598 u96 96),Z1387,Z1387⟩,⟨(R u78 Z2384 78),Z6346,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3226,Z6980,Z3226,Z3226⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4951 u22 22) u86 86),Z7814,(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5773 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R (R Z6551 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3372,Z7118,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R Z7269 u116 116),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,(R Z6018 u116 116),Z1941,Z1941⟩,⟨(R u104 Z2899 104),Z6730,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,Z7596,(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5510 u90 90) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2162 u44 44),Z6186,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3119 u116 116),(R (R Z6874 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4788 u22 22) u86 86) u96 96),Z7722,(R u65 Z449 65)⟩,⟨Z1413,Z5652,Z1413,Z1413⟩,⟨(R Z2478 u40 40),Z6434,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),Z7012,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4982 u102 102),(R (R (R Z7846 u44 44) u108 108) u116 116),(R u78 Z703 78)⟩,⟨(R Z1761 u102 102),(R Z5802 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2664,(R (R Z6584 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3463,Z7150,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7321,(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R (R Z5380 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2061 104),(R (R Z6082 u44 44) u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2953 113),Z6754,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u78 Z275 78),(R (R (R Z4260 u22 22) u86 86) u90 90),Z7635,(R u78 Z275 78)⟩,⟨Z1290,(R (R Z5536 u90 90) u96 96),Z1290,Z1290⟩,⟨Z2312,(R (R Z6216 u44 44) u108 108),Z2312,Z2312⟩,⟨(R u127 Z3165 127),Z6895,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R Z4822 u90 90),Z7747,Z512⟩,⟨Z1490,(R (R Z5717 u96 96) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7037,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u78 Z719 78),(R Z5027 u102 102),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1796,Z5828,Z1796,Z1796⟩,⟨(R u113 Z2739 113),Z6626,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z7173,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R (R Z7365 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2084,Z6112,Z2084,Z2084⟩,⟨Z3002,(R (R Z6813 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4294 u22 22) u86 86),(R Z7657 u116 116),(R u79 Z344 79)⟩,⟨Z1306,(R (R Z5553 u90 90) u102 102),Z1306,Z1306⟩,⟨Z2348,Z6302,Z2348,Z2348⟩,⟨Z3210,(R Z6914 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z562,(R Z4887 u106 106),(R (R Z7782 u44 44) u108 108),Z562⟩,⟨Z1553,(R Z5749 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z6519,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7079 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1845 104),Z5868,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2801 u86 86),(R (R (R Z6677 u44 44) u108 108) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3593,Z7223,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R (R Z7252 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 (R u78 Z786 78) 79),(R (R Z5349 u22 22) u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1913,Z5990,Z1913,Z1913⟩,⟨Z2855,Z6713,Z2855,Z2855⟩⟩,⟨⟨(R u84 Z186 84),Z3832,(R (R Z7573 u44 44) u108 108),(R u84 Z186 84)⟩,⟨(R Z1154 u24 24),(R (R Z5422 u90 90) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,Z6156,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4606 u102 102),Z7693,Z406⟩,⟨Z1392,(R Z5605 u96 96),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6406,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6990,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4966 u90 90),(R (R Z7833 u44 44) u108 108),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5785,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),(R Z6558 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,Z7129,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,Z7282,(R u1 Z42 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R (R Z5367 u22 22) u86 86) u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1947 u40 40),Z6026,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2912,Z6735,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z3879,Z7611,(R u65 Z238 65)⟩,⟨Z1242,(R Z5517 u90 90),Z1242,Z1242⟩,⟨Z2229,Z6194,Z2229,Z2229⟩,⟨(R (R Z3123 u108 108) u116 116),Z6879,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z459,(R (R (R Z4792 u22 22) u86 86) u106 106),(R (R Z7726 u44 44) u108 108),Z459⟩,⟨Z1430,(R Z5663 u102 102),Z1430,Z1430⟩,⟨(R Z2503 u108 108),Z6442,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),Z7023,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z707 78),(R Z5002 u96 96),(R Z7850 u116 116),(R u78 Z707 78)⟩,⟨Z1770,(R Z5810 u102 102),Z1770,Z1770⟩,⟨(R Z2672 u20 20),Z6594,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3488,(R Z7160 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,Z7333,(R u1 Z91 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2065 104),Z6088,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2965,(R Z6761 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7640 u116 116),(R u15 Z308 15)⟩,⟨Z1294,(R (R Z5540 u90 90) u96 96),Z1294,Z1294⟩,⟨Z2327,Z6226,Z2327,Z2327⟩,⟨Z3188,Z6899,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4850 u96 96) u102 102),Z7758,(R u15 Z519 15)⟩,⟨Z1495,(R (R Z5722 u96 96) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6480,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7043,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u78 Z723 78),Z5051,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1800,(R Z5843 u106 106),Z1800,Z1800⟩,⟨Z2750,(R (R Z6656 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3542,Z7184,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z148,Z3793,(R (R Z7390 u44 44) u108 108),Z148⟩,⟨(R Z1045 u22 22),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2093,Z6128,Z2093,Z2093⟩,⟨(R (R Z3015 u90 90) u106 106),Z6818,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z354,(R (R Z4299 u22 22) u86 86),Z7666,Z354⟩,⟨Z1341,(R (R Z5558 u90 90) u102 102),Z1341,Z1341⟩,⟨Z2353,Z6314,Z2353,Z2353⟩,⟨Z3214,Z6920,Z3214,Z3214⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4938 u22 22) u86 86) u90 90),(R (R Z7789 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5755 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6528,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,Z7098,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5935 u44 44) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6682 u44 44) u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3615,Z7227,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7237,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1880,Z5959,Z1880,Z1880⟩,⟨(R u63 Z2815 63),(R (R Z6688 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z172,Z3813,Z7423,Z172⟩,⟨Z1069,(R (R Z5410 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2104,Z6138,Z2104,Z2104⟩,⟨(R u63 Z3024 63),Z6827,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4395 u90 90) u106 106),(R (R Z7680 u44 44) u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1369,(R (R Z5571 u90 90) u106 106),Z1369,Z1369⟩,⟨Z2362,(R (R Z6331 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3219,Z6970,Z3219,Z3219⟩⟩,⟨⟨Z594,(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R Z7803 u44 44) u108 108),Z594⟩,⟨(R Z1628 u24 24),(R Z5760 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2572 113),Z6536,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,Z7106,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,Z7257,(R u65 Z30 65)⟩,⟨Z811,(R (R (R Z5354 u22 22) u86 86) u102 102),Z811,Z811⟩,⟨Z1923,Z6006,Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),Z6721,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R (R Z7583 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R Z5432 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,Z6164,Z2145,Z2145⟩,⟨(R Z3094 u44 44),(R (R Z6851 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4740 u96 96),Z7701,(R u1 Z426 1)⟩,⟨Z1398,(R (R Z5618 u102 102) u106 106),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6414,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6997,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4974 u90 90),Z7838,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1734,(R Z5795 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2634 113),Z6566,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z7135,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R Z7287 u116 116),(R u65 Z63 65)⟩,⟨Z917,(R (R (R Z5372 u22 22) u86 86) u96 96),Z917,Z917⟩,⟨(R Z2002 u40 40),Z6054,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),Z6740,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z260,(R (R Z3911 u22 22) u86 86),(R (R Z7625 u44 44) u108 108),Z260⟩,⟨Z1274,(R Z5522 u90 90),Z1274,Z1274⟩,⟨(R Z2238 u108 108),Z6204,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z6885,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4797 u22 22) u86 86),(R (R Z7736 u44 44) u108 108),(R Z480 u14 14)⟩,⟨Z1465,(R (R Z5708 u96 96) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6454,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z712 78),(R Z5010 u96 96),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1783,(R Z5816 u102 102),Z1783,Z1783⟩,⟨(R u49 Z2717 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3496,(R (R Z7165 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R (R Z7348 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6100,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2978,Z6784,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4278 u22 22) u86 86) u102 102),Z7646,(R u79 Z328 79)⟩,⟨Z1299,(R Z5545 u90 90),Z1299,Z1299⟩,⟨Z2338,(R (R Z6274 u44 44) u108 108),Z2338,Z2338⟩,⟨Z3197,Z6905,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z544 79),(R Z4861 u106 106),(R Z7763 u116 116),(R u79 Z544 79)⟩,⟨Z1501,(R (R Z5734 u96 96) u106 106),Z1501,Z1501⟩,⟨(R u113 Z2535 113),Z6494,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z7050 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1815,(R Z5851 u106 106),Z1815,Z1815⟩,⟨Z2774,Z6667,Z2774,Z2774⟩,⟨Z3566,(R Z7199 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R Z7243 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1892,Z5970,Z1892,Z1892⟩,⟨(R u127 Z2840 127),Z6696,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3823,(R Z7458 u116 116),(R u84 Z177 84)⟩,⟨(R Z1074 u86 86),(R (R Z5414 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2109,Z6147,Z2109,Z2109⟩,⟨(R u127 Z3045 127),(R (R Z6834 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4408 u90 90),(R Z7685 u116 116),(R u88 Z391 88)⟩,⟨Z1381,(R Z5581 u90 90),Z1381,Z1381⟩,⟨(R Z2373 u14 14),Z6342,(R Z2373 u14 14),(R Z2373 u14 14)⟩,⟨Z3223,(R (R Z6977 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z605,(R (R Z4948 u22 22) u86 86),(R (R Z7810 u44 44) u108 108),Z605⟩,⟨Z1659,(R Z5770 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2576 113),Z6546,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3355,(R (R Z7113 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z7264,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5359 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R (R Z6012 u44 44) u108 108),Z1932,Z1932⟩,⟨(R u104 Z2888 104),Z6727,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,Z7588,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5464 u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2155,Z6175,Z2155,Z2155⟩,⟨Z3101,(R (R Z6869 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4784 u22 22) u86 86),Z7710,(R u65 Z441 65)⟩,⟨Z1406,Z5639,Z1406,Z1406⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6430 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R (R Z7004 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4978 u90 90),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u79 Z659 79)⟩,⟨Z1754,(R (R Z5799 u102 102) u106 106),Z1754,Z1754⟩,⟨Z2652,Z6579,Z2652,Z2652⟩,⟨Z3433,Z7144,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R Z7291 u116 116),(R u65 Z67 65)⟩,⟨Z937,(R (R Z5377 u22 22) u86 86),Z937,Z937⟩,⟨(R u104 Z2009 104),Z6064,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2946 113),Z6747,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4254 u22 22) u86 86),(R Z7631 u116 116),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1286 u90 90),(R (R Z5532 u90 90) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,(R (R Z6213 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6891,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4816 u90 90),(R (R Z7743 u44 44) u108 108),(R u78 Z486 78)⟩,⟨Z1480,(R Z5714 u96 96),Z1480,Z1480⟩,⟨(R u49 Z2522 49),Z6472,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),(R Z7034 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z5022 u102 102) u106 106),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1788,(R Z5822 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2732 113),Z6622,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R Z7170 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R (R Z7357 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5393 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2081 104),Z6108,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2989,Z6807,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4286 u22 22) u86 86) u106 106),Z7650,(R u79 Z340 79)⟩,⟨Z1303,(R Z5550 u90 90),Z1303,Z1303⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨Z3201,Z6909,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),(R Z4871 u102 102),(R Z7767 u116 116),(R u79 Z555 79)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5745 u96 96),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u113 Z2540 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5323 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z5863,Z1822,Z1822⟩,⟨Z2781,(R (R Z6674 u44 44) u108 108),Z2781,Z2781⟩,⟨Z3579,Z7218,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7248,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,Z5983,Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R Z6706 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3829,(R (R Z7482 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z1142,(R Z5418 u90 90),Z1142,Z1142⟩,⟨(R Z2131 u106 106),(R (R Z6152 u44 44) u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),Z6838,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4561 u106 106),Z7689,(R u104 Z397 104)⟩,⟨Z1388,(R (R Z5599 u96 96) u102 102),Z1388,Z1388⟩,⟨(R u78 Z2390 78),Z6348,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3227,Z6982,Z3227,Z3227⟩⟩,⟨⟨(R Z615 u108 108),(R Z4952 u90 90),(R Z7815 u116 116),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R (R Z7123 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,Z7270,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,(R Z6019 u116 116),Z1942,Z1942⟩,⟨(R u88 Z2900 88),Z6731,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R (R Z7600 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5512 u90 90) u102 102),Z1235,Z1235⟩,⟨Z2189,Z6188,Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R (R (R Z6875 u44 44) u108 108) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4789 u22 22) u86 86),(R (R Z7723 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R Z1418 u20 20),(R Z5653 u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6436,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z7014,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z704 78),Z4987,(R (R (R Z7847 u44 44) u108 108) u116 116),(R u78 Z704 78)⟩,⟨(R Z1762 u106 106),(R Z5803 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2669 u20 20),Z6588,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3464,Z7151,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3742,(R (R Z7327 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R (R Z5381 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2062 104),(R (R Z6083 u44 44) u108 108),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2955 113),Z6755,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4262 u22 22) u86 86),Z7637,(R u78 Z284 78)⟩,⟨Z1291,(R (R Z5537 u90 90) u96 96),Z1291,Z1291⟩,⟨Z2318,Z6218,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4825 u90 90),(R (R Z7754 u44 44) u108 108),(R u15 Z513 15)⟩,⟨Z1491,(R (R (R Z5718 u96 96) u102 102) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z7040,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u78 Z720 78),(R Z5029 u106 106),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1797,Z5837,Z1797,Z1797⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,Z7177,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z139,Z3771,Z7368,Z139⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5399 u22 22) u86 86) u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2086,Z6118,Z2086,Z2086⟩,⟨(R Z3012 u106 106),(R Z6815 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4296 u22 22) u86 86),(R (R Z7662 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1307,(R (R Z5554 u90 90) u102 102),Z1307,Z1307⟩,⟨Z2349,Z6308,Z2349,Z2349⟩,⟨Z3211,Z6915,Z3211,Z3211⟩⟩,⟨⟨Z565,(R Z4888 u106 106),Z7783,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6520,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z7095,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1848,Z5869,Z1848,Z1848⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z6678 u44 44) u108 108) u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3602,(R Z7224 u116 116),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z7253,(R u65 Z25 65)⟩,⟨(R u79 (R u78 Z788 78) 79),(R (R Z5350 u22 22) u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1918 u102 102),Z5992,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,Z6714,Z2859,Z2859⟩⟩,⟨⟨(R u84 Z187 84),Z3842,Z7574,(R u84 Z187 84)⟩,⟨(R u88 Z1156 88),(R (R Z5424 u90 90) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,(R Z6158 u116 116),Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6844,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4656 u106 106),(R Z7694 u116 116),(R u1 Z408 1)⟩,⟨Z1393,(R Z5606 u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6408,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6991,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4968 u90 90) u96 96),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5788,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),(R Z6559 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3394,Z7131,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R (R Z7283 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5368 u22 22) u86 86) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1948 u40 40),Z6028,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2920 49),Z6736,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R (R Z7618 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1248,(R Z5518 u90 90),Z1248,Z1248⟩,⟨Z2230,Z6196,Z2230,Z2230⟩,⟨(R u63 Z3125 63),Z6880,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z462,(R (R Z4793 u22 22) u86 86),(R Z7727 u116 116),Z462⟩,⟨(R u84 Z1440 84),Z5671,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2509 49),Z6444,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z7026,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z5003 u96 96) u102 102),Z7851,(R u78 Z708 78)⟩,⟨Z1771,(R Z5811 u102 102),Z1771,Z1771⟩,⟨(R Z2673 u20 20),Z6595,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R (R Z7338 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2073 104),(R Z6090 u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2966,Z6762,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4271 u22 22) u86 86) u96 96),Z7641,(R u15 Z309 15)⟩,⟨Z1295,(R (R Z5541 u90 90) u96 96),Z1295,Z1295⟩,⟨Z2328,Z6228,Z2328,Z2328⟩,⟨Z3192,Z6900,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4852 u96 96) u106 106),(R (R Z7759 u44 44) u108 108),(R u15 Z525 15)⟩,⟨Z1496,(R (R Z5723 u96 96) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2531 113),(R Z6482 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z7044,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R Z5846 u106 106),Z1808,Z1808⟩,⟨Z2753,Z6660,Z2753,Z2753⟩,⟨Z3543,Z7186,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z159,Z3794,(R (R Z7391 u44 44) u108 108),Z159⟩,⟨(R Z1046 u22 22),(R (R Z5404 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2095,Z6130,Z2095,Z2095⟩,⟨(R (R Z3016 u90 90) u106 106),Z6819,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z364,(R (R Z4302 u22 22) u86 86),(R (R Z7673 u44 44) u108 108),Z364⟩,⟨Z1343,(R (R Z5559 u90 90) u106 106),Z1343,Z1343⟩,⟨Z2354,Z6318,Z2354,Z2354⟩,⟨Z3215,Z6921,Z3215,Z3215⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4939 u22 22) u86 86),(R (R Z7790 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5756 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6530,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨Z2806,(R (R Z6683 u44 44) u108 108),Z2806,Z2806⟩,⟨Z3616,Z7228,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7238,(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z6690 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z173 84),Z3814,(R (R Z7429 u44 44) u108 108),(R u84 Z173 84)⟩,⟨(R Z1070 u86 86),(R (R Z5411 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2105,Z6139,Z2105,Z2105⟩,⟨(R u63 Z3025 63),Z6828,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4396 u90 90) u106 106),(R (R Z7681 u44 44) u108 108),(R u88 Z382 88)⟩,⟨Z1370,(R Z5577 u90 90),Z1370,Z1370⟩,⟨Z2365,(R (R Z6332 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3220,Z6971,Z3220,Z3220⟩⟩,⟨⟨Z599,(R (R Z4944 u22 22) u86 86),Z7804,Z599⟩,⟨Z1629,(R Z5761 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2573 113),Z6538,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,Z7107,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R (R Z7260 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5355 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1929,Z6007,Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),Z6722,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3858,Z7584,(R u1 Z201 1)⟩,⟨(R u88 Z1165 88),Z5441,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,Z6166,Z2146,Z2146⟩,⟨(R Z3095 u44 44),Z6855,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4741,(R Z7702 u116 116),(R u65 Z434 65)⟩,⟨Z1400,(R Z5620 u102 102),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6418,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6998 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4975 u90 90),Z7839,(R u79 Z656 79)⟩,⟨Z1735,(R (R Z5796 u102 102) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2635 113),Z6568,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z7136,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7288,(R u65 Z64 65)⟩,⟨Z934,(R (R (R Z5373 u22 22) u86 86) u102 102),Z934,Z934⟩,⟨(R u104 Z2004 104),Z6056,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z3986 u22 22) u86 86),(R (R Z7626 u44 44) u108 108),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1282 u90 90),(R (R Z5525 u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2240 u108 108),Z6210,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),Z6886,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4798 u22 22) u86 86),Z7737,(R Z481 u14 14)⟩,⟨Z1470,(R (R Z5710 u96 96) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6456,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z7031 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 Z713 78),(R Z5012 u102 102),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1785,(R Z5818 u106 106),Z1785,Z1785⟩,⟨(R u49 Z2719 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R (R Z7166 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,Z7351,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6102,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2981,(R (R Z6788 u44 44) u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R (R Z7647 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1300,(R Z5546 u90 90),Z1300,Z1300⟩,⟨Z2339,(R (R Z6275 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3198,Z6906,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z545 79),Z4866,Z7764,(R u79 Z545 79)⟩,⟨Z1504,(R (R Z5735 u96 96) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6498,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),Z7051,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5319 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R Z5852 u106 106),Z1817,Z1817⟩,⟨(R Z2775 u22 22),Z6668,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,Z7215,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7244,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R (R Z5342 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1893,Z5978,Z1893,Z1893⟩,⟨(R u127 Z2841 127),Z6700,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u84 Z179 84),Z3826,(R (R Z7463 u44 44) u108 108),(R u84 Z179 84)⟩,⟨Z1075,(R (R Z5415 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2122,Z6148,Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z6835,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4419 u90 90),(R Z7686 u116 116),(R u104 Z392 104)⟩,⟨Z1382,(R Z5583 u90 90),Z1382,Z1382⟩,⟨Z2377,Z6343,Z2377,Z2377⟩,⟨Z3224,Z6978,Z3224,Z3224⟩⟩,⟨⟨Z612,(R (R Z4949 u22 22) u86 86),(R (R Z7811 u44 44) u108 108),Z612⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5771 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),Z6548,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3357,Z7114,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R (R Z7267 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5360 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1933,Z6014,Z1933,Z1933⟩,⟨(R u88 Z2889 88),(R Z6728 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R (R Z7592 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5465,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2156,Z6182,Z2156,Z2156⟩,⟨Z3110,Z6870,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4785 u22 22) u86 86) u90 90),Z7711,(R u65 Z446 65)⟩,⟨Z1407,Z5646,Z1407,Z1407⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6431 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z7006 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4980 u96 96),(R (R Z7844 u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5800 u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2653,(R (R Z6582 u44 44) u108 108),Z2653,Z2653⟩,⟨Z3434,(R (R Z7147 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,Z7292,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R (R Z5378 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2010 104),Z6068,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),Z6751,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4258 u22 22) u86 86) u90 90),Z7632,(R (R Z272 u14 14) u22 22)⟩,⟨Z1287,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1287,Z1287⟩,⟨Z2303,(R (R Z6214 u44 44) u108 108),Z2303,Z2303⟩,⟨(R u127 Z3163 127),Z6892,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4817 u90 90) u102 102),Z7744,(R u78 Z496 78)⟩,⟨Z1481,(R Z5715 u96 96),Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R (R Z6473 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z7035 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u78 Z717 78),(R Z5024 u102 102),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1789,Z5823,Z1789,Z1789⟩,⟨(R u113 Z2733 113),Z6623,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,(R Z7171 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7359 u116 116),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5395 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6110,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2990,Z6808,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4290 u22 22) u86 86),Z7651,(R u79 Z341 79)⟩,⟨Z1304,(R (R Z5551 u90 90) u102 102),Z1304,Z1304⟩,⟨Z2345,Z6298,Z2345,Z2345⟩,⟨Z3208,(R (R Z6912 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),(R Z4872 u102 102),Z7768,(R u79 Z556 79)⟩,⟨(R u78 Z1536 78),(R Z5746 u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2541,(R (R Z6515 u44 44) u108 108),Z2541,Z2541⟩,⟨(R u127 Z3298 127),(R Z7065 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5325 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨Z2790,(R (R Z6675 u44 44) u108 108),Z2790,Z2790⟩,⟨Z3585,Z7219,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7249,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R (R Z5346 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z5984,Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6710,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3830,(R Z7487 u116 116),(R u84 Z184 84)⟩,⟨(R Z1150 u24 24),(R (R Z5420 u90 90) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2133 u106 106),Z6154,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),Z6840,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4593 u102 102) u106 106),Z7691,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1389,(R (R Z5601 u96 96) u106 106),Z1389,Z1389⟩,⟨(R (R Z2395 u102 102) u106 106),Z6402,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3228,Z6984,Z3228,Z3228⟩⟩,⟨⟨(R Z616 u108 108),(R Z4955 u96 96),(R Z7816 u116 116),(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,Z7127,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R (R Z7278 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z864,(R (R (R Z5365 u22 22) u86 86) u96 96),Z864,Z864⟩,⟨Z1943,Z6022,Z1943,Z1943⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6732,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,Z7604,(R u65 Z233 65)⟩,⟨Z1236,(R (R Z5514 u90 90) u106 106),Z1236,Z1236⟩,⟨(R Z2212 u44 44),Z6190,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6876 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4790 u22 22) u86 86) u102 102),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u65 Z452 65)⟩,⟨(R u84 Z1428 84),(R (R Z5656 u96 96) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u104 Z2494 104),(R Z6438 u116 116),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3252 127),Z7015,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z705 78),Z4988,(R (R Z7848 u44 44) u108 108),(R u78 Z705 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5807 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2670 u20 20),(R Z6590 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3465,(R (R Z7158 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3745,Z7330,Z87⟩,⟨(R u84 Z949 84),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2063 104),(R (R Z6084 u44 44) u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2956 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4266 u22 22) u86 86),(R (R Z7638 u44 44) u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨Z1292,(R (R Z5538 u90 90) u96 96),Z1292,Z1292⟩,⟨Z2319,Z6219,Z2319,Z2319⟩,⟨Z3175,Z6897,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),(R Z4827 u96 96),Z7755,(R u15 Z517 15)⟩,⟨Z1492,(R (R Z5720 u96 96) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z6478,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z7041,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u78 Z721 78),Z5047,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1798,(R Z5838 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2744 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z7179,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z7376,Z141⟩,⟨Z1023,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1023,Z1023⟩,⟨Z2087,Z6119,Z2087,Z2087⟩,⟨(R Z3013 u90 90),Z6816,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z349,(R (R Z4297 u22 22) u86 86),Z7663,Z349⟩,⟨Z1308,(R (R Z5555 u90 90) u102 102),Z1308,Z1308⟩,⟨Z2350,Z6310,Z2350,Z2350⟩,⟨Z3212,Z6916,Z3212,Z3212⟩⟩,⟨⟨Z579,Z4894,(R (R Z7787 u44 44) u108 108),Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5753 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6522 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,Z7096,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5329 u22 22) u86 86) u90 90) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1851 104),Z5871,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z6679 u44 44) u108 108) u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3613,Z7225,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7254 u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),(R (R Z5351 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),Z5994,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,Z6718,Z2860,Z2860⟩⟩,⟨⟨Z189,Z3847,Z7577,Z189⟩,⟨(R u88 Z1158 88),(R Z5426 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,(R Z6159 u116 116),Z2142,Z2142⟩,⟨Z3068,(R Z6845 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4735 u22 22) u86 86),Z7695,(R u1 Z414 1)⟩,⟨Z1394,(R Z5607 u96 96),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6410,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z6992,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4969 u90 90),(R (R Z7835 u44 44) u108 108),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1712,(R (R Z5789 u102 102) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6562,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R (R Z7132 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R (R (R Z7284 u44 44) u108 108) u116 116),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5369 u22 22) u86 86) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1950 u40 40),Z6032,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2921 49),Z6737,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,Z3881,Z7622,Z244⟩,⟨Z1259,(R Z5519 u90 90),Z1259,Z1259⟩,⟨Z2235,Z6198,Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R Z6882 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z463,(R (R Z4794 u22 22) u86 86),Z7728,Z463⟩,⟨(R (R Z1443 u90 90) u96 96),Z5683,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),Z6446,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z5005 u96 96) u106 106),(R Z7852 u116 116),(R u78 Z709 78)⟩,⟨Z1772,(R Z5812 u102 102),Z1772,Z1772⟩,⟨Z2700,Z6596,Z2700,Z2700⟩,⟨Z3491,Z7162,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7341,(R u1 Z101 1)⟩,⟨(R u84 Z953 84),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 Z2074 104),Z6095,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2968,Z6763,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4272 u22 22) u86 86) u96 96),Z7642,(R u15 Z315 15)⟩,⟨Z1296,(R (R Z5542 u90 90) u102 102),Z1296,Z1296⟩,⟨Z2329,Z6230,Z2329,Z2329⟩,⟨Z3194,Z6901,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),(R Z4855 u96 96),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u15 Z531 15)⟩,⟨Z1497,(R (R Z5724 u96 96) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6486,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z7047,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5314 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1812,(R Z5847 u106 106),Z1812,Z1812⟩,⟨Z2756,(R Z6662 u116 116),Z2756,Z2756⟩,⟨Z3553,Z7187,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z163,Z3799,(R Z7396 u116 116),Z163⟩,⟨(R Z1048 u22 22),(R (R Z5405 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z6131,Z2096,Z2096⟩,⟨(R (R Z3017 u90 90) u106 106),Z6820,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4306 u22 22) u86 86),Z7677,(R (R Z376 u24 24) u40 40)⟩,⟨Z1364,(R (R Z5567 u90 90) u106 106),Z1364,Z1364⟩,⟨Z2356,Z6319,Z2356,Z2356⟩,⟨Z3216,(R (R Z6927 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4940 u22 22) u86 86),Z7793,(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5757 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6532,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R (R Z7102 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,Z5955,Z1873,Z1873⟩,⟨(R u63 Z2808 63),(R (R Z6684 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3617,Z7229,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34994 ok34994)
