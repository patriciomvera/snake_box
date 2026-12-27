import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23345 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981874338628845584) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 113261777895476) (lf 10805813393) (lf 10805813393)) (node (lf 129206375243915) (lf 1004406083345154104) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943791) (lf 909817290051633188) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 1008906383028650038) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 963869282075672628) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418129) (lf 111057050468426) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329366109) (lf 97864320155698) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 1008889885857480728) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 12818743391) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 6936804511016068513804) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293461) (lf 990899676335702084) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 8855364982673246896156) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198940) (lf 1004413778584485924) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990891) (lf 8560117993903508357140) (lf 1990891) (lf 1990891)) (lf 3490127))) (node (node (node (lf 1335435) (lf 89620666974236) (lf 1335435) (lf 1335435)) (node (lf 10773348921001831055364) (lf 131953878499386) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625469003) (lf 1004411581171810364) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880275) (lf 765703201487142950) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479126669) (lf 1008923975214694486) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816619602099) (lf 8265123228703135580212) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698569875) (lf 7785406544) (lf 14698569875) (lf 14698569875)) (node (lf 1007727) (lf 882806689282687032) (lf 1007727) (lf 1007727))) (node (node (lf 12147957909) (lf 8264952076524132401176) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542169) (lf 122604942458892) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 882782498147827724) (lf 14832853149) (lf 14832853149)) (node (lf 3326245) (lf 1044943972181147718) (lf 3326245) (lf 3326245))) (node (node (lf 88521223348365) (lf 14362001448) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 1004400584578973734) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1044916484390387732) (lf 6778560549) (lf 6778560549)) (lf 3178845))) (node (node (node (lf 11074117765) (lf 119857706909736) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 123159127523406) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 121509793800333) (lf 107758515519556) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023639) (lf 1044926379995037734) (lf 2023639) (lf 2023639))) (node (node (lf 13892722831) (lf 98965710602256) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 981902372551442496) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 7248535640) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445859000902036996286) (lf 7305793462074738245692) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429905047) (lf 1008892084880736284) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 882810540257738772) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 76971720179724) (lf 778331) (lf 778331)) (node (lf 3277113) (lf 127550328864848) (lf 3277113) (lf 3277113))) (node (node (lf 270363) (lf 1008906378532012072) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 122606687518758) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 7305712384087305895972) (lf 16577781927) (lf 16577781927)) (lf 3260771))) (node (node (node (lf 10268844167) (lf 14362894422) (lf 10268844167) (lf 10268844167)) (node (lf 10994736881380318601250) (lf 9297969756748374245422) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998018190) (lf 1004413780866187334) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615707) (lf 828760193877082162) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187981) (lf 9298086833846011674640) (lf 1187981) (lf 1187981)) (node (lf 99517816152213) (lf 8855401038958056620110) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439131) (lf 6051198665889813790732) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 103361878294588) (lf 3227907) (lf 3227907))) (node (node (lf 3959660571) (lf 6862999529118679597084) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 122605479559188) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 738671709997269012) (lf 140752589668512) (lf 140752589668512)) (lf 3547567)) (node (node (lf 1564823) (lf 1135026961187029032) (lf 1564823) (lf 1564823)) (node (lf 7047159877) (lf 1004403883919212594) (lf 7047159877) (lf 7047159877)) (node (lf 1126030764498567338) (lf 8117414159328276348964) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 13087473688) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 138550545711156) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 1004411580903374904) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 90165859713060) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 138549404860480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1135006070465888308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 122609103437898) (lf 62128917192721) (lf 62128917192721)) (node (lf 114852675792889672658288700) (lf 97864320385074) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83417800140907063963435012) (lf 102264782405656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 1004400582834143244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 8117396131735627300876) (lf 53332555702301) (lf 53332555702301)) (node (lf 3375389) (lf 945863681135755332) (lf 3375389) (lf 3375389))) (node (node (lf 85835946946058649289785356) (lf 8855419025868775440412) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 1004418176631062564) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 8117414150532183326740) (lf 1990819) (lf 1990819)) (lf 3227987))) (node (node (node (lf 7158066364012550996100) (lf 837759151358033948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125356406513826) (lf 14362001472) (lf 125356406513826) (lf 125356406513826)) (node (lf 59928820162629) (lf 105015977639996) (lf 59928820162629) (lf 59928820162629)) (node (lf 16309182643) (lf 7231952430489609371686) (lf 16309182643) (lf 16309182643))) (node (node (lf 918813498284261508) (lf 1008926174237950042) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061900174174208146) (lf 918834384642506806) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832787605) (lf 122609640079442) (lf 14832787605) (lf 14832787605)) (node (lf 2105583) (lf 101160975990840) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 918817891968090136) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 105012756643852) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 8560172032700990390284) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 111056580640842) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682637) (lf 16912449576) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 882810541465698342) (lf 1614019) (lf 1614019)) (node (lf 127558718357668) (lf 81371645804564) (lf 127558718357668) (lf 127558718357668)) (lf 3293533))) (node (node (node (lf 13221798021) (lf 11677491246) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 131955757547606) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 107764958036036) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 91266713583654) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 123154966773776) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 8043708269816829296716) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 14966227032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658067521) (lf 7453376421863937851452) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330573028832560988180) (lf 100066027552796) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001394393243) (lf 81370236452884) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 76973599227916) (lf 1827035) (lf 1827035)) (node (lf 3473723) (lf 120953527566416) (lf 3473723) (lf 3473723))) (node (node (lf 778267) (lf 123151745286184) (lf 778267) (lf 778267)) (node (lf 963883583311200390) (lf 882810541734133802) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145191) (lf 801730901410463780) (lf 16175145191) (lf 16175145191)) (lf 3244397))) (node (node (node (lf 9664774276) (lf 16107462768) (lf 9664774276) (lf 9664774276)) (node (lf 129205167055019) (lf 7600878312461798129716) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434573) (lf 108864469663814) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980599019) (lf 846774594265645106) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 9298122862643030704144) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 9298140911126400680014) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410684874907) (lf 7748299120674179547148) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 1044938474891575356) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 8264952078723155656732) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 1004396186398179364) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 765693308298412052) (lf 942187) (lf 942187)) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 98967723868206) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 882803389875388466) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408012) (lf 882795692287361060) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 918841536568459288) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 113261912113206) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 105015709204536) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 90167738761252) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797105876965343236) (lf 1008918477656555596) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16107552912) (lf 8265060178308352278580) (lf 16107552912) (lf 16107552912)) (node (lf 12470404365078690807826) (lf 6376063056) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754468946140) (lf 846777890921480248) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10182836931263069331460) (lf 117657945423896) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515577) (lf 882810539720867852) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406604316) (lf 7305757406889440149516) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3359007) (lf 990899677409542212) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663780156267462668) (lf 9298239962830412316700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 990896932388569124) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 7453376399873705295892) (lf 7852597349) (lf 7852597349)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 981891931620196380) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 16912449600) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 105015977869372) (lf 59928820162573) (lf 59928820162573)) (node (lf 1675407238955417652) (lf 7305757421183091310630) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 9298167921729048674362) (lf 31339638579237) (lf 31339638579237)) (node (lf 14765670548) (lf 115456506323026) (lf 14765670548) (lf 14765670548)) (node (lf 2056431) (lf 101162855039032) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 8855355973274968883224) (lf 10268893331) (lf 10268893331)) (node (lf 101717040857240) (lf 1004392886789505044) (lf 101717040857240) (lf 101717040857240)) (node (lf 139103322218653) (lf 891789697939456012) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408175) (lf 111058459689034) (lf 3408175) (lf 3408175))) (node (node (lf 121508719730837) (lf 918833285130780712) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 945860936248999974) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 7231871364596804927524) (lf 6912794663) (lf 6912794663)) (lf 3408225))) (node (node (node (lf 1237127) (lf 12214362166) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 138553095848026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465414) (lf 1044942878508122180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886969) (lf 882798990822244394) (lf 17248886969) (lf 17248886969))) (node (node (lf 1225023080250851340) (lf 7600977371862391160848) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325524299813) (lf 8855401037858544992332) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288921) (lf 120959097798748) (lf 6510288921) (lf 6510288921)) (node (lf 2105597) (lf 909830484191166524) (lf 2105597) (lf 2105597))) (node (node (lf 101715094462613) (lf 113260167282716) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010609527555859234970) (lf 105013293285396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555800657) (lf 990868891083964428) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277117) (lf 7785513040) (lf 3277117) (lf 3277117))) (node (node (lf 1319055) (lf 1135019264605519912) (lf 1319055) (lf 1319055)) (node (lf 5436399685) (lf 105014769614890) (lf 5436399685) (lf 5436399685)) (node (lf 7315742795) (lf 828752496758816804) (lf 7315742795) (lf 7315742795)) (lf 3285391))) (node (node (node (lf 1138699) (lf 918833285130903604) (lf 1138699) (lf 1138699)) (node (lf 1053937981793255562) (lf 837768491032854580) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192783) (lf 1044943972181205062) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315707) (lf 882803389405626418) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 9298140915524447191126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8191345281055680184474) (lf 7231862344203410636812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260685) (lf 8560181070686570725444) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 8264979100320919928860) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 860290893927120932) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925349) (lf 801722102901522452) (lf 1925349) (lf 1925349)) (lf 3457353)) (node (node (lf 6509830173) (lf 113261375242286) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 105015306485810) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 882795694703280164) (lf 7584211023) (lf 7584211023)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 981891931351760920) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 138550679928886) (lf 1466531) (lf 1466531)) (node (lf 44535388921869) (lf 122607895478328) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986913395) (lf 90167738826788) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321394720907) (lf 963883583041880142) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284424723) (lf 8855364995867386429492) (lf 32439284424723) (lf 32439284424723)) (node (lf 14698602707) (lf 127550328922192) (lf 14698602707) (lf 14698602707)) (node (lf 139104999932092) (lf 882806687403638840) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10537312403) (lf 138548666662936) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558569) (lf 76972189941772) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977997) (lf 846753701665669132) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178789) (lf 108857557385286) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230805) (lf 12482723880) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 105014367256612) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 909808493958610964) (lf 7315693637) (lf 7315693637)) (lf 3359067))) (node (node (node (lf 1220741) (lf 1335336) (lf 1220741) (lf 1220741)) (node (lf 30239724199943) (lf 123158993305676) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468941) (lf 909834889686761540) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023543) (lf 882796791798988838) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 927820693310341136) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 1008918473160097856) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587207) (lf 122610311200856) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023647) (lf 101162318233656) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 810733698323644444) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 1004400583371014164) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053652125) (lf 7748542315054057996300) (lf 139103053652125) (lf 139103053652125)) (node (lf 3277107) (lf 111058459754570) (lf 3277107) (lf 3277107))) (node (node (lf 8117414157133615939732) (lf 1008905279020367912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15369543813) (lf 1044940128051331110) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 7305676355290286866468) (lf 15638257831) (lf 15638257831)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 13691543628) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 6862999539014284247086) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813078204559) (lf 122608700719172) (lf 113813078204559) (lf 113813078204559)) (node (lf 16510681272) (lf 6936804531906789441586) (lf 16510681272) (lf 16510681272))) (node (node (lf 9731956877) (lf 8855355968876922372112) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 8855446073854818779212) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961242) (lf 127551134302303) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105569) (lf 103359999246396) (lf 2105569) (lf 2105569))) (node (node (lf 12416393365) (lf 131951865233436) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 1044916484390510612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668572) (lf 6936714443421567451156) (lf 140752589668572) (lf 140752589668572)) (lf 3440961)) (node (node (lf 1269903) (lf 1135020364117164072) (lf 1269903) (lf 1269903)) (node (lf 7047094343) (lf 990896932791222314) (lf 7047094343) (lf 7047094343)) (node (lf 16040943787) (lf 7305757420083579682852) (lf 16040943787) (lf 16040943787)) (lf 3506545))) (node (node (node (lf 9597722763) (lf 1135014320561684532) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 8264979113515059462196) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 111057050402890) (lf 7583965261) (lf 7583965261)) (node (lf 9298289549712696230074) (lf 891810590539431986) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 10200875032) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 9298239996915272777818) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 738667311950757900) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 909834882774548548) (lf 3457297) (lf 3457297))) (node (node (lf 8043618171440365453450) (lf 8043699236229295472668) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 1004410480049553444) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925351) (lf 6936804515414115024916) (lf 1925351) (lf 1925351)) (lf 3359055)) (node (node (lf 4362346513) (lf 100067638165556) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 105015306715186) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194343) (lf 891802892078989348) (lf 16175194343) (lf 16175194343)) (lf 878285499884830736))))) (node (node (node (node (node (lf 155653) (lf 1008895936393117712) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 117659824472116) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 882810542673657912) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 7748542328248197529636) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 102265520652346) (lf 11476885643) (lf 11476885643)) (node (lf 11745452175) (lf 981883680853590068) (lf 11745452175) (lf 11745452175)) (node (lf 7584096337) (lf 122609103208522) (lf 7584096337) (lf 7584096337)) (node (lf 68727329366077) (lf 945853786067976242) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7748434236364146507923) (lf 1134990677302902808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 860268902083624972) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 7231952416195958210572) (lf 51133398229021) (lf 51133398229021)) (node (lf 3424537) (lf 1044942872669454404) (lf 3424537) (lf 3424537))) (node (node (lf 51129237020685) (lf 8043744272225569259548) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429913244) (lf 105014366961700) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925315) (lf 828743703081713684) (lf 1925315) (lf 1925315)) (lf 3211601))) (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 138550948364346) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458688525) (lf 909832140706365500) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880243) (lf 6936777503711955402790) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479093893) (lf 1008923977362178134) (lf 112710479093893) (lf 112710479093893)) (node (lf 6863008549520194945170) (lf 9298140896832749518900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605361377491) (lf 14966227024) (lf 133605361377491) (lf 133605361377491)) (node (lf 115457138689183988937637950) (lf 891813886658396216) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537312389) (lf 819738699360550936) (lf 10537312389) (lf 10537312389)) (node (lf 31339638497305) (lf 990896930777956364) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766861) (lf 7748515293456293724172) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162407) (lf 108858899628102) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638229) (lf 14630469672) (lf 103914654638229) (lf 103914654638229)) (node (lf 581699) (lf 860288695038050342) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 81371108868116) (lf 15638241477) (lf 15638241477)) (lf 3195229))) (node (node (node (lf 13221601413) (lf 123156241842216) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 131955220676686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 122608700489796) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023607) (lf 91266713518118) (lf 2023607) (lf 2023607))) (node (node (lf 11745222795) (lf 9664200720) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 1080987063388209216) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 14966161496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105473) (lf 882808886426894396) (lf 2105473) (lf 2105473))) (node (node (lf 7896026202252887867526) (lf 1134992876326158364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399648923) (lf 882786897200971796) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 990868890010124300) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 7248478288) (lf 3359035) (lf 3359035))) (node (node (lf 270359) (lf 1008908577555300392) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 1004400584847409194) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 801730898994544676) (lf 15503777959) (lf 15503777959)) (lf 3309923))) (node (node (node (lf 10268844165) (lf 14631067738) (lf 10268844165) (lf 10268844165)) (node (lf 10994736874783047434250) (lf 6863008549512073887796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 108858027147334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615675) (lf 828760195756130354) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 8043744265628499492880) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 9298122896727891165262) (lf 103916265447589) (lf 103916265447589)) (node (lf 138003542139083) (lf 6567707499954620760076) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 1044938474623008828) (lf 3252619) (lf 3252619))) (node (node (lf 6107144219) (lf 810733699129049116) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 860278799299035172) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 738671710534139924) (lf 876645) (lf 876645)) (lf 3178821)) (node (node (lf 1826967) (lf 1080987063388209192) (lf 1826967) (lf 1826967)) (node (lf 7047159889) (lf 860290894866645042) (lf 7047159889) (lf 7047159889)) (node (lf 68727060930637) (lf 8560136017098110894116) (lf 68727060930637) (lf 68727060930637)) (lf 3309941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297595049787416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 102266795671606) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 1004413779926663224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722695761) (lf 990882084149657636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 963882483530252364) (lf 1155085) (lf 1155085)) (node (lf 16174669969) (lf 7600977391653600460852) (lf 16174669969) (lf 16174669969)) (node (lf 101553901350691461298487312) (lf 115455096930384) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 114852675792889672121417788) (lf 7231970454783723536440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182836931263069331474) (lf 10201071640) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9076653869361651925142) (lf 860288693293219852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 828739304498331660) (lf 68725987057693) (lf 68725987057693)) (node (lf 3391773) (lf 1044942872669519940) (lf 3391773) (lf 3391773))) (node (node (lf 85837127537679366701088780) (lf 9298140883638609985564) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 105014367027236) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 846758101591228436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277139))) (node (node (node (lf 1409392645) (lf 89620667170844) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 14630469696) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 122608163684412) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126035163082014898) (lf 828753596270444582) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 918820095555379338) (lf 1008926176385433690) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8929061901273685835922) (lf 8265060179407863906358) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 1044950575089516626) (lf 14161584277) (lf 14161584277)) (node (lf 2105567) (lf 990893079265935416) (lf 2105567) (lf 2105567))) (node (node (lf 3691192343) (lf 1008889885857677336) (lf 3691192343) (lf 3691192343)) (node (lf 12416639157) (lf 76973599350796) (lf 12416639157) (lf 12416639157)) (node (lf 16980386013) (lf 882782500026875916) (lf 16980386013) (lf 16980386013)) (node (lf 3244331) (lf 990902974870585418) (lf 3244331) (lf 3244331))) (node (node (lf 121508719763613) (lf 1008901980485435432) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 1004410480183771174) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1044916485195890708) (lf 1892455) (lf 1892455)) (lf 3342685))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652258) (lf 138552827412566) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960037978252) (lf 107758515585092) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781943) (lf 801734199945347114) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 131951059927056) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 8265069198701746569292) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288983) (lf 1044956066809110620) (lf 6510288983) (lf 6510288983)) (node (lf 8657969249) (lf 891816085681651772) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330573028833030774806) (lf 102265050841116) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 102816351084699) (lf 122605479264276) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 945832894810177548) (lf 1827031) (lf 1827031)) (node (lf 3506491) (lf 120954064437328) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614215221262) (lf 138546787123240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 882798991828877354) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145189) (lf 6936804524210208047140) (lf 16175145189) (lf 16175145189)) (lf 3260781))) (node (node (node (lf 10201645188) (lf 16912769148) (lf 10201645188) (lf 10201645188)) (node (lf 129205167022219) (lf 8043600170231632674868) (lf 129205167022219) (lf 129205167022219)) (node (lf 6510223439) (lf 108858027212870) (lf 6510223439) (lf 6510223439)) (node (lf 16980599003) (lf 7305793456577180106802) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 8855419019271705673744) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163571364) (lf 9298167932724164952142) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 138003407855771) (lf 666609718449569804) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 7453376426261984362564) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 8855247889082935050268) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 860285396368900132) (lf 68723839311925) (lf 68723839311925)) (node (lf 942115) (lf 6789203541226405904404) (lf 942115) (lf 942115)) (lf 3342661)) (node (node (lf 2214830105) (lf 100067235512366) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 1004410480989077554) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788191944845590604) (lf 882795692824231972) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 927848735823216664) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 117659958689846) (lf 1351843) (lf 1351843)) (node (lf 44535388921925) (lf 122607895248952) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248952553) (lf 945846087607533604) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887797112474236461066) (lf 1008918479804039244) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1966224) (lf 9298077846437966217268) (lf 1966224) (lf 1966224)) (node (lf 12470512451469747699730) (lf 14965997648) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754468946108) (lf 846777892263657528) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 86321931657363) (lf 119856968712216) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558581) (lf 882782499154460684) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492374438441861148) (lf 7453331359479384997900) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3440927) (lf 1044942872938086468) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736230924) (lf 11677319208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 1044925280483532836) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 891794095449096212) (lf 7047258181) (lf 7047258181)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 1008913529384468508) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 113263388508236) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 122608163913788) (lf 59929625468997) (lf 59929625468997)) (node (lf 1675403390463279156) (lf 846767994779959334) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 3154255887) (lf 7895909104260166680592) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 927853678659469376) (lf 31339638579221) (lf 31339638579221)) (node (lf 14094467220) (lf 122609640308818) (lf 14094467220) (lf 14094467220)) (node (lf 2056415) (lf 945857082723811384) (lf 2056415) (lf 2056415))) (node (node (lf 10268893319) (lf 8265069170114444247064) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 860278798225293332) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 891789699281633292) (lf 16980353229) (lf 16980353229)) (node (lf 3457327) (lf 945866979670638666) (lf 3457327) (lf 3457327))) (node (node (lf 121508719730829) (lf 927840484519739432) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940561512599404548) (lf 105014501244966) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 7305658340891777351716) (lf 16040927463) (lf 16040927463)) (lf 3440993))) (node (node (node (lf 1368199) (lf 12483584058) (lf 1368199) (lf 1368199)) (node (lf 31338833174565) (lf 131956428636256) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 1044942872669577284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17181884648) (lf 7453376411968333201450) (lf 17181884648) (lf 17181884648))) (node (node (lf 10035389081661512728588) (lf 7896125277042280857616) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 8265123241897275113548) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 120954064461916) (lf 1794139) (lf 1794139)) (node (lf 17249050865) (lf 7748542341442337062972) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416393367) (lf 117658213859356) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 81370236518420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 1044912086612508684) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 115455969394770) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 963883575726948392) (lf 1564833) (lf 1564833)) (node (lf 5973270597) (lf 93464864358442) (lf 5973270597) (lf 5973270597)) (node (lf 7315742763) (lf 828752497295687716) (lf 7315742763) (lf 7315742763)) (lf 3375473))) (node (node (node (lf 2885787659) (lf 963877534721294388) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 7527109350565335220276) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 122608834936902) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250203) (lf 882803391284674610) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 6862891440528599253016) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163456660) (lf 8855446079352376918102) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9224371956933029675162) (lf 7305649320498383061004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 891820485607211076) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 9297996768450533867548) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665309) (lf 1004406082002976804) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990885) (lf 801722103438393364) (lf 1990885) (lf 1990885)) (lf 3162443)) (node (node (lf 2214797329) (lf 117659421818926) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 97862910869554) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 7453376408669798318116) (lf 7584210991) (lf 7584210991)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 1008895936929988632) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 12482773050) (lf 1351717) (lf 1351717)) (node (lf 51132458688581) (lf 882810542942093372) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679251) (lf 990882085760368676) (lf 7852679251) (lf 7852679251))) (node (node (lf 112709673787531) (lf 1008919577168183374) (lf 112709673787531) (lf 112709673787531)) (node (lf 63225878470707) (lf 9298086853637220974644) (lf 63225878470707) (lf 63225878470707)) (node (lf 16309215443) (lf 7248535632) (lf 16309215443) (lf 16309215443)) (node (lf 140754468700348) (lf 882806687940509752) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 99516339658901) (lf 6715425574329711493144) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 122604942393356) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 8560136003903971360780) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227941) (lf 990900775847329862) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186381) (lf 524328) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 122606553301028) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 7748542319452104507412) (lf 7315693605) (lf 7315693605)) (lf 3391835))) (node (node (node (lf 1351813) (lf 548904) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 131955086458956) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 909834883244310596) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986667575) (lf 882796792335859750) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 1008885487810969616) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299827) (lf 1080976068271767616) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215052822) (lf 127556167467096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023615) (lf 101162855104568) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 85766202261532) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 1004403881905946644) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811278492) (lf 909804096448970764) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3359031) (lf 115454627168336) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615939724) (lf 100059853537320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026932878448541828) (lf 105014501408806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 765702101975515172) (lf 16040911047) (lf 16040911047)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 13691805772) (lf 11208417415) (lf 11208417415)) (node (lf 1333122668064743462) (lf 810743594733699118) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1071978770998051014) (lf 107764958265412) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753999036600) (lf 7305739413381651562546) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 9731956877) (lf 7896134284241535614992) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 9298167931624653324364) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 12818743404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248952545) (lf 990895278289190972) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416458905) (lf 138548935098396) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 105013293449236) (lf 1548349) (lf 1548349)) (node (lf 123709958095008) (lf 7305649324896429572116) (lf 123709958095008) (lf 123709958095008)) (lf 3473729)) (node (node (lf 1564827) (lf 1008923970718318632) (lf 1564827) (lf 1564827)) (node (lf 7047159879) (lf 105014769844266) (lf 7047159879) (lf 7047159879)) (node (lf 16846250187) (lf 7453331372673524531236) (lf 16846250187) (lf 16846250187)) (lf 3539313))) (node (node (node (lf 10403029131) (lf 878304194132918326) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 9297996781644673400884) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 122609103142986) (lf 5436448785) (lf 5436448785)) (node (lf 2072701) (lf 7748542335944778924082) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 810731499300388888) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 9298240000213807661152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 747674509326467084) (lf 53332555817037) (lf 53332555817037)) (node (lf 3490065) (lf 909834884116725828) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 8265060165114212745244) (lf 1286173) (lf 1286173)) (node (lf 103916332548252) (lf 891817740586237988) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990887) (lf 7231952420594004721684) (lf 1990887) (lf 1990887)) (lf 3408207)) (node (node (lf 6509830161) (lf 102266661453876) (lf 6509830161) (lf 6509830161)) (node (lf 113813212455051) (lf 122607492759602) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194319) (lf 8117459195324550135844) (lf 16175194319) (lf 16175194319)) (lf 10939924496))))) (node (node (node (node (node (lf 286725) (lf 878287699444989976) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 123157382692916) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768011) (lf 882806688410271800) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 909817290588504100) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 963877535123947578) (lf 13624369291) (lf 13624369291)) (node (lf 16040452267) (lf 1008905279020466228) (lf 16040452267) (lf 16040452267)) (node (lf 6510223377) (lf 122609103372362) (lf 6510223377) (lf 6510223377)) (node (lf 68727329235005) (lf 97864320221234) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 860277698176778252) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 828739302619283468) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490073) (lf 107759387934788) (lf 3490073) (lf 3490073))) (node (node (lf 51131384569877) (lf 9298122869240100470812) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150149788) (lf 90166329475108) (lf 138551150149788) (lf 138551150149788)) (node (lf 1925283) (lf 846758099175309332) (lf 1925283) (lf 1925283)) (lf 3260753))) (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 13690830912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 105015977574460) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 801731998506172454) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 1080981571400237142) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273753084066) (lf 8855446060660679245876) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 115461539430482) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105595) (lf 891813887195267128) (lf 2105595) (lf 2105595))) (node (node (lf 12147990677) (lf 7527091320773662916632) (lf 12147990677) (lf 12147990677)) (node (lf 35737953443865) (lf 105012756578316) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733389981) (lf 882782498684698636) (lf 121510733389981) (lf 121510733389981)) (node (lf 3424553) (lf 108859436662854) (lf 3424553) (lf 3424553))) (node (node (lf 121506840682645) (lf 15033172008) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 1004403883113906214) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 81371645739028) (lf 15638241445) (lf 15638241445)) (lf 3244381))) (node (node (node (lf 11074183301) (lf 138549404860456) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 138552290541646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713499443340) (lf 945863686705791044) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880279) (lf 91267250389030) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 112159850332176) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 1135030259721961536) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 12818743384) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658067569) (lf 7748515319844572790844) (lf 8658067569) (lf 8658067569))) (node (node (lf 1253401) (lf 95667980976156) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 1004411578487455764) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 1044912086343876620) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 7785349200) (lf 3391803) (lf 3391803))) (node (node (lf 270351) (lf 112155286831144) (lf 270351) (lf 270351)) (node (lf 127007486173319) (lf 1004403883382341674) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 7748434241857140441124) (lf 1908841) (lf 1908841)) (lf 3342691))) (node (node (node (lf 83572548485252) (lf 15033720928) (lf 83572548485252) (lf 83572548485252)) (node (lf 10994736881380117200906) (lf 819754092523339828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465229) (lf 122608834707526) (lf 5436465229) (lf 5436465229)) (node (lf 8255135803) (lf 846774591849726002) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319057) (lf 8265105194513416765456) (lf 1319057) (lf 1319057)) (node (lf 103916265447573) (lf 8265123242996786741326) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733373595) (lf 7305577262904345001996) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 103361878360124) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 7600869292068403839004) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860085) (lf 1004393987374891044) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 747678907372978196) (lf 942181) (lf 942181)) (lf 3227973)) (node (node (lf 1564815) (lf 1135030259721961512) (lf 1564815) (lf 1564815)) (node (lf 1477237858288320580) (lf 1004406082942500914) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 13429788193594314408036) (lf 846766897684250660) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342709)))) (node (node (node (node (lf 1106053) (lf 878300893584719896) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 12214337590) (lf 319523) (lf 319523)) (node (lf 8634058123378647646346) (lf 105015709139000) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242064) (lf 1044925280483409956) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 42333143965709) (lf 981896879892283468) (lf 42333143965709) (lf 42333143965709)) (node (lf 1425552) (lf 7896125296833490157620) (lf 1425552) (lf 1425552)) (node (lf 1728595) (lf 122609640030288) (lf 1728595) (lf 1728595)) (node (lf 139105067049149) (lf 7305757431078695960632) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182836929063844724740) (lf 112160387203096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 1004403881369075724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718491165) (lf 828739305035202572) (lf 68725718491165) (lf 68725718491165)) (node (lf 3490077) (lf 107759388000324) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280084) (lf 8855446047466539712540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 90166329540644) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 882786896194338836) (lf 1876069) (lf 1876069)) (lf 3293523))) (node (node (node (lf 2483134469) (lf 918841536836894748) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 15033172032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59929625501773) (lf 990896933999181884) (lf 59929625501773) (lf 59929625501773)) (node (lf 1675407238955417700) (lf 828753596807315494) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 918820095354028164) (lf 1135026965952036954) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 1008908577555349562) (lf 1482805) (lf 1482805)) (node (lf 14832672917) (lf 1044950569250971730) (lf 14832672917) (lf 14832672917)) (node (lf 2105535) (lf 1044936275599687736) (lf 2105535) (lf 2105535))) (node (node (lf 5838675991) (lf 7600977376260437671960) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 122604942688268) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 7453376395475658784780) (lf 15101304989) (lf 15101304989)) (node (lf 3326251) (lf 1044946171204337738) (lf 3326251) (lf 3326251))) (node (node (lf 103914386137229) (lf 819754091852234792) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 909832139229970470) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 81371645968404) (lf 7047274567) (lf 7047274567)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583015338118) (lf 123159932829786) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 122608700555332) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 6936804527508742930474) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 138548129792016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 8043744298613848326220) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 120959097733212) (lf 53332287348761) (lf 53332287348761)) (node (lf 8657969217) (lf 891816086218522684) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330573028833030774804) (lf 10469507100) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 138001260109979) (lf 945860935041040404) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 76973062422540) (lf 1827023) (lf 1827023)) (node (lf 3178813) (lf 127550597431376) (lf 3178813) (lf 3178813))) (node (node (lf 1319067) (lf 981896874993221672) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 1004410480452206634) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582820) (lf 7231952429390097743908) (lf 131957033582820) (lf 131957033582820)) (lf 3309933))) (node (node (node (lf 10201727110) (lf 963877534318641198) (lf 10201727110) (lf 10201727110)) (node (lf 837765199679471754) (lf 8855256909476329340980) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965263) (lf 122608834773062) (lf 7583965263) (lf 7583965263)) (node (lf 16980598971) (lf 882803388868755506) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 8855446040869469945872) (lf 3422740499) (lf 3422740499)) (node (lf 846777897163571348) (lf 9298239990318203011150) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 138003407790235) (lf 6567779557548658819084) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178765) (lf 891820483728162884) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 9297969746852769595420) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 1004400584444756004) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 6936777493816350752788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375433)) (node (node (lf 2214830097) (lf 102266258800686) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 1004411580500721714) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314358860) (lf 8560172045895129923620) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 963859940656201752) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 123157516910646) (lf 1368227) (lf 1368227)) (node (lf 51132727140427) (lf 101162318291000) (lf 51132727140427) (lf 51132727140427)) (node (lf 140753663541480) (lf 1044925280483475492) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887797112474035109892) (lf 1080976071694614604) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 8043708256622689763380) (lf 1466419) (lf 1466419)) (node (lf 12470512453668770955282) (lf 120952655151184) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153060609606779068) (lf 846777892800528440) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 99516071190675) (lf 123155503644696) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 1004411577950584844) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839492374438441746460) (lf 846753701128798220) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3490079) (lf 107759925035076) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 12080021544) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 105014367191076) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 891794097328144404) (lf 7047258149) (lf 7047258149)) (lf 3473751))) (node (node (node (lf 4630814725) (lf 1134996726765027356) (lf 4630814725) (lf 4630814725)) (node (lf 25841275035655) (lf 117661435084876) (lf 25841275035655) (lf 25841275035655)) (node (lf 51132458639373) (lf 891820484734795844) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936101522781798452) (lf 846767995316830246) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301739535) (lf 9664004112) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 963882476215304256) (lf 64325255864371) (lf 64325255864371)) (node (lf 120960373522580) (lf 120959097602136) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056383) (lf 990893079266000952) (lf 2056383) (lf 2056383))) (node (node (lf 12282175639) (lf 9298122867041077215256) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 860280997248581652) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832738461) (lf 891789699818504204) (lf 14832738461) (lf 14832738461)) (node (lf 3506479) (lf 945866980207509578) (lf 3506479) (lf 3506479))) (node (node (lf 6936696433977169445004) (lf 963869282075574312) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15369609413) (lf 122606687289382) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 747687703466000420) (lf 16577798375) (lf 16577798375)) (lf 3473761))) (node (node (node (lf 1630343) (lf 1335360) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 138553498501216) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 107764958199876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753999036600) (lf 7748542331546732412970) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1225023081257508878) (lf 8043699229632225706000) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 64324987297813) (lf 8855419052257054507084) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 127550597431391) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050849) (lf 909830484728037436) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805780629) (lf 119857237147676) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 122605479329812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 6567779561946705330196) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375425) (lf 7785513048) (lf 3375425) (lf 3375425))) (node (node (lf 1826977) (lf 1008919572671741992) (lf 1826977) (lf 1826977)) (node (lf 7047012421) (lf 105014769680426) (lf 7047012421) (lf 7047012421)) (node (lf 7181262891) (lf 828752498637864996) (lf 7181262891) (lf 7181262891)) (lf 3457393))) (node (node (node (lf 5033271307) (lf 1008913530995081268) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 7600896326860307644468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434513) (lf 108859436556358) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250171) (lf 7453376416366379712562) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 702645109048705048) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9298167937122211463254) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 738667310071709708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 909834882237677636) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 1008892084880932892) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021045) (lf 882810541331480612) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876163) (lf 801722104780570644) (lf 1876163) (lf 1876163)) (lf 3195211)) (node (node (lf 4362346521) (lf 123156980039726) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 105015306551346) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 891802891542118436) (lf 7449731119) (lf 7449731119)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 1080971123154092056) (lf 1597575) (lf 1597575)) (node (lf 10773132748219717271556) (lf 112162668904506) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928551710789) (lf 882808887433527356) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 6936741474914936373286) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093899) (lf 1008919579315667022) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 8043744285419708792884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 14966161488) (lf 14430134419) (lf 14430134419)) (node (lf 1056879) (lf 8117450199120411656248) (lf 1056879) (lf 1056879))) (node (node (lf 10537345173) (lf 810731500105793560) (lf 10537345173) (lf 10537345173)) (node (lf 31339772715033) (lf 945860934504169484) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853197) (lf 7305793435686459179020) (lf 14832853197) (lf 14832853197)) (node (lf 3260709) (lf 1044943972181082182) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230797) (lf 13690830888) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 860280998456541222) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 945837291111841812) (lf 7852564549) (lf 7852564549)) (lf 3490139))) (node (node (node (lf 1613957) (lf 10939269160) (lf 1613957) (lf 1613957)) (node (lf 56628003266567) (lf 138552156323916) (lf 56628003266567) (lf 56628003266567)) (node (lf 112713566560397) (lf 1004413780731969604) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023667) (lf 8560172046994641551398) (lf 2023667) (lf 2023667))) (node (node (lf 9731956871) (lf 1080943082922639376) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 1008919572671742016) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 127550328922200) (lf 135804116164807) (lf 135804116164807)) (node (lf 1958111) (lf 990893080876646456) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 927827290380107804) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 860290892853379092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 909804097791148044) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 115455969345616) (lf 3424567) (lf 3424567))) (node (node (lf 8117414155484147122316) (lf 918834384642424872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 122606687453222) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 6789203550022498926628) (lf 16040911015) (lf 16040911015)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 8043591159733843034158) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 107759924928580) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17181769912) (lf 828760193340211250) (lf 17181769912) (lf 17181769912))) (node (node (lf 1187983) (lf 8043708236831480463376) (lf 1187983) (lf 1187983)) (node (lf 103915996995749) (lf 9298239989218691383372) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510733439179) (lf 7785513055) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 1044938474622943292) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 6641611578635998052380) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026805) (lf 105013293514772) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 738671708118220820) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506497)) (node (node (lf 1826971) (lf 1135024762163740712) (lf 1826971) (lf 1826971)) (node (lf 5973352517) (lf 105014769909802) (lf 5973352517) (lf 5973352517)) (node (lf 16846250155) (lf 846766895268331556) (lf 16846250155) (lf 16846250155)) (lf 3178869))) (node (node (node (lf 11476770955) (lf 963877534855512118) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 918833285130879028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192781) (lf 1004418179181199434) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727732084845) (lf 97862441107506) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013756563) (lf 918817891967893528) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 107764958093380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 7305712370893166362636) (lf 68725987057755) (lf 68725987057755)) (node (lf 3522833) (lf 945863679390908484) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 9298077833243826683932) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198964) (lf 1004411579561197604) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892547) (lf 828743700665794580) (lf 1892547) (lf 1892547)) (lf 3440975)) (node (node (lf 6510092321) (lf 12080119860) (lf 6510092321) (lf 6510092321)) (node (lf 129207314784459) (lf 105015306780722) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194287) (lf 891802893421166628) (lf 16175194287) (lf 16175194287)) (lf 927831143100301328))))) (node (node (node (node (node (lf 548871) (lf 10939990040) (lf 548871) (lf 548871)) (node (lf 15100813465) (lf 131953475846196) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478226456770) (lf 1004410481391730744) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 945846087204864036) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 1135009371618508858) (lf 13624500363) (lf 13624500363)) (node (lf 11745419407) (lf 1080962874132135988) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 111058459811914) (lf 7583965201) (lf 7583965201)) (node (lf 68726792364093) (lf 1044932977870307378) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 860278797688422412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 828739303156154380) (lf 68725987057741) (lf 68725987057741)) (node (lf 3522841) (lf 107759924805700) (lf 3522841) (lf 3522841))) (node (node (lf 51131384569869) (lf 8265123215508996046876) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 945860936114782244) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 846758099712180244) (lf 1990851) (lf 1990851)) (lf 3162451))) (node (node (node (lf 1597587) (lf 878301993364799516) (lf 1597587) (lf 1597587)) (node (lf 98967120789636) (lf 13825065024) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132727140421) (lf 103360469008444) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846315699) (lf 6936804525309719674918) (lf 16846315699) (lf 16846315699))) (node (node (lf 7526974222789667537028) (lf 1135024766928781398) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 9298167918430513791028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832787653) (lf 115455096979538) (lf 14832787653) (lf 14832787653)) (node (lf 2105591) (lf 909828285704781880) (lf 2105591) (lf 2105591))) (node (node (lf 6641530511650192507012) (lf 837753097870065688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511025036863824265240) (lf 122604942622732) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103053766813) (lf 8117450174931155845132) (lf 139103053766813) (lf 139103053766813)) (node (lf 3506473) (lf 945866977925791818) (lf 3506473) (lf 3506473))) (node (node (lf 103914654638221) (lf 16107044904) (lf 103914654638221) (lf 103914654638221)) (node (lf 680003) (lf 860290894061338662) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 81371108933652) (lf 15369543845) (lf 15369543845)) (lf 3277149))) (node (node (node (lf 13221666949) (lf 11678277678) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 123159664394326) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960038027404) (lf 945863680263340100) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880247) (lf 1044926379995103270) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 113259361976336) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 1135039055815114816) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 7785406552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658067553) (lf 8560172059089269456956) (lf 8658067553) (lf 8658067553))) (node (node (lf 48932092846101) (lf 98966515908636) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393259) (lf 105013293219860) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 76973062357004) (lf 1843423) (lf 1843423)) (node (lf 3440955) (lf 1044956066809086032) (lf 3440955) (lf 3440955))) (node (node (lf 221199) (lf 113254932676648) (lf 221199) (lf 221199)) (node (lf 1035945575865442498) (lf 860290894329774122) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161833) (lf 801730900873592868) (lf 7584161833) (lf 7584161833)) (lf 3178861))) (node (node (node (lf 83572548485252) (lf 15033983072) (lf 83572548485252) (lf 83572548485252)) (node (lf 102816082649227) (lf 7527091336166825705524) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412365) (lf 1004418178912763974) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980599027) (lf 8117414167024857743410) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 8855401004873196158992) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 8855419053356566134862) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407855819) (lf 666609716033650700) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 990895279899902012) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 8043591149838238384156) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 860280998322323492) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 6567806583544469602324) (lf 942183) (lf 942183)) (lf 3260741)) (node (node (lf 1826959) (lf 1135039055815114792) (lf 1826959) (lf 1826959)) (node (lf 1477237858288402502) (lf 882810542271004722) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 13429734148749317144652) (lf 7305793448880598712356) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 918823944382414872) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 112162400469046) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 1004418177973239864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 90167201890340) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887580933094851559428) (lf 981896882039767116) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1966254) (lf 8043699249423435006004) (lf 1966254) (lf 1966254)) (node (lf 12470512453668972421186) (lf 12818514000) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141304224522429) (lf 846777890384609336) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182836931262867980292) (lf 113259898847256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 860290892316508172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861196) (lf 7231970430594467725324) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3522845) (lf 107759924871236) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280076) (lf 9298167905236374257692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 122606553071652) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 882786898610257940) (lf 7315726437) (lf 7315726437)) (lf 3342675))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682161262724) (lf 16107044928) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132727140365) (lf 105015977803836) (lf 51132727140365) (lf 51132727140365)) (node (lf 13724936101522781798452) (lf 7231970444888118886438) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918820095555379332) (lf 1080987066810892384) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538930286643) (lf 8855355991966666555450) (lf 33538930286643) (lf 33538930286643)) (node (lf 14765670596) (lf 122609640243282) (lf 14765670596) (lf 14765670596)) (node (lf 2056439) (lf 101162318168120) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 8265060162915189489688) (lf 5838921751) (lf 5838921751)) (node (lf 12416622745) (lf 860277698713649172) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 7748524300655548481548) (lf 139103322218701) (lf 139103322218701)) (node (lf 3359023) (lf 111057922818122) (lf 3359023) (lf 3359023))) (node (node (lf 121506572181645) (lf 98960341893160) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 105014501179430) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 6936723459416915230756) (lf 7047274535) (lf 7047274535)) (lf 3375457))) (node (node (node (lf 1171591) (lf 12215148598) (lf 1171591) (lf 1171591)) (node (lf 1035927981061849222) (lf 131956025983066) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139655) (lf 990899676537126980) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577798329) (lf 828755795830571050) (lf 16577798329) (lf 16577798329))) (node (node (lf 1187857) (lf 7527082309176361648144) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 8265105227498765598796) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401625) (lf 120953527591004) (lf 5973401625) (lf 5973401625)) (node (lf 8657838145) (lf 8560181066288524214332) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893333) (lf 112160655638556) (lf 10268893333) (lf 10268893333)) (node (lf 138001260044443) (lf 1004418175557320724) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843297) (lf 76973599293452) (lf 1843297) (lf 1843297)) (node (lf 3244349) (lf 127551134302288) (lf 3244349) (lf 3244349))) (node (node (lf 1319063) (lf 1008918473160097832) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 1004411579963850794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 7453313358275015016484) (lf 1925227) (lf 1925227)) (lf 3342701))) (node (node (node (lf 10201727108) (lf 878304193998700596) (lf 10201727108) (lf 10201727108)) (node (lf 1053944579064422562) (lf 9297978767246163886132) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436465169) (lf 1004423676470984774) (lf 5436465169) (lf 5436465169)) (node (lf 16846315739) (lf 7748515314347014651954) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 9298167898639304491024) (lf 5570453523) (lf 5570453523)) (node (lf 828761849185206420) (lf 8265123247394833252438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675210) (lf 6789140486433576091660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 891820484265033796) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 837755296893321244) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1004403882979688484) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 7305712375291212873748) (lf 1892581) (lf 1892581)) (lf 3424585)) (node (node (lf 4362346525) (lf 11677466670) (lf 4362346525) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 1004413779524010034) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 882795694166409252) (lf 1957999) (lf 1957999)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 963877532842246168) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 131953610063926) (lf 1400995) (lf 1400995)) (node (lf 59928820162635) (lf 122607895412792) (lf 59928820162635) (lf 59928820162635)) (node (lf 1990771) (lf 90167201955876) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474236461060) (lf 1135019269370642508) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 32439284441139) (lf 8265069185507607035956) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222074355730) (lf 122610311200848) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153060609606779068) (lf 7305793459875714990136) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813337) (lf 105012756348940) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305051) (lf 7748479264659274694668) (lf 15101305051) (lf 15101305051)) (node (lf 3522847) (lf 909835983628353606) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186389) (lf 12214255656) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 122606553235492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 891794097865015316) (lf 7852630117) (lf 7852630117)) (lf 3539287))) (node (node (node (lf 1155205) (lf 1135014318951071772) (lf 1155205) (lf 1155205)) (node (lf 30239321546759) (lf 119860458373196) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551661581) (lf 1004411581708681284) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675407238955302964) (lf 8117414160427787976742) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 3154239499) (lf 810727101253877776) (lf 3154239499) (lf 3154239499)) (node (lf 33538661834789) (lf 981896874993221696) (lf 33538661834789) (lf 33538661834789)) (node (lf 14765555860) (lf 120952655151192) (lf 14765555860) (lf 14765555860)) (node (lf 2023663) (lf 1044936275599753272) (lf 2023663) (lf 2023663))) (node (node (lf 14429659287) (lf 10469310492) (lf 14429659287) (lf 14429659287)) (node (lf 33539064422427) (lf 860285395295158292) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353181) (lf 909804095912099852) (lf 16980353181) (lf 16980353181)) (node (lf 3162419) (lf 111057922883658) (lf 3162419) (lf 3162419))) (node (node (lf 8117288054694580748428) (lf 981883680853491752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758931077) (lf 990896932522786854) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 747687704002871332) (lf 15638257863) (lf 15638257863)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 1597504) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 138554572243056) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717255) (lf 107759388057668) (lf 131405532717255) (lf 131405532717255)) (node (lf 17181884600) (lf 1044928579018293290) (lf 17181884600) (lf 17181884600))) (node (node (lf 1225023081257508876) (lf 8265060158517142978576) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 103916265447603) (lf 9298140910026889052236) (lf 103916265447603) (lf 103916265447603)) (node (lf 104575551798932480008470554) (lf 127556167565416) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105585) (lf 8560199080687033729084) (lf 2105585) (lf 2105585))) (node (node (lf 101715631349909) (lf 123155772080156) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150619963546) (lf 1044940126843371540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471083827036192) (lf 6789140490831622602772) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3408193)) (node (node (lf 1269911) (lf 1080977167783411752) (lf 1269911) (lf 1269911)) (node (lf 5973352519) (lf 122606955724842) (lf 5973352519) (lf 5973352519)) (node (lf 16040943819) (lf 828752499174735908) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 5033517067) (lf 1135006070465912884) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 7896044232040197341236) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 122608835002438) (lf 6510223437) (lf 6510223437)) (node (lf 16846119099) (lf 7748524321546269409330) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 8264843990133075312664) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 9298167939321234718810) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 738667310608580620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 7748542345840383574084) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 1134992876326354972) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 882795693293994020) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 801722105317441556) (lf 1876131) (lf 1876131)) (lf 3244363)) (node (node (lf 6509830169) (lf 138550143057966) (lf 6509830169) (lf 6509830169)) (node (lf 120410416455883) (lf 122607492595762) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 7748524313849688014884) (lf 16175194347) (lf 16175194347)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 1135014318682636312) (lf 1204363) (lf 1204363)) (node (lf 10773348927599102173218) (lf 123157785346106) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 42336231399437) (lf 1004410481660166204) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 7305676356389798494246) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 981902379597906006) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 9298122882434240004148) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16309248211) (lf 12818743376) (lf 16309248211) (lf 16309248211)) (node (lf 1056863) (lf 8560172056890246201400) (lf 1056863) (lf 1056863))) (node (node (lf 10268876933) (lf 7527082313574408159256) (lf 10268876933) (lf 10268876933)) (node (lf 35737953542185) (lf 105012756414476) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353243) (lf 7453367388276404027404) (lf 16980353243) (lf 16980353243)) (node (lf 3309861) (lf 945864780647383110) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730843) (lf 13825065000) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 860285396503117862) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 81369766690836) (lf 7852564517) (lf 7852564517)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 117660831105064) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137479) (lf 117661569302606) (lf 56628540137479) (lf 56628540137479)) (node (lf 121509793849485) (lf 107757508788287) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023655) (lf 990883183661285414) (lf 2023655) (lf 2023655))) (node (node (lf 11745239183) (lf 1134986279256391696) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412517) (lf 1080977167783411776) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 12818677848) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958079) (lf 101162855268408) (lf 1958079) (lf 1958079))) (node (node (lf 14429642887) (lf 981870486713860124) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 1004406080929234964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 945832893065330700) (lf 794719) (lf 794719)) (node (lf 3506487) (lf 115456506216528) (lf 3506487) (lf 3506487))) (node (node (lf 8117414157133615890572) (lf 927841584031383592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5839118407) (lf 105014501474342) (lf 5839118407) (lf 5839118407)) (node (lf 16577781959) (lf 6936777502612443775012) (lf 16577781959) (lf 16577781959)) (lf 3228003))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (node (lf 58827831894059) (lf 8264952088618760306734) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998050958) (lf 122608700784708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056315) (lf 7748461271151486107698) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 8265069165716397735952) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995733) (lf 8265105228598277226574) (lf 103915996995733) (lf 103915996995733)) (node (lf 138003542139091) (lf 14966227052) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 103361341423676) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 6715425576528734748700) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 81371645861908) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 738671708655091732) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522881)) (node (node (lf 1237135) (lf 1008926169741606952) (lf 1237135) (lf 1237135)) (node (lf 7047094341) (lf 122606955954218) (lf 7047094341) (lf 7047094341)) (node (lf 15772246187) (lf 846766895805202468) (lf 15772246187) (lf 15772246187)) (lf 3228021))) (node (node (node (lf 13624254603) (lf 981891933365026870) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 927840484519837748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750395921) (lf 111063492919370) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926889558125) (lf 1044932977064804402) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161240211) (lf 927825091356852248) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 12818571352) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 801717707270930444) (lf 53332555816989) (lf 53332555816989)) (node (lf 3277077) (lf 107758045757508) (lf 3277077) (lf 3277077))) (node (node (lf 33537319477269) (lf 8265069172313467502620) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135011022429913244) (lf 909832139095752740) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892515) (lf 828743701202665492) (lf 1892515) (lf 1892515)) (lf 3457359)) (node (node (lf 10805813401) (lf 112162266251316) (lf 10805813401) (lf 10805813401)) (node (lf 120410282221707) (lf 122607492825138) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943823) (lf 891802893958037540) (lf 16040943823) (lf 16040943823)) (lf 963877532305375248))))))
set_option maxRecDepth 524288 in
private def p23345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a41058071003e005c75d858d0aee15d42b9856f0b5e095473187190dbe1c8c39487bd04ca15b4199800707460e9c1228ea51d660bd41e582ab07f6398475482bf095610c41778870822b3aec2c685770aea15c412181151ba6082c7e48fa71d3600f475c80291f7235fc0188fcb0b5a38b42d782210e321c7436f86e50f7a1f847d08eb50f160e942e8856c8b5b3aec12185770aea04546e98fc91f4e3a6c01e80291f963ee46bf80311d72082c2c685710ade16b47d1824d1c9e09dc2e982250e321c7436f86e50e521f841318fa100ee3ad43c5cea708761e2a7e5c61b0c3a3acc0808e608b5b04546e98fb91afe00c475d82431f92082c2c682230e3a1b943f0871b0dc61f247d38e9b1d7216b42088fa11f963ad27d0c6810c6916b608a8dd31f7235fc0188ebb04863f24105858d04461c6436f87bd0e521c7437285770aea3e9c74d803d00523ae42b78c131f42393c2e98fcd1d4e0e9403b856d04c616b413b8ea504a20f3424e8f949f9b16342ba85710f171e2c2064fa1848615dc2b78fa09f733aec12181151ba63f242bb85751f4e3a6c01e802901ea398430e858d1d723ee47e6821f8416087a7dcc1151ba6090c2bb856f1822304c12a8e2d049a0a1c7dc4fcf841600b41124fcd8e3a1b943f086350d0212b475a4fcb88763aa4753860b0ba2179a7e4c5770aea0b5415f8d7f1cc200e407a80288dff082c1128f97057e1bfc6bf4fc184163e9616882248dff03d47304115848615dc01d8eb90b4e3a6c2c681151a0e10dc01786ff1f7e3e941134fbf87420eca7d2c2ad0b4e3a6c75c84370aee15d401d802901ce3aec2c685710ec61d9436f86e30e6e1f247d282dd1cc2084430e829f066609cc7278fbd8ba6179a7d2ceb91d763a4434185628dff3e9475c4115848615dc2ba803b00523ae42d38e9b0dfe3a447c98fa502293de60ff815c822b3ae475d868301c2158c2d38e9b074200ec75d85770f921b8c3b28f9b044e019408a8d7e8dff090c2bb8575007600a407385a71d360e8475c8ebb1822304c7bc8d7f00663ef40bd81b31d6a10cc7cd87670dca1bfc08782ad044d3ef601d8fc09ef31a6c0d680f101b20292121c577001a3ef475c82431d223efc2d38e9b00663de46bf4fbf9f7a374c0168d071d72090c7df8e908487090c7278fbd00aa3a942d680531c5a0144027804b003200346088c131f963f246e94fcb8ba600041068ebb0b1a15dc2b9825505a2087c38c86df0e461ca439b824504ca001417a833305563982121c0531c5a083475d858d1f96374c12a82d10486087a7e5cfbd00a2013c0068c1118263f262d38e9b005e00cc6838d7f01c202940ca81a103d13f1e1a281e89f7b3ef40298e2d04423a6c02a83d51d493f163b28fc38fce1f227dfc051009e00346088c131f7d3f0607080a48d37069c34d4fbf81c202940d3819b03d10886106858d0b4e374c12a82209f7b015475283d51d363ef42d38dd29f7b006402580551d4a0f5474d8eb90e321b7c3de87290e46014c716820d0b5a0e8c0068ebb0b1a15dc2b98255048a0bd41218e4f0ba615b430e8e6105560ccc132807300ee341c75380e1087a02a2121c5710aee015475285ad00a638b438c86df0e46012c1068255048609dc1384fbb8d0618d27dcc5770aea00e401480f102aa03940324fa38aee15bc12a8fa29f6f16341d98f9388523aa23c5c78b0fc23e4c31a86811d693ed637287e10c693ec62d18eb7041616342bb85750ae615bc6088c131f2e398c1128d7f04aa0ab4168804701ea38b415482a71d22014c181824d068600a406181e9034605540934faf9ba600b475d820b0b1a15dc2b983a1076210dc2d48fb11f5e3e5c1128e611afe0ab416880f505523a4419983411c9e01cc2e98fb384ca1ca436f876307653ec621b83a10b1a1c7c374876907653ebe108858d0b4a374c75d82bf04493eb6326814106153eae2c683b29f53169c74d8fa787be3aa27d2c60b1d513e8e7168fa1850209327cfceb90b463adc2c6856f00e20e94754860b1f3e179c7b683f09f3f008c00b844d089e0f2c7524f9d82aa053c0f44f9b8b3a00cc1d94f9981d6043a7cbc59f05aa08927cac64d0282131a7c9c4d309ba3acc7c8c3a70c3603ac24a4f8f821e3e3638e8f8b8fa21bfa3b9c7730fd61bb27c4c04307753e1e33584f29f071694114406f80fa0292036c06f001a01b22f6c5470ac117a61d68f828ac717b42b185e89f0b174421085ea9f07177c043840a9f03049c00f80f10d37038c05240f181e603c40f4445f8c0e117a34cc6990d4a1a6a7bfc54d08bd1f4e351860f0fea1fdc3e94f758fd61dca002c00500060aec7ba4f7d8fd61ca27bdc13703d13de617482269eef1b943c54f75866a187414f47398dca1ce27b9c7770fce1e227b8c5a504553dbe2f58f6d8ee61fac3e34f6b8426089a115c21304553da63f587228e571f9c395422f842608ba7b3c7b50df31f5c37c4f65827604fc0144f63827a04e40144f61826604c40144f5f80be093a7aec54907ee117a1cec38907393d6e0e781d703753d660b4816d081906960cc81a503d1398e1058220855f0abc7ac8f5b1bca0ac473442af9cc60b1c15782c31b913d6e15a82cb1b7d3d667ac8e639cc60aec1688dbc9cc7375c15b8e629eb3372c72c82bf1d29237e23b847b08ca237a7abc1fd0735) (ReplayFast.packedGroup 6 0x1b740054fa58416165c7d2433d87160cf219fc38b067d13662a084d88977150c25d44518a8a114222ac54508a90fbe1d283ee87e70e941f943ed874a0fb224ac3a70929154e29f8552a01307f48045001872240027c3c5491f0d15862a385609fcf08547f34fd58a963f527f8c2171fe13f8e1c88fe29fb702847ed42ff8b860bfa113c213044d3ede0fd8fb68e471b3c3914fb38baa3eca730c3ad1cc13d7e1d68f5e9f3f18a47cf4e4f875a393a7cdc3a11f353f3e2cd8fcea033080c37146ff87161bfa7c1c2131f053ade1d68eb68cbb0ea432e4f8987523e22144c395051108a6109822888c71534231426d842e09b2138c21704e109be10b826e87770ea41dd44ef8a9213ba207c3ad081d10261d68408880f0eb4203445d8a9a117222dc54d08b511862a6846086130e4c184430d87260c32187c393061d0d661c8835886a70e441a9435187220d42127c215049d094610a825084e7085c13942a384320a8a153c219054d12961d784a48493085412443cd87560f32264c54b0991131e2a584c6860f0e4c183430b87260c2a155c21905550a9610c82a4855308641544275842e09d21e7c3ab079d0f2e1d583ca878f0eac1e343c987560f22205c3ad081510361d6840c8987152c26144c58a9613127aec5fb1eb913de2a484f689e7152427944f18a9213c227ac54909e93d661d68f588ab7151c2ad45598a8e15622afc5470abd403e1d5900ea0170cb48054fd9842e3f62024c21300913e562a58f94837f08640df4fad87263eb280bc0391fd6049a80ac7b30e071fa438147258fd21c927fac1371fe91cf63f4873ca02718cc11687e2a0231c043f1500f80be170c1e74667843219b433382aa818f031c0618028a01b00542ba822aa0170e4c32181350615402629f86cf0aa51576295855ca00f07bc1af8161031940160ba80bb03d1400e0f887bb031a1c3e3b0870e9fe707f47f950018cda0d4a2abc53f0aad17e62fc85f70b153ffe1c98135060d3ff601c80649ff70a041374fcb8b4e3f2a7fcc6a70d5e1a427fbc3af075212ca7fac54b1d6a3f9c32484c88dcb1b4c3728fe50b153fce29f86cf0aa621c41ce4ff1875a177c2c54fef807e01ba1aac39106a91cb63a9872c9fdb3f947f34feb803201927f4c2ab0052099c0b983569fcf014c1274fe58b8216f4360429d84220a727f1c66d06a91b9636986e4834b1aec35c81a49fc30c3409a813d00d5092e10a85b904953f7e059827e9fb708041bb85391fb50d5e1c883569fbb0e4433683569fb705ac0dd4fd98bbe021c13946ed8dda3f5a302c6050c02162a7ebc20f00e609922b0c6db0ac11bb67be86ec9fab04dc2634fd3805e0eca7d9c20f00ee09921d9c59907651da621b85990ba60e841078073005e3eca116c7ad0ed101262d3804904593f467c6810c8e031eb43804fcd8c26184436042278082089a7e5c04904553f262bc857b0cf13ad62e18eb49f731b241cd4fb78a7e1b2c24485549f63165c34185ea9f5f166c2e9820f00e63f3c1318fab9efa1c627d4c0af0da21b027d3c64f0ca21b0239bc7eb0e6d3e8e51c85e314a93c5610982e7008a08b26f8cdf10b3e166c78a4df19bde165c6f84f9f8202129217dc38d05f51c8e1c4872285ff0bfc75a4f939dfe10dc6a04f5f80fe1022730c16d02d21022394c3890d961ca47308ebb8eaa1cbe3fb872e831714fc2aa818b0f621c2e3f8870a815f19a4333858a815702ac00780ae849b08541264eb780fe102a75ac2151ebd34de69b8f051d4e3bd269bcd37083e10746a34d379e5e10dc69b41c7838e034a759c16309b53a9e212841d1a4139862f9823304fd117e2a680cb08bd393e03f840c9c5b176c2c54d439a863c1421a8d469a8710cc21c8d209a0f350c7a484371e012aa629f81fd0e461554438c75d0f6f1ee43db47c98b4a1e2e020822a8e530e3418c872383fa0e7a37fc66502ca0cf2374c3910cea1b962fb86c08dc7151c296855c8dbf15241c886770d81197602383ba837f18a408082a6837b06f40e681be8b5b15b42d685ea8cb30b04074810e8b530c9418e8aa88ad7020c2bf857d0af209d40b78028800f15cc2bb858d000e3adc2d285a31ba63ae474d8ebb041600d47d78d070b523f0474886591f2e089437f8d7f055a0afc2b5803f035a39843b1876505521b7c371833306821ca43e48e4f0ba609942f5807100ee1a047538eb5087e02b232cc0071d6e3ae42d18f931d3516a60038eb70b463a6c75c8f93000e3adc38f86e90ed2168c74d85a50742374c01a8faa8ad7001c75b85a31d36169475c83a11ba600d47db45678cda1b02122c65d0d4e1962121c1b301590886369869084373f0c38d41158d0210e42f540079d7615dc2ba85730ade304408a8017003e01c400385670ad215ac30d861d1d6639847d38e9b0b4e374c75c821b1d4e021c03f8e4f1a0e00b47d887190dbe1c8c394826504420ccc71682ab04aa0bd4122804d1d4a0f3425f84bd0619086e08a8fa71d36090c75c40079d72001c7d48dd2800f04542e2821b0b52090c00345ad8f8e1fac3de42438ba23e7c20b8ea8800f171410d85a9022a3aec2c68ea700fe341c01680071c5a088439486df0e323ec47e782bf1cc1088608a8ea7010e393c2e9820b00e2005c2bb856f04c609dc1264007822a01fc683802d010e393c2e985c50436)) (q (ReplayFast.packedGroup 6 0x1f521c5c38b0cc61a8a82cc1f920b14236313908ca20b35f475882d51ba1063e04681ed031d440e36d901aa203075c27b44538172114a87fc0a1040206ea87ac0b50f2a1e443bf87af08aa1a7487a50fd8da2195a0b4c6d90cad02f605d80bd0051059e0b4816721f7018c0308028a1f340ac1cf433d82c2198c19e50f78db217b287ac1fb090a155a879c63b025e0bf2878c73d0e8d43be39087169f473e8c5294981890611ac4c04a51a1da294427f895aa1db13f42858954a02b07dc80a50eb83ee052a874c12b025a284a873c57904e5439607f80fb03d1438e79b8d4d083e3c32870c5c707cd262e283850909f6262a86fc4990985437609281b4a1b705ac1b981b4873707d41b586c906420e6a86cc39102d607a286bc16b06ad435629a80a3076e112a855c2710bfe42aa869c6070196118217dc12f05f5415615690c3055d3f761bb8fdca05307f481446c58cca41522f9c1ed0d8a02342f941c783da1bec38681c681a73d9c069411f822e047c01450d1806e0292867c499098d43362ee8272a1971dfc3da50c982ce04640db50c7825a072a862c2970dfd430e07a82a2a183050426450bf826e1322839d0bf09321abc2794f81875e0eb427841338a6a075c0998131207241cc7c042fb8c760bea85fc49909e2131c1ff8f64a17b0ffc0ba84f4a17700640935077a0ee1df285cc17103d142de0ec8f7ea16b00fc05250b383b213d2847c391211d42c601c87db005142be3ed8064a15b1c0c3ac839ea157177c7bf50a984121582853c6d50ab142961fb855b0ab2073435284f4a14704d40ae460d841218323d8c2090ab51b8e3cd87b08407080c36d86e2a1430e740c7909f8e1a1d7284ec533089517ce2f185f2a137059c0b480288ef71e6c3bd4fdd82d63f7284cc095212f17ac84ac6f50f9d424e364836120b142461f584538bea114a847c67106aa423631186c084fb17d413e508b808a08ba844c75d0f6e155a843c49909e61abc263451b8cd6146c34b50858dba1c64112460d8daa15722f9c0b30be61832825c36d2095420e3b783e6a1031adc144507f8a1641f6363838c9ef7152c7bd468b873a1a2c83dc7c30ead1dc63b887b4a0f3128401450778f2612ea7fdc6d51ff541d637a8716a04f07f481350158aae40540a550738146048c0db452f8daa14bc80d50718e421daa837c4d101ae41b67b38556a0d719941f584daa0d30e6c382814a9ec73d8c186506781721152832c67709ed418e2659061877e18ec09784baa0bf1224813505d826a0c2a82dc03f014d41661ce902b01a51fce2f186c50a1a058c33083eb0d161fcc26d505782ca199419f505582ca136a829c135061941462dc904f80a609320e3c1c7031d401636d9004a09b17f430a504b8d920e72824c16d09e9411e2e183cca08b080c2ad504382c61414820c66109b540fe27c855aa07b080c296855a8fe71d4c3f9503b9f9e086c2f5503983fe04740db5037841240d6294855ea06705dc33b84f4a06307bc817c6cd073940b610485eca0571bec3ae4ffb8a623fea814c6cf0739409e367839d204b21c41c650238df20352810c0c11eb91f163e2860e9fdb1b3c7f6501f80fe02b280ec5f1077e115280dc2090abd4016104855c9ff7080c2af47058e0a1d727fac7db00d13fb619287608fb31edc3ec4fe98bea09fa7f0c5b91fcd3f7e7bb87669fa7198426c4fc18c120a4a396c72d0e2d1f6e027805103d11bf637387148c1b034c30686fd0fb53ee62fd84609f4300dc0528f97802e01927c0c09d00513dae2fd86149eaf19843e84eb3816a0352753c03b1ed5350e080862905511b9610a86e49a0f08647f44aa9807e3e023fbc2151fe91fd61c98fe08fe308547f6418b83e2062a3f7c5971f4104562cb81148fdb0e2455447eb9a86341a2aec5470ab91fa62a490048fcf10dc7e947e1842a3fea3ebc38f1fbd1f561c48fb887670e841d947d18a823aca3dcc0311f2d1eb62cf8fc08f3b105c753469b806e1a6a32cc0330cb115563688694843b082c10e439f87120e7a13ec38f04f90986107826084cb083c1324263841e098a1fac3a507e90e3629f855485fb0e3417e4241841a090213fc38f04fd0fc61d283f08447082c11142258416089214fc211053d1d861c48f5687370e241cd439987120e621cbc389072d124e1d38492891f0e9c2474497874e125a248c3a70921135e2a084d689b7150426d44538a8a114a389c7610e251d7e3b0875e8e0f1d8438346fd8ec21bf20e5c7b903951c363dc870c8f031ee43c047538f721e7237dc7b90df51c163dc870480171d4c00547218ea61c8237ac7530de91b9e3d686e68f531eb43d446f38f5a1bca3c6c7ad0f191f163eb87d48eff1f5c3bf47718fae1dc2399c7d70e651e4e3f487928edf1fa43b747c38fe21fba3cdc7f10f351d163f887448d471fdc35146eb8fee1baa3ccc7f70f311e463fb87908ef31fdc3bc47438fee1d0a39dc7f70e751f063e887e08f4f1f443d347518fa21d423a0c7d10e811e963f387a48eef1f9c3bb474f8fce1d3a377c7e70ddd1e0e3f687828f7b1fac3de46dd8fd61b723c3c7eb0f0d1a8e3fa86a28adb1f042b647bf8f7e15b23dec7bd0ad91c5e3e2856c8e2b1f0c2b641cb8e2a072a389c71703951c4638981ca8dd71c440e5400b8dd6002a373c6e700151b86370800a8dbb) (q (ReplayFast.packedGroup 6 0x89430e8ba6976307bc8504ba787222e7638f871d0e021f04087913b0c692dfe15f82bd16b92d8e2d0803507420834119823916c52dae20e85d10bd508ee022820d07220e5411d4b57808a08341c8839505360d7c52d823b847608e438b86dd0b9e01c413a4b4d93f627f41af8946853f002414f4b2586c227f258ec43f22910b7616e8b74961705ec1bd4b0387220e4c5318a6506be257a3e6c4d50929134e0fc909285bb2e0c1ee8b8a845f2c2c1178b99161608bc5ca8b0b228608bc5c3861b19ae2c1416e82ad16ea134c5d98b2f07220e4c155801101ce007c3e686350cf63ecc3f78b4c815b05ec05647cd80661f8c380822d021e3e6c0bd84110159134e5ca858117622d9c2e984d300062dac59782df16e21a0c3e6822d164a3efa269c58117622d9c2e99143170e186c1568b1d165e0b7c5b886830c6a1f343ef878d1f8612547d884d308222c0a58ec58122862e1c30d82ad163a1f8c31a867b16ad2c7630d8b1c96af0e443418681169b2dc48a38b9085bb450c1c883930546430c07382dd07220dec0d984b4963b08b458e84111f351f363e685eb164b10a45c14b1d8f1a08b424a8f9b09a62c0e20e8e4f16fd0b765cc8b8716ea2cbc5b882dd16062e5216ec6b50d5a1a4a117c39107260b741174b0380660e4416986831f6629ec54487e306be2e7216ecba705b20b741568b252246335c8a18045041a2c0c5888c4518362e8c1d3861b1f662f243ee85d30f7a16bc3e48c5096070ab4022820d07422c745a68b03167a186c5d18683166a18d42e987dd0f7a1f242d78b56963b1ab415686bb22222c748978b0f1f661f8c1168f9b08522c5a58eccab0f922c72888c6ad0d76171432a4ba7872a2e9c5944b258d5a1aec5929111225f1f2432a511185b24442891c39107260b848614cd79616335c2c8859d18a22dd43e48b1099af2c2c62d859317322ca43e48cd696172c2c2d0859b18a9447e01b914ea21b004400f80a69f773eec2148b469f771c7c1168fbe96172c2c8a184b29f67186c7dd4b0b96163dba12fc23b04be1ef27c2c5d30bc92c2e1c9839121860b6c1568045072a00d47c287e50e42088c1298ba716152ec61c8839517613e161c9839121860ab45d986170c6633141ee8c9e9edf448c58841158ba60452022c6bf0d5a011488f472981721ca25b5c0e901d62dac8a18b86977f186c3194bbb80e601d45e48bad18711cb62ea872d1f652ee61ca828c976f03bc36e4bb387220e4c07a82aa91f723ec4d64bb180fa09d25d7c07301212eb61c883951753177c04382748437174c3de4045843601125cfc00d07752e76380810e96c71b7438c822296671b3c27d87ec960f151405c81ca8dcf1b9c38f421b87260e541254045a25e2edc5d78045085a2eea022cb9f16662ecc5d480450cba2ecc5d48045175e44bc35a86bf0d5a168c5dc861517761a443058bbf15b901160228b6308222eec2cd8b9d177e3dbc5d98ba9008a2d8c10d802d160e2eec5ce912f087a2eb40008411176e2e7c5d88b328437086c5dd4bb187e613542558bb084372ecc5d4912f176e01145b1910d055a4544583843d175a2efc2cd822504363e125dfd12f176e1a045df5151973a01145b1912f176e44341568fcf0e363f0c08a8bbea29f019c8a6c017014d44be5cf8b33176644ba23ac7190e3e1c6c7ba86f31f860fc404884750bcd2ece5d783dd1765452e84f818ca2931374727514580aa0f3288dc0770baa0fca5cfd1450e3a1f0488d8b9f177d446e022911b16c5451e0d98380a28b01145b18031223601145b1910d055a089289ecfd1044944ee0bd913ca23f0e5488f4b9fa28a187489d8b9ea28b44341568632a2870e441c99141820218a4155513f807a0eea89ec67b070144ee1c883930c2e186c1558101176144de17289aea2573ed438e4b9d8ba644ac5ce51278dde0242022c04522470e545d3c0e105192e8e1c88395224d0116583910d008a0ba4599802b05ba2e7c5df913717460ab45d391232272266a5d3cbbf0b3a44f2022cb07174e44dc5d181d303b60e4c0228b33036a06044a4894d063224da022d1370d5a1aec0228f710ca944de88682e305b20b9c5d38bbf173e2ccc89b8b07227644f67e58ba8a27706041d086591f161d9c3f38bbaa26f1afc35683950f92447a891c61d01d2448c18d9136a27318740749123063a44de08690110c6544d60d6837aa2670d7c53d513187220dea897c4ad175144b60398094a2570e441ca85cf0ba209d40438baca2530cd47ebc5d31fad1bbe377871a92c3258c4b0836112d9449e03e826ca24b1f0438e5123853a1cdc88ec7dd0c6544461c88393045f0a941518573002208ba886d11116c6443488dc59f177d44361c989af06620564599911b22222d8c0188145221a043438087e3223a2e7c5df91218c3a18ca88fc615051d44761c88393054a185c3198bbea2370e441c980e701d20a8c5cf51198b3e187488bc633222b1f94889c721044926be35686bb0cad23ee47d8319063a247247dc8fb063626ba888c6ad0d763e0c329510f8d5a1aec329510d8d5a1aec8868b9f22222d8c5df82c1056a2ccc5d1910f1e2944468868b9f057e2efa886c39107264432887c5a50ca5443615282a3218615cc0088b33045e2efc16a8b62a2170cbc884c12102b9441e1c983950493014c12446a386d6) (ReplayFast.packedGroup 6 0x46047088d5d0582370a804c12b237d1e5e0e684f28f2b41dc22a477f8a160db480447078a52156225dc12b077e18ec25d87950f2e1dfc383901d038a052a8c1d1831bd1473e0959014a39b0a845b151cb83ae0c3a8e4c6cf204a1d828d5c6cb0aad35be6b791aa85fb1cf417e51c792920db450c51c5806a3efa8e1c46d157947062368483148146fe3658483235141a626886cf20d146f60a0830ca367120c4644e63859e3b823eac0fd23651e6e0f7836d0fa9070e3cd8756832700b45d786ef1cc506461a082ee829b06440e08192829305340e18148a3770b545fc405b80b6093a834c1f520d146ae6ff8d5b058237026f7c07b235533e66a1830e99e333c46f7842b19f146e61718ea6a36f148c34851b580be093255fcabf08d62b0a1c1c17702da0e0a8d9c343055146c6007801700d546be0298051061d46b6190899aa357066c05251a1807e46828d4c4d12029420e1e98df49f2f054c2644791801e3e5a3bed0830ef91db63c8876ca34f469c4cf47718ee2155a139c34504e5469e1df89a0a34b03d415351a381e2049a804d00910e21d828d0c1ad024e007c052519fa1ca12928cec12105e5025e4d288f9099a2682049c0970002024a5abc05516ad466e268890a9d6f10fc75b4a23a3360dac1ae8a22a337286c1b28a3099e310a42188cf0a33301f40545197806e02a28cac2010369464e02a83caa32326a449b836d133505fe016817e88eb105c23a472d874a1cb289cc2cd227141be0f9906ea2b314e434c48ed89a223b2883c59722b13ece1698fb287e3165c1f850f588de43d2099c1cf026517ce24085f28fe3441c3f8516b81c24342848c02d1cc541fe018916aa0e300bc83845678722159a7dbc02f1f6d2dae2cc8b6a960f0e3c583506b817242420b2c16520d5417e2998690a03b11b480e504b83f6417a19ec367067922260f7904a910f07c483f47e787421f9a3dcc20b0f711d863678760906b00ec7b8482b81823ee2414c82b1052221c1af883490530d841b688289057220c44483671055463e1ec83df1bcd463642e846b10c9462e10c821723130df41c2816b06b1461e021843d203d2fe62d08bf884c701cc2e98262a30b137420650c18c9a430256cc5a3227d2b2e1c690cb08a923b618e90ea91bf075c0e781b691af175c20745bb8b760f2a468c8df11a2235c2378aca91a3121423588d091b323b4242848308ee2362476cad911da11e446b4ad9890e11ec56c518387aa0f7c6fa5181a3020af416a8e80a303369415f8d709adf35bc15f82bd1b2d35be6b782d51cf145fe84682a8902f153406081e8902b205440b858aa2fb1e943c450a58bfe162a28cc51921491fb636787ec97f300d45fc517b80fa09ca8bcc6a90d621a428bbc6d10ca545d610287e921f642e62a490b8a2e707c40c64c898f761d7c3914bdf9912411c5ef51718c3a0a728b7c2d505822db23e6c0eb0f993e3e0188f8f044545b60d68feea2d70b241114af9806e014c57c5169803e0044052516794a611ac521474f80621d3a8b2c1ad2169458e01d822aa2c300dc0708068a2bf1294259410d806204328aec03700d5403e2a5854d1812403c5d2515b80fa09c257cc0e100c9163e2a4854d087a3d7a10dc20f0b1e086a120c2f70481264657c8990a2b31a043164fc5874204547e287e695f32be427f8afaa2af0564093515581ea049a8a9d09316f945461728384a29f07f4367839f10e240228a4c46b192541b68498c6088e711cc05a81fb20da03528a3c03902b244ee029806a98a3152c2a48c50a25f03d41544c6fa12631ba7f5c14500223faa888c6b90d56194a850c41d0ba21e247bb87770ece0fcc00083b2a127152c2a68ba69f6b3ed43b35071883e3efa5fccfbf20e22fe283dc5810949411e2a4854d2023021c2ef840e9fc7152c2a48bfc8793152c2a4854d078e0f242bc8017081d3f4635986ab0d213eee1a0837a9f6f10d47df4f9fa02218d2489c91309fa246213ec0b904f93e663e2839e8fb31b2c2448fb70c1f1f6430747c58f8a1d6a66bc1fd0d9e198427e836b0d4632ae83d868898a303dc2524bfd875e3e7a5d3c05507910d5e33b817706ad249e1b68367124d1a2e36486610d152dfe02f904696c70dd47f145678da6159a2c8c5910c652d7610490f688eb01d42e8847496af16dc1e546f19f161bc259bc2a90b0209ca581c6d71603194c35b861494e30d04139474f859e06047c782248e2701d42128090845b01d42e8822c87e30b4c7d981810fc61c047cc42f98cda1a4a116c42507e105fe7e88fce82fb08941b8874f0e3502de16e822f1ede2e9c2d0803505e22dfc05b8bfd044a1c7c38e87010f8205f45f1817f06ce18da0bfcbe3166e074c0ed811102fe258c0dc852d150a13445fa417f86c218da0bec39113f502de2d08035074201141c88387072a31445ae8c31160203a411287190e3e1c84380822d021e3efc0bd818502fe05f45818cd105f22d5c5388a5906da2d8c53d80b70a561c4c53c87bb08ee1b3c1c64b5782f62c0c19a8b5717b9314630e85a1006a445a5fcc03504492e9e16e8f6f045e168401a8b7f174e2d6c7dd8224974f2dfc2d0803517f22e9c66d82250e3e08b47df8429193d2e9e07485a1006a2e9a5fcc5a1006a01141068bf917fa1ee438f822d1f7e10a45f84b7f96fe2cdc16a8bfc974f)))) (q (q (ReplayFast.packedGroup 6 0x117a16ec6cb05b9158e368869085bb07ec244855681271b4c298867b040205ec30480cf0bf620ac0608f7f00aa038414582dd08223f6c29c83f922b22ea430a844b06f220d42db803d0b46451403590c90c8204748f1849b067e0a8c425901d0cd21bd46b0809319c20b0467640938ac6425404946f59c3638642a888668cd319a459a82bd19d636b437a8d68966b33fc7258e890deb00b42cd8df08cd3167c15f82d51aea338c68f8d6685bb17ec3698615018203844158055075617ec7bf854d0da6182406785b7228a0b7437a86688f9f008420646f5807201ac7ce81670b0a3d62334c2010f9e1bd40db86690d211f3e8ca86930cd319a47ac46f58d1a067c36084c103d10b7641a8ad90cf605ec35a8bad05ba1a4434981b106f202dc37a8bd117ba2cd45ed843105aa27fa37ac0b7005a01cc04786f50de61f3c38f8b5b12563e125adcb5b0f72336a02ec4bf00ba0f3290dc641099119662ce86590c3a3e7a90cc6d90ab1420610a82889f1b3f641444453a1020c3a111c1f9073904462fa8453022209fa084c03104463e3408451bd823a06e28dac069009e01542304b25879a01647bf49fb93f62c9450451a780aa01a2817c36b0d9232ac1cd4cf98bb6101a3a2c5370d311cc635886a50c290cfe0a090c11f2a3ab467c40af8b96172405741c18e621cbc3a28755067e070481741118f021cd2085c20721ed000e0888003021525c62db85cc8dcf1b9c10e436792e20d9a563c6cb0d8e2b1a848cf6122e941ce102811b02ce06d27d9c5971f650fc601583f08abb081c2ae50678bea419a7c0c59b2121149e33585268937191424d4eaf8c9a46f2756c5c323693a867c090728f8b1f1490a4e478c0e17ec1474e3b864a2892715c253234d385670a825904ae36da70ace1504a6391a69bce3b04a637aa3cecd370827104c214879c9a173ab471582551ba134166858d05085210c46814d059a0a10dc74c4d0b9d5e3a842158d0aa3fb05b487f51e7886a109c68247c58f8a1adc3089176a0bf004400c806a8f8b486c3e2905f0d6e45da82fc5b30b4617323e2c32f0d621aa434980e106b6479c8bc84f9062217bc35b91b1205a45dc2e2905f23fa28cc90c8d370f8a2892909c58b1012219c266885ea03f10fc80f4d1f805a37c23e2c7ed0f8a255a3cec79d0862347a77dc25b0e4b1c943ac4d3d944a484c4a74413882610642158efa882734ac2098d3ca40309546a24f1da4023e52776cf1d1dda0f6c7814f1d87c20f4c78e52278026006c03545bb80aa16ea911c3d307c20f7478e4ee39dc638d412a8dde9c6738cc9118ddca44b0f441ef8ecea447095476e522182961c141cb45bd80a616f290fc50f0f4a1d9290ecde91c72095478149bd91fa271418d89bc944310c420b8d3a927707f40f8893a8dfb2884517404d809a1bf22dec5bd0499486e303828e915f187431a48958c3618d2448c89108ee120c44a4891912211e44575219945e1fb452952178bfe393c90552158d521adc32b5097805637c62e98073212e0242495c5991be123de47b892a95872b0c23c848315711f1636687c520614826397827ca197432c229492ba41224aa909c35f14394846354902c944328844ac51c382c613fc8b94abf957e120c8e15089a1121c8a561cabb08ee2b0a438c1fd0d9e155c438902895631aa435b865494430d7c51048f7a41207d40f788f692e32ac41b0836d12e12ac6558835f131d483e08084b289b319840b1850509b1478e24d91e2a41b075c0ef80891ec147ae28f869092ef04948f5436386c60d944bb515f806e029a8a6c2cf1b49371e0fe855681a7034c1c64ac5806e019a470c46b11c12ab628e915e92eb03dc2574933801a4532496c2d505a236123b8c92d1266119449743e78ee20f9a1b3c975155a0d9c5624d619ac20b046e3520b81821172904c1fd03e207dc47a51d7a3b6475a4b9c35d06d20dac4b9492b925607ac4ba52078a1a141456951fd8bae102a7e3c07b00f207a278cc6bf0d7a47f478c8fc6917322ec23588b8a40b01641e55203852e0bea7cbd1931f2d476604181e896c70a845b181d706152af68ec84b295672af423b846b15652af655e8465157148060a091d9061d47fe29691028a6314c48814a8f8a0e13f454751fd8bb209ba8fdc051028547e67ee8998a3ef08cc87951f586ba26628f8c46b077e47c42ab51f38b6617328f8d0cb20cd41ae24288c68f2b02e423587948dcb119c83545f98d7e1ac435e86b70bf21b9410b821923e104f61858309027a093282fc6b10d52417a8f8d1f1061d3e1e0eb8f86a3e3075c1ac51ef807e049a8f6c2a106a947ae29a81bca3d3085410c8308a3cf1ac435483790d25429630190a4a3cb25641b68a56a3c7476c2c551e186de25328efca1f06c229528eec4c7098604fc1e551db875e0eac26151d984320ebc314858a9013201c404858a90cf2194433858aa3af3d94264449b89363f528eac2070ac1474e050816d036d231e23588c69e330204138477b9e823bfc1ea8f1882cb05943bd906a91db04ac4764795825e1e52496c47708d624b23cac3bf0c761e5280ac4d10d8e4052519ca331482119451c4a3388ee11ac519504986da255a812c6cf03ea141c812839a8a4f149c82451d1868209ba8dfc01f003203328c0c141061d41de35486b70ca5400e801838ca03b) (q (ReplayFast.packedGroup 6 0x20042a0853f0a861c1c5778641098e22a42a28ae51156019c09f88e30cba12c421d913e8cbb197402383fb1ec9238e2a0853f0a861c1c577854515ca200432084c30782131c0ef80671efe1aa42fd85cd166904fe29f87070a8220042a18aef0c823f54263813f096600e403547078a82150c46a88e315e21b6438348e38c82200426388dd839e43da3e7c7cf0b151c1e2a1854115821564816901909f2238c4c1836d0e0e1c2c3ab88888e0f15042a181c9031e1c1c56648d58daa2d6a400ca4d1002223629492189003293436c8800812302445694801949a2b3c1d780670a8214f42a1902d0bda23540e988dd0bf618847bf8461100211ec566888d11d5200629e8621075e15042a1880111c623ae25e83c11c5a1b0246ec5450a822b2423d88dc91ab2b54475847911a92b5623d848715a92b4e65e83dd18a52b3e0e8855b0bda1b6c2948acf0a8a150423c84871592030446a4acf8a8a15045738ad5018211ec4754a4d8a8214fc526489587ba31723d1cc57086200dc58947a188b6482c2fd88e5090e2bca3c1c45b08ba1ac485944f189de13c435890b688eb11d47e7477582ee4192339c5430a7e22842a28adf0a822bbc45186b10bf64294579849f08f213bc337c51d159d182e33786730b1517562fd8f7e8b1b167c34282d11129122e2ce8fb6882f030423043f58a8a150c29f8acf15be11e423d8af3105623921dcc2811d59024604883d907c631aa048c77507720f7c048841709160fd4216849107c6329a245c0910772019c3ba83e3227e329c208843b1902123c7b983ec87eb0f8c65b409187c60ee41ef8c4b07ea10b404843f58eea0ee41ef8c4b0c16151429f803d00aa129c65b80f30f461e0c2454091894e32da03bc5450a8201dc2ea83f480cf1dd403385a3012233541dcc3e3198102462d385a30b1a15bc1dc8b93197a0f5c6389145076a150429f8091195a129c24c8ccb085a1a0456990a715ad024630d8be9091e332c3c384ad0fba02445ac478587da1e8407943b98c160f8c1ec8b53077231ac6538055094e32dc21680f30f4e1e125a9c5a70b1a186c1f18b8d091e30143c384ad0fba02445a94c0587c632dc5f4c42d09212f2e36b861496ef1b5c59a4b4380aa01aa319c03d234d116622c920480cf019c3ba40a980fe02a2287c1af2169125e16a800280cf019c24b83df07ba32f224bc06718a6105e1f18c4a81bf00ec035409185aa18ca033c5770aea15c42b7806715fa315c0488411086210b420b8b13189e30ec03f8b1d1d6e393c623848f0f0e1f7424b8c4b07ae30d401b845900aa451405380291eca037c85c4497835e06cc5a18fb31839123e30d85410a86123a048c067012230d41eb8c4a892315042a1861b01e645f424740f38a8214fc287409180ce16945bb8091188e03cc5a1849101ef1e3c39087b881e7019c0488c470c36315c2d28b7715fa15dc2ba85410a7a150c5ab8055007203dc5898bcb0052039c07984970f121ddc1f68c3b08b22fa40784bcb80aa2d5c57e853d018a01ec7ce915c95ff01fc01440f78c3615042a18c050e321e1c247409180ce315c2d28b7715fa15dc2ba858d0ade14f402e8b5700aa2bfc5a1803901ee00a403880c5190e2c4c0168c0508ea1c7c38d8c3b0de63f0c04380911796121c7de4c0580723f3c1658c0502b201aa643c07b1f8e2fa67ce80df15892bfe03385a516ee1ee40338c570a8214fc38f8aff0f52143c6274aff8b4a019c5bb803105aa315c2b8858d0e321c7c38e871b1eea1bcc3e08fc307da30ec58e8b1315fe1a0c60e8ced00ce315c2b8858d0ad218742f38be9090e2ebc0488bcb00e229c257fc6350ad240ea033c5a50b1a0f741e88c5d198231ac5c68b57006a31d46538fbf0ade017402a8aff0aee15d42a0853d0a7e1d8c3b58f750e420fb464084590f722d4c01c80f7005202141fd840303d23e74569820900cd31d62a085430c3631d41d9450f8d02143a63acfdf091d31762148cc08eeb1dd463a8c5d0b46392c6634c5d8eea10446f8913f18b931d670d8c5c96bf01e403f8f7e87db15142a085d107d92cae01e80688eeb1dd46f88c5c8eeb331c5af8b2b007a33742a285410a7e0f8c1eb8cd918ea168c56c8e89087a321c2e883ed0eea1e0c7c247858a8a14fc3c2848b8916033c0344b5fa19a2d7c6588785198e00f42a2853f07c60f5c66c8c750b463e32658c5410a7e3ddc3d384911962129c669851183061442248c5410a8603ac24843ef87de1e867ba87a0a19b37c462e90cd19b2331c02383d718ea12ac7f450cd87c6331a844c0f700513fa62db914500aa01ac7d5c6411fa93e367448f858916033c8d34e898c1225c2725c3e319b1386e2148cdc9be30f74663461f8c3e0a721f9c5d107e536b6365838c822302e40884d7583fa47221e5c3930c861b0202fc05f0795081e103855a9ad30de434c4d678b9617242c545c38026008405443cb8b860f2a6b0cfab0449347e1a390cc99ff42341524ced8b3e445a574c3bf15d1188631286210d8133ae1718f8299c716e41274ce18cda0d6266dc1f908de0352609c0b91fd130466098c1103d12f763858757072d2f6e36681fd0906422231fc63f0c7a162a37ac3250de92f46196905296b714ac2ac4b358c82194a3b9c7130ee608b2382c1f921f2035237ad0eb0e0a1c8a334c6071f1a) (ReplayFast.packedGroup 6 0x161178005194a086c077422f8b322d4411784370fce197411e8b8b0cde2fd2117cb510b320ec41178bf5047a086c7cd423d85821874809421b8852323a002c0050866098a002d14317ea18742e985990742011410683910cba2e2c30f8b1f047a32ec2d7821b0ada1d8c39c8fbf000a30a417491348c3f3f14131c4a9196908f632e87c9171503be32e8b8b0cde2fd430e848d01de187c11e87e70f162c7a11ec5d30b320e84022820d0ec63df43de85af19761f2458f807304c608f401786dc8cdf174c2cc83b1074201141069123228608bc5a88ca5005e01cc3f380eb0c361d8c36e8f7d0f7a08f4131465d87220e4c5fc82ad0c930b5415f8b510c8b430c5fa461f83c21aec2638391072615bc2b9861f197616945c58bf9055a0afc1528bf48c3f0f548a28c688bd734c41e88d24850f4234155424d896e461425941c5850e093206bc0392111034606881c501ad179e36481630a0a2ec22dec38d0dc6136a040c26d010247622adc4d10aad08de2cd82368ab315e42c082a902791466408880f005105260a481f5215913de217842d1a5513c6077861e88eb11d421584371e9911d678984311e05109e35b85bd061910667638ec307b23b021c3c429084d0ce651e829d86c2287214dc42b086e383a14cc02d044a1bbc047425f9f2610c42148d2484730a241474237805a11d211ac23514423ca42128d40846b3d0c6a684191e6d08767668ed9089e3b520e0c21721010626321830a81db426c0da40b789ee2dd41c98519016e3dbc5dd802d03822d040768be718b60b542ac89f881db01141c982bd01da06244fc41c189ee2dd47b7802d177602dc28c804507220e4c8618be701da06244fc82bf18b506261068299052e08cc11c884d0dcd03b61c9839513d20a5c4f540b7855a146427b8b7515fa01141c38393072a08745f3823713d628340e08b11016e2e8c0828bc9066a0ce413c8c1b05ca06b46018c5b1292094c2cf861d03de087c0c487190e121cdc37580ed0539070615684f716ea07047e78c5483832eec1c98237141a0e544f5821d17ce0ab428c84f716ea0e4438c871b1eea3f0c11a80e91682097c5e48fd904de30e462a85cf09e2166c116903b07e6179c13e83610cc2070212fc393046e08745f3851909ee2dd4022833518360b946018253132d08d638c84f716ea00b45dd8393046e21441ca89eb008a083436e8235132d08de10e8be7055a146427b8b75008a0e5414c82f71806097c60d82e5168202dc62d803117761ee438c8237109208cc41d4237808a08341ca86dd047208dc4c9425f8a320a6c14c84f716ea0e441ca833517923f645d1826f1872315458885cf074a13c42cd8fcf005a40ec38c872106c208ec4f7421d855a146427b8b75008a08341c88393072a45041178c45005a0e9c2ad8b4105b60b7c5d98c031836185c2c08c5b04a609bc2cf821d17921c6438e87c10c8a17ac12f89ee8c8b0ab41c98a0d0bd70d84317455b855a15641c9839122823114075822f09ee2dd40f086bb072a0a341478c492152131c50a855b142515661c9839122823114075822f09ee2dd402281e10d760e542ac8233051a0a3c62490a9098e27d44f9855b98aa13340bf455987260e448a08c45074e13dc5ba8045045e00b45dd80eb041a0e5410e87190dba08e44c945198a3201141c8839513da14f611989988a330e441c98a0a89ef1afc3568395051e20d430a44f187223f645d18c39084a2c42213c3b10fd610ac2138d5089df051403644c18ba617aa251c20f00e61b72026c20d00991256156804888f7152c2a6817088af16e42e643f798a212ba1facc9719720f5c63743c188fa36b20bac61b092905c62db83c6812305d4048413f806e2bfa09dc1e1098d019e09f8067027605c4033813f0d4e145c86781cf0ab505c6033813f0a8a150c0b885170ab2156c36d820915c2121c46d417180ce04fc2a185190a2e23542ac90450ab61b6c104817111a6121c568417188f6150c47488e71166178c2868cce8277145c2ac409182e200a2033c13f00ce15142a1853f02762b7c44d889d01220fd41fb913f0a3a1264324860b0782162c1fe84ee87ef14fc2a2813b0122150c56f90df027d0f0625183f6812314fc2a2813b1136150c56f809107810fde32291dc812304fc03386490b6e024489f803d0a3a433c0eb8ea08783464c09dc13f027612641e043f587ea312c1e88c6a87eb0f5c1ee8c34878b17ec8f943c1827e0f041fb83f5078a0244201c5b722890fd62a1853f0f410f1609f83c107ee04ec1e284a70f050f1609f83c107ee150c29f88a10276019c1e283cd00b2115a1e2c3af0c060f147bf80c5007a41e21e0c06707e904ee09f806702760f041fb83f587ea45142db8402878304ec09f8067078213dc0ec84578ce63dfa1e0c13f09e2150c29f813b0d623dfc06088e508f619ba09dc13f0cba04ec35b86b108ae4404263413b8cba0f041d5813f00ce1c1c0ef8f7f07ee04ec271860b00260eec257413b827e1c1c0ef8f7f07ee019c09d8403a27e024209dc65d0e0e130429e81e10d8204fc0ef8f7f08060fdc09d83c307820eac7ca88010052019c09b853d03c21b0489f880100ce14f429f8fa90dae194456187a3155624bc7d1831b18291e8e44a87a290031b5c44847078c82131a32ec4c50986077c35b8460827f))) (q (ReplayFast.packedGroup 6 0x344425c8d168b7b0db41b4881f10f2048419782f289b7161c2ba85830afa219a26bc3ab075a0ebc76484b91da511460b181f10e7616f422884cb1115114642b846707d607c40b186cf071a1ebc3cc84d70ef2114226bc6cf03e205ec1d483af09660414090900306d2225a228c4db09ae1a8425c84508b7b161c013801d0aea008c2c1857d002a205428c83eb08ce215c367838d0b7a1ebc35087790f32114425c84d68e77133443042fb90ea0ab417d884d11d10bee43a82ad004e00544b68ff70362049c19682ad002a06c4013812710ae0414188835b09f20bec41781ef17ba15761d683af200e22b44428775113d0bee42b835b09f20eb41d7855d05f6209c0f783970eba1c3480388ad10f61dd443f455d90ae0d6c27c873f0e761c343aa87610aba20c445688370d920e622aec35b09f21a3c2ae851f106622ac456c1ef02c60632418c35b10ae260c44f88ad10fe0bec39d87550ec21e6c455852d1061260e1d683af0eea14841bf496f8b0e15d42c1857d102a227c4538661205d25b643a82ad0b0e009c4b7896d054e19741c2496d90ea0eac1d7886112c225cc165896c92e70eac1d78e83097239e24b7c1b11fed25b672d84b91cbd25861d583af1b8a12e46e048e99fee009c00a88e890eb3fdc0d88875112e048400e801500d5225e0138015024e213443948758b0e009c00a889705be455415384cb10ea0cb43218168912f225c1d583ad075e0f4c73a8dc11cee33f473c85a10c36404c838489787520eac1d78e6f097239aa447c4f907520ebc416888f112e12cc0f78163111204148a548eb83ba1b02474c1b1024d22ce321830887bf1dec1e883df1e41216e00e83a9002a0eb403480e1088a22cc42d48e7841600b403a908491cb082c2cd85d121de0892471cdeb1bf20f4470448db9d4a0f44754478b85a20b3c6d441d383a61e2a459d0e311663be42128d2491a70db442b48b3883a10dc69d48a987520eb422248a18d5e1a9432b416589f60592069c1fb01a522762948876912b0eac1d68800845f08ec1174891883a3caa43bc3a9075e12ba428c4cd100921361d583af026e1312424c64123b520ee36a855c901f181c4074811877e418c26590f4901f0eac1d680cb08c520062fd845a8f9307fc08d81b88f670a840c447a3865a428a0c8c19105e51e860ff90d883a70db40e9478b83a625cc899478397f23a623beceb11c220b0c77047398e720b4411747398e72358c15d8d548e730ae41698dc88e13134448246f38efa419a377cf9d036d1b9e27d89b68dbb018c84846bf810a103a2dfc5bf0c82451225ac4e709691a9e2358aa48d2b17ec2dd431786420c5c4dd46738c9a3c72337cda91abe0afc6b9465d8c8643f2061c395018602140f44649835a47ba23ac4751aa611d46a28475085234a2322c53b09ba12ca14fc335053e099230fc0c10ba9179624191ab0f661dbc24190e08b1b04d402d444d8c9a46021b2c365052e431487882fa86c7169478a42d989ca05e2138c5cb0c7d09be04385df04e1098e2718cf8847b186c676400b80161e3c249417f85aa05fa11dc2bf05a20b546b6422f845e0af41678e68845f362c15b8d7683cb190c5e840efa0560342047c35f206100160028c29011e07941c8837d0d6a1ab4348408f811e2c7c0028c29036608ba047c39505b22f54039823d171600b465f826f04761c7c379808f019e0e440f280051852098c2cd871b1f860a4430480ef0bc908ee11e8b8b197e08ec66242d9997e08f45c5802d0b36098c1378005185207941c88395175231fc1be8075084a19ec84c426f800a30a40f28391161508ee11d8fce84c70e441ca85d30ba22f545d48c7e847707941c883930c9108be0f28391000a0dec61441d392c225cc1b1896e800b074c5a881e507220e4c1ca8cc505a608f45c580310b3e001411287190e3a1c843e08cbf0d063ecc53d887714de2984652914317ea03a430e8335045d001611e8b8b03a62d4466282d306b6001405b86b50d5a19ec34a8263094e32920e9c005016e12b41c881e50726430c5fa8cc505760d6c35a86ad03a6076c65a86950d0a29ec544833506be2f544b68ba3037508be11d8bd483cb01140f081e503a6076c156822f17ea450c652826f196a0b64614844d16a2448c16d8b8b18223314129858d0b3e14f63f28721043d1136137822f17ea450c08284b085b308bc5fa914304de0b7c258426f845e2fd435686bb04de30a416b865684df33141178bf5228632941568005016e1ab435d8cbf0d0612b45a8826317160b6432b42638c36167c018823fa22a18d2117c22f171608f60028fcb016d08be1178c29055a0e441ca823d17aa2ea41378ba3197e31fc2e78b1f0b36109481d8683198908f61178c29008a0e441c98395066a27b429e8a0a845f44dc5a880e9045e2e2c01882ad0722331430e87b90b3e2e72117c6ad0d760b8c32b4005997e0014662421ba2520adc7be87191f9d03be33d837c800b16641d0839107260e540028bd5175231fc2e88ba3163e00bc3f380750ec61dac3b38f750f8208b422680ef16a2086c15682c105a62fd461482a50b02474210dc5d1008a086c5fa9143177e329210dc737041a187407487bd0dba08fc8b840ef8e42011410680ef1716448c5fa861d0f7a16c42d78c6916ae32ea077c39107263f3c15682bf0c89) (q (ReplayFast.packedGroup 6 0x215226dc3bb0ac2136c11988388ac3158442744db842a084c6d782191c46085c70e835102d60d4c32f84630666215441c886310460c6428281ef0bce136c345802d057e167c6b08fd68ac3086410a821706a60d4435791ca8a470c647ff888089a704dc90d43bb877620e2234c1b7024a0df21ddc46910ca19d42918215042e211c1dd85fd051202c40fd88550d9e134c1c690230f69134e10a82170bfa0a2405885bd09a61584814875d10ba1bec66d44d389f2085410b85fd051202c436785f303b21a8427c85890aee16142bf880910d613f443184632072214c04584d28d4302c42f981d90b1208642bb85850afe085c670885310121a8482c808b20711a861ad835d0f92212a34bccfb240233d233ac84707760a2c3fd4523908e0eec14584690b7a148c401846b0ff9148e42384690b7a1214237889a899333841bd44718da618521ddc8470b0a16f40108471081615dc009829301c221641dd879c890302d438242b39b8637441598d5c88e30a4c240852310d2211c33a84690b7a132442e8855104621ac43284710a16409a264c847017e070435e83950142080429284c88ceb0d6c2b0852523f9198609281b68a4712042918847017e07043e284630d621af435483950d2e0dec0508201099305b433040258b12009426484a50961198600d80130dde01aa240c0e1108e00842c285bd081e111c27c85350ac211a442385bd231a2154813886488d3211c2348481017e070435490368cab171c20f456186b61584300c8550bc7208c1af88528b87086410a821703ae07642294481908e11a424082928ac3086410b835106a6076435881c08903085410b85fd0db60a240e8903488d3211c10a821710b2158430085bd0b8640f446a88690bc611a46a387fb011a208a234c46909021ff22f1c5e310d5180605f9211038115862fe828903a215822f9c3250e0916f606586070381161e29a84468b070864109857d82420bba231c17708c50826104903e8aeb1804144455d802a02bc7e645538a6e35a2296c01501c241ca295c35506a217748ad451985020a3a26dc6c919560e6226bc6cf0e09119e00a86710cea359a026c5b10099118e10c82170cee0d62228c0cb01820a3220fc6cd1f310fae37c83ea882717d43ca43eb8eb60e5a053c6cf014d0ebe3c086e4875b1b4432a43ab8b6203ac02642918dae0a421d4c64306190e6e363855282cb119c0b240a79912371a011c5f523e1005600a885a803b0c548fb401590ee1cfc2968529003a008c00a8b5d014d0bee1b685e6820f07fc0da802783ae057200ed00d020e009c00e418f87c63bc20c5c3bf20cd0076454801d020e132c449402787520eac1d780270316063c21282fb1a45009e1d583af004e1d8420f8d4b097234ca00ec1070216007217dc4b91a39063e1d483ab075a0ebc3cc418b886e10740c5402787520eac1d78f0909723bca00ec3ab075a009c44a90a90a5a14a428b801d099e201440c88130ff20efc1f5808d1a59009e36c852d0a5614a428b801d099e2074402881f1032178c3b083eb1026203c816880b0be61fe200ec027003a008c00a84cf0a31062e1d583ad075e34b425c8d38820f2124083818b114e0d6c27c82fb114614b436c889d0a2e20bc445889f104e058c44c83eb0fe63d5c452879f21521c3c0c787fe85f70bec083818b06b613e42c385750b060ea42be83af10ae0e6c41884b3105e0414090855d102a1c2c3ab8fed107d0e6e42b81fd114e0d6c14a84f907520ebc4398983113e0e6c15a82c109661a8c0d8875d105e1c348e1439b913e229c4b78cd720160c4c43e418b86b613e41d483ad075e14dc295851f0a6612cc41788a3113e222c08281f102c6104c80186cf10ad041e26b882f05f613e41d583ad10ae041c453852b0a3e14cc451889f11161144367889903161cec3ff8369018221cc3e28462820f0a542c385750b0615f41b684db10e616f443e900b102a041c1cd909f0ab916f6364836d075a0ebc14b8313110a1e6c3ba875d0eae227c38687c30cc222b4160868889b70db41d483af09660bac08283110aba427c3cd44d785f613e429b852d0a6a148445388a31116227c418887310ae0eb41b5873b1132119c1f58d750562376a17dc8490b7a0bec4178535111614b44518537114e13e42c385750b060ea42be83af106221cc259811d102a215c1b5873b204a119c44c42fb8b7a1a8417d84d7004e0074011801509b614d444984cd0a31136e428883289af135c265883289af04747fb42fb8b7a1a8426d84cd105a0bec2de84d7104a20c441b880d10f204740ff81b510ae05ac1b0886e906f20c42c38027106e0a9c42b836b103e04740ff87a2906f25841688972906304947fb482d8b7a14dc412476187560eb41d787608d4314a429686a08ec33ccc25c8f168d4320b41d483ad0f39135e26b86a1083e1d820c5c51f113e058c27c808d08fe062c0828ff68b7b212417d83ad0e7e16f436c85290a56145c44588a7113e234c413889907d61fcc68988a5011a42a43ff4827901e40b444a886d0ffe17cc45245bd904e1cfc17d852b10ae133c2de48278e7e0bec26b86a10ec2107c28b852b0a52215c0bd888e8f333bdc25c8eea8ec30ea41d583af1d8a12e4760473f89b6212426588608e770eac1d6873b24161ffa39dd04b112a2292350c3ab075e) (ReplayFast.packedGroup 6 0x164624c90cf0a3e3e1a0e1c1631fa6070c3cd453d8b3e0b2c12c853d0b210d3e1a78178839f145c2af81cf219d005600a86dc84e3005413840d7802a035a09fc015027d182e00a860a8123005404840ed802a03b231fc015213502be00a80ae8c4b005431f4605802a3d8a2fcc0151acd16f600a920c8b1700548ba4589802a43ea0b3c01502cd02f600a80bc823f005408f4585802a1812099c0150265159e00a90b08a5f005468344df802a3ea226dc0151ec100a600a8028871700542c543078c4a137c252429980e60a62097c03122790076018838a80270eec13b828d0026007418c885480cb190432b401d8bf20074067830710a6004c022802106b60eec13b828f10aa04bc37288230da61f140f783970eb21d743aa873d0ea61cbc8798c1310be21742a5861f09b619ac03244db802a0fa42c485770b0a15fc43187cf0cca14bc26d8864860f00841ad83bb06e60dd4231882310d6218c42a81ef1112141417d868b02c61d743aa870d0ea61cbc0c69043182608560158772803b004c2fc804500420d6c1dd82770432085c4258315051e0a3442a812f06f60e1441186d30cda33840f781dd072e1d643aa873d0e5e0074609885f10ba391c032c6410d81004e10c801b042a004c42786d50ace0c1c7ff80650b7917e62fc83bb04661b5636a884e8dcb008409783808dab086410a832b11651b3612a8f4c8bf30eec1198219042a213c2b388b280cb0194097837b0041159e1968566860f0eec13b8219042a15fc10b83068acf0eec13b828d077609dc2b3812f051d159e00a83bb04ee00841478589043215dc10a833106f60e1432185f9061e078c2b346bd83ea4882183c307027a075c357835882c3058422246a383b623aa17ec57305f91a861ad87388ab707dc2ad469d8cd647aa111c2850445104e26584128d13462c010467586561eca331c02d0f59197e3678ac68c77019c5a4463980ce3102300c067193117ce0338c948bc7019c5e9455780ce2e12293c067163114960338c9a8a47019c63c451b80ce322a25dc067194111a60338c62871f019c64840c7802a09dc1dd80c686772ab425b42fd8af62af213dc4cf097509e690b84168447176478c40238996008a107d18f230507f6107872c82cb1214837416188961494207412f84020594010835b025e21ac0b081fd10b2028442a902709f213f4431846302da11a20fec165025e0584435802106b6141c8138854825f04bc0b0c20310c904be100816500420d6c097886b02c240a442a41618776086410a844d109e08cc02285890aee16142bf87590eba1d5438187530e5e304c42e80c10c3e0fa423b88ed10b220248108f7b10c6057c27e9040825f0584010835b0776217c4278233025e18ec42a902906320bf43ac416182ca00841ad822310aa07f4814875d0f6e153c435885302c20e6c23184fd10c5088e42a83330a9e05940b0802106b63fcc27c8201004221ac1be84fd0a0e218c42c812523a50596010835b07760a5c298809310aa219442e81fd20521b3c2fa80b90eba09e43db8233109e05848c6855682c3005410c8215089a16242bb85850afe0794909402184f605842de802101260a5a010c27b02c2161411180210816149c19d83bb10b2217443181651ff6219219dc219042e09ec8008852844705848ac827a839703047bf41619046058413d81cb200a16f20e5c7fb0432085c13d900110a6146c42a833b02c2058c2a083bb03da02cc13d838f0bc61bac0e585230eaa1cd43a5884f04460e5c37f869d05ee1f5a2f1c219042a17cc427844d10be04b42f145f38256178e41d88068a37058413d851b10c5148e1dd80b3071e086410a86eb0eaa0e5c18888b28a371b5428d433b86760d7c42a433b8432085c13d90010bc6220a184c06717e509fe27c869884f340a475d827e82c3058410c821704f64004300416190ca208c0f88219042e09ec800885302c20c2410a829704f2388c19d882304f60eec10a885520521d743aa87530e5e304c42e80c10b7a187c1f484db10c63d7442c85090a3e38da26dc4ff0fa109e642a8839205209e43ae438b857e4462184c219042e09ec80083bb04ee085442a886510720a3414785e30d9e387429182330eaa213c397844d04fa0c24415885c867b019c6134297877609dc146427b84f60cf41dd827710460a341dd827723fe0a3a13dc4db077609dc2c482190aee161410a857f10aa21ac41c885310ca1b241b081fd20521d643aa87030e5e16f4146827b1c46304c42e882b061211344278319052e23b4713884b065e2022184c01b0afe0f3213dc72f0776086400d82150afe08cc427844d04f609f442e83cd105509ee00a8219042a0eec119884f089a219429f85890aee16142bf827b071618e41878309025204d418888072426052a2f3c1ff2379148e10c8215073a0e6481481f50622210c291881a867b136c0bd882910d617cc10c821310aa214c43286c91112198c0b0850b0eba1d543ab870d0e861f0c8b985e7067917ce43584db02f620a41dd82770432084c42a88530d922224331875d0eaa1d5c38687430f860cf42de828d220613e480385e78d12041416082f1109509e61dd838f043208541198279109e11340f2885f100e150c86345bd877609dc14744db90d6086410b835102d6136c4114561805e44b226dc4db06da))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c88e41e388f631920eec175094e0fd20eac76103ba075414a82ad02ea0fd40f181e717ee2d5407a81b10072455a0f3c1e303ce15348888b570b1e2d120f3c1dd03aa0a54156817507ea152c2a681b1007205648aa84ad17d60f4c5d38bec83c7078c082911109660774156817507ea2b642998535070907760f381dd173630cc88882cf19920f245b041e783ce30ac0f3911103ba2dcc16a8b3f02ea0fd42a68b57184212b41e98c1e83cf44440ee82d103ce2de45c7854d0e75079e16882d30a8e2cc20f1c17507ea123425483b283bb0ab475341d5882a0ab460c81d518020b441698b6f0b4a2cea0eac415182e105460c876116de0b5459d817507ea0ab435c829517c2078c0ea830d21860ccc0d884ad180e15242a58bfd181e2e9415b8bc50b3e444430d854d0ed22c3401f901f18162d5c0fe85b11811075620a8231201e05d41fa8c190ec22dbc16a8b3b03ce078c0ea81dd182212b41e98c06856f105460c876116de0b5459d829517c20ab40f186b90682430c897830d0b021f8214ac415052a0aec15c82b716c21304888429586c60b0461983630582105460c8363222233ac08282950ee50d8e14a8415076e0d8c59d877319d644421b1c41522220f3c1b187b716dd0d8e0ba83f522220f3c0d882ad06c62e3c0ac84ad16f21c5431ac00d2175151e0ba84ad07e9130660c836317350f3e0ba83f503620a5420a82ad057e30646648635095a317c26087b323de00641e783d318ed13060ba83f5095a317c2d081b10a8e15243ba853b0cf6337c21b87e70eca3f0c5b584c117bd1dd60ba83f5036214cc8a84635857e10540ac8c18876f10546008b3f076e18d45b94761a2220ab47c14715879e1c5220ac31108291cee5ab871587a62df21e4c17507ea12b462f83d307911ace5418a8509fa2a222cec2df0b391aae39d850b09fa259a17bc2f709e10f3e2a5854d0b6e0f3a0bac175082b1ae420a458f87ae2d2a20ac6ab0cad049e01c8126876f163c61982b717fd05d60ba914703aa13e420a8175222212dc7f083b70f4644ea31ac363222118b661b83d7188516b60168cec8b1f0afc1688be487e7056403643b38a92152c3b98bfd0eea2d3a0bad111076605d41e4c47b18ed05d61d987150792444420a84110b3e16b431a847b168a31cc255868118ce186c31687dd0fbe3dd43c38fc30b1e318426a800987e600240ba458fa08e163c5e78115162918d623d8c368b5b0ecc88885ad0d0211ec63945ad882a104438a859f238a1d9c3e083b10766444427c83f7095e3f8c23d8bec87ef167c15f88ae87671c541e485ad0d661d841d184f9095e0fdc2468fe30c2e18d42d88bbd17562e8401a82bf076518d62cf820b082a10443c691c518b22fac15f86350fba1ef42e885d3187a411c5e6478d8b3e082c3b187670f7a1f0431a82bf0fa217442e987fb208e2f0a3b0c7c307921c542d683a30416105420884f91782337c62f85b1125647143b183f70c2e1d82359c7c307921c542d683a30416105420884f907ee185c359892b0d022f0462f85b1238a1d8c3b0c7bd0ba2174c5ef46b387921c542d68c5907a6330a2d6c5ad0fae330a2d6c20b0b361aac35984f90d221ff41d185490a9a1a043b08bb516aa16c42558ca90c361e34574841508221eb48238bd70ba616b23c6c5470a96153457a914915c51d862a3854b0a921d845788af509fe15442688985126a04745a547618a8e153426583bf15d51c561e491110f862d945988b9b172e1a043e78597082a10443b087ff041a1e321e4d1110f86105420887f317362d945cb8597041a1a043ff87c90e2a2e041e48b7d0f1b0e8c2d885ac8e2b2e6c3e4820d172e1e3438a47c98c3618743e48b888f1b16c43b0c47b16f91c561d287ff1736165c38a87bd0f1a1f743e687ef17123f8c3b047ff8ba2174c5c0904716d11fce3f9859b0b3e337a3f9d1110fe611ec63b87fd99920f5c65147f385aa44443f987f98d021fe431b47fb8a9615245f78bfd18f91fe616a803122291fce661847b18e61f5e1eb8c9c8fa3152c2a48bfb17fa32ba3e7c6170c3631445c447c99fc62db232cc2c10cb11f0e888836309f23f2c25b47b785d216923d9cb2d057e2c222d2d08b0b4a44423d6cc8309aa32a23cfc9d109fa27323cdc01700d11e063cc897d09fa25e220ac4150a8e28e427c8fd10a9210543c0479989fe142c56b47958e7e2a4a3c0ca3709fa28f23baccb305aa2e223b9c76116c22cc415f8b388ec345bc5ff82bd17350fde1fb84b6885b1cec55344158ec21054216842118f51056642841519391d862a4854d1ebe1d84593842f19391d86216843916351d5e2998ff88e97141c3f644b589c612d21e0c4fb078119de49388f306c223d2339c037215d19263398ead218101be0d3806e853f18742cb86830ba618d43ee8f7d0e6e0a7a2cec0f50c910ece2ce84330d023ed41d9435782ee19dc1ab835504de06fc3ba473f951e2a442808aa08e7725a42828aa08e730b546b547358cd646da396c1ff2072047401341c38a0a070a387c4c11eda446a385c01310711c16368869c8dff19ac25090bd00511bee10080a10a6a1bbe31f81b68d631a9435884670c291bae7f285b922211b966f282c11b7d032606480288dbb14cc34c46d5813e4652332c1ff03ae06d404c809f09b5179e290816d0bcd) (q (ReplayFast.packedGroup 6 0x74c1d98005185a154461240fb817a00a4252809b01220ffc04440bb80d61ec40f286fb040a03ec4508657020a047c08b86c30d5a02ec85e84df02be05cc04185850d621b7c0e981ef073a1d74386818d0d562a6c5538a6100462a7a36fca85150229fc52d81f100450d9603586fb06fe0e441b2811f017618ae0b984de86cb0dfc1c88b5709a6081425880fb0ca20d921c4c03d00d600942dc81e509ea2b64595857f0df61a247c185b30af608145ab85c507621f0c25684410a52147421d838902a618ac1bf83910e860eca315c06b02a616e40f28b5709a615ec102862b054e0a940b7867387221d22315cf830afe03743158391093e07a2315c5b31f920ecc38880048713134c10280cf02ba22840eb8131054e0e141aa8729071218ac7328e8f1dc219cc6c2438987121b7a394c7470e520e2474847479cfa367c7a286731d511b7e39483d71d1913d601e8ad9165601ac012857f0df61a247c185b50b7215ec1028b5709ea1f0c256851d0e8e1fd40ae8131054e1b7a3a3c06b02a616d42dc85b30af60794328874703fa0e44152837f045d1d1e2bd82050d6a3f243a382a701fa1d2606e81e88e8f1ad4117874381ba0d240f440fb914203ea37dc11d0df513d627a86891f0600942dc803d00d62d5c0ac84b103ca06fc36fc23b0cdd0d9636f83648cdf19bc16a82bd1d0913d601285b50afe15ec595803d00d62d5c56c820509a6228432b86ad01f6047c0a7809b017607a4042844681f712c40ae80fb094a075c26d83ff09e91cd639a82c9056235c239acd7d057a3972394c773157e0c64536846d14d11ac649c896312be25ac4b2895d0e5225a2344cb2b007a2b64012857f00d6048437d85b50b7215ec10285a30d120cbc88590fd026220d43c682ef07020d042c2828e8d13172401244e78d063ce46a78f45046e386224fc173080b05bc014436581ba079a012c5a30b9a184401e806b1656168c2e68ad916ae03747b8828b20a207941b2843b040a134c36b8405111a160c358864f02b2054c2588025093e1cd41fe84e70d1217e2012c4b103ce00941c886b5000a1bec1bd86910c561cce6188b3d16e200745f146b19142195c34886890d7618941fe840103ce047c2584583837e12c40ac81170cae18f4153440582420cbc88582ef0b0612c432b8bfd0c4a101426d4365807a01ac2d185cd1656081436b8ad9051641440f28f7101c22d5c269888d0b8a0ec422387c3094e12b428e853506ca07840a981311142195c31e86b105de160c143862509b609ac2de46b18262075c1c28689054e0d542de82af04ba0e24358873320ae29745358a95153a104c550473394c629e452c8a75082629da358c7490e661ac454b827d14bd1ac63a187550e8e1e4c8148a8114fe418c53243658dae134c0a285c5221605741c283110c9e00841b284c10d6218841c28389043a08ec1f2ca050996280a11dcd6f07ae407210ec21d1dca377c11d8a0087131a840e9862b14ca29fc1c48a8086cb0e141c8800506ca0f942c082a50e2318ac6188b0f184a30bc5b88c23047608da315c6a106ce074c2658a8087cb011435a8391070a00842fc862b0546039c388836709960f92388cc31161e2cf4617817f16e10f96509823313e50d961b284cb13410d964ed89b9138227944ef836513850efe2d183c5007a1e021c4c3bf20c21db41f2416388d6271c4ec88ff13a624f4267877f06220c6c1d489be817325044e489ab120227544ed89df0712133c09680b9077e058c1f2876f0e211f2645c846f090a27523e1c53315b11196208846508f228cc8548a42828f3a640a38d8c8ef73bb43bd47b7a196221a3d9c393026a07a23d6c20108f517960fb85e48f43081405f81e88dcb08bc3728d588f1b0484179883504891c9612d87250e451e0620b91b48eeb039406e80872022005403583c902ee3f623b9c773090611b445d841713a91dce4f188bd08d6105c4eb47698bbe085c31247659fe211123b0c4a5018e02440f4473b8682350a38ac13702b91ba62d091c48b0b1614360c0c705110bde140826e856b0ad417b45ff83b239847ac85ff08c11ae60ca81e88b4b00e42d246738b3e0af4018912122721f94390907e8c5b166c10f417582ea19ca2aec1750ab918860ba8cfe8b4b05d48d140c382ea030a2c7c1750f4102060ba8080850f05d4143456782ea321a2a6c17522fd152e0ba8fc68a9305d4310454782ea3fd21e5c1750795137e0ba8f9c898305d47e6449382ea423223dc17521b110560ba90e487eb05d42b343cf82ea423a1e4c1750fb50ede0ba87f0876705d47d3436382ea137a186c1750dd103c60ba80f0856f05d455441fd82ea1b020f4c17503d1079e0ba8621233d078e312865683bb262c3c041d582ea09bc05f8bad010e085c0f4803d0fb6136c035417582ea07542a5854d07a20f745d38c6c83ab324c0ea81e3222107561e98174822308cc0884175856e05d41fa830d088210ec0ea81fd1f962e3a0ead111056e0c340ba83f503ba10ec220883507ae424c0ea8c73162a41b411b915283bb0adc6518c9d1926165c0f381dd1919079e15b8ca30c3605d41fa909318ca12e42568b4b01d6079c249430d856e2b6488842b7856e313215ccfcf005a449a15bc54d0a962e9c31642958af615cc2e641fd83aa330c6418b21046e324a0f3c61b03aa) (ReplayFast.packedGroup 6 0x9d63c5866f0686361c16a8ee4843b0ffc10a821d06860d2411cc3b305dd08761ff82f305e20d341d94215940a11ac50040ff9b4e3d546a68f371ea6385c07583a50b3e0b5447340bb81f62d5c004805100ce486c56c843b0a6a14a422084ad094e1f0c2d183ff00a6013c00c83c901ca01b40a2815b03ca09d441a8293051a184c1448239070a0d9c15780bb01fe085410e8eb91c92094c70b421d89ce087207fcf451b3e3cec6a08f4301fe382213ac5a30012014c07d83c901ca01b40ad81e516ae0144033921b15b214d429484ad0f860ffc0278019106a0a4c1468613051208e413a836789260a9a13ac385055e0f9211cc57d05e6124c0eac3410555061e7078117009a37d207dcb5700120144033921b15b210ec29a852908821f0c2088bb9000a1ab41c986bb019e018432b8331055a03ea0afcc9f17e22e0c00e8b4681f70e4441a838101f6308c5878c2f002a2dc207dc36709a2132c33b893480cf03ec072800900ce0f24356901b0d6a0e44070805116ae2b6490d84470d2220d40ea823921fe057c1b38187162e2c8c594846b0d0a29120afc6b50d5a1a441c98395186230b4617868102bd08e61be86610701061e35a86ad0d220e441c98395019e10441ad90ff0472061c0af894d06c2252a11cccd117b233345c882d100e60ae20f3c46d08d62bea088c46d12fd02e605c846d0d4d02e654c8483152d019e2d1806701f600240ed80e107fe014c027801b15b200f422387750471019e0ed80fb01c2002400b8ad9088e019c26084ed0755019e07d800900a60a2c56c80e1088e0fa441a861303ce1ec45ab8051243601842d183ff0032006c2e283b10d5e3fe41e5864f0c7a18941fe80b9032e019a05cc275054e0494033c15f0222019c47b80b902c611ac4f88a2706a2284205cc8f7017227d45168351142909d617582af13f227f44f4899504ea28120f3c0fb01c2168c1ff800900a2006400d8b5715b2079c90d863d0c4a111c209c4b107fa12921ffc61123e5079e07d80e10012014400c8b5715b2168c0f386130b9a486c2bd84b1094a13a422341e783b603ec0708009002e2b640fe81e7088e0eae2ed840e83cf076c0fe84ed088d03ee0048051009e2d5c03682930c26184407d83f302b6486c258864f07fe076c1d581e687ff01b407d815b007a0e8a1d5c4eb0d450e8e5dc854686cb048417640fb852601b4004805300a2013c00b8ad90b4603ec0ae81ff06ca0a321c4c75706c50d9630886130512434422387690cad0d4611986c906323bec1cf4275863208cc39240fb8526184c07d8656842b0854575846f11dd085624288e08223057c08890ed1e3638fc7558e2b1c15044650a89a5148204444fa415f949629144fb8a550826286207dc0090036168c312806d023a014c027801715b242d414684470ed215d205dc9b5136626b44dc8811116d025603a81830056025437880028123182c0f340258722119c0fe401580ea0ae2004c0250b6a00f40358b57001242fc255815f01762b64595857f0d123e0c2bd80e1019e1044223801517322c145c88b95175a2d9c59786810b2e425a00ac0dd00d6081420a877501f50026004815f01761a247c180250afe15e4595803d00d62b645c380148013057c05d86891f0600245c8848d004a15fc2bc8b2b007a01ac56c801581c2037422380150d7e0242004c0090746057c05d803d15b22cac012857f0d1216ac2bc80e1091a3e0c035844701ba00542079011010a02440228b67041a2e542e98b990c360852048c4df0961005604884f307fe1ad400a400982be02ec01e8ad9165601ac012857f0df61a247c185b50b7216ac5ab8b7b1bfe37ec6d9820d001237cc21e8cf3040e37f413a8df7074e186c10a85d30eea36e2004cf831b6608346ff803d15b201ac20880091bf909d66fa84ab1ab637e40c1855112d208ec0f281be80130e941f48dfb0ba200246fb90bf042a18746e08d4320662ff210ac5970f7a1f7488340098b2e17441d284d50c361efc2b687771eee00220afc0bb15b22cac01286891f0616e42d580cf16ae129c25684410876045c0af818c83a7074c10a804d81d60e942e8827507ae384467a804d1b6909d62e880eb074a36dc67b8e19009b01d4015861b0b2e01320e9ce0707ae384a0afc15f03a5085670b83d71c1d074e1d28dff19e637f46fb8db30c36165c01587130ba2083483a415f874a057c7088cf51c1e381c6da861b0b2e01d401585d10755057e22783d702bd06367028e0107ae37ca0afccf7042a385a08bcd5d1abe0f5c6ad40bb804a172405d40ff81d605fa05dc4f5071200f403580250b6a2d5c2698ad9165615fc37d86890af615e410285a3017643f40ac815309621bfc252801f01fe103c08b913103d203642234117807a01ac01285b521fa0564258857b16ae134c2bf8ad90dfe129407f81531656155435a87a1051d02ee03585b50b7207945ab84d30b6615fc2bd820506ca02ec0ac81530ca212c42c18117072a02fc20a8760822f1ec403585b903ca2d5c269857f0df61ac408b8a87150a1b2c36f411780d615fc37d85b903ca1ec435883110b8a07bc08b8a9714be2a942fa846d083d045e035857f0df6054c5ab84d30af615e410281170ad6057c05e8029094a07a435a90bc82bf007c3398274822f16cc2bf857b01f603fc25083511f92))) (q (ReplayFast.packedGroup 6 0x1b5c10288350c221c2c4d78657114209c410683810afa04841a08ad905f21782106c373023619cc0ae41b78dae0244032828b02be184436b80910e1626bc32b88a104e206dc1c081778516039406e85bf2362417c41591fb059a10640bb84090bc106de32b88a1135e08041b980810bc2080406e85bf20be17fc166415f812202de36b8ab10c29024638581b701220cbc1bd86b5160502460db809121521b4c385820d06621f1417282e305ae11c42e5864f015e19442b1815f016e14cc51940b79056001435f8679016d06de04883790e16083419882010e1603840b381590a6e06da106c3930c8615748bb409181221bac38583810722081406e80630d120832378c19b01c51bae048832f06fa081406e815308f5024604886bf10560024581409181220384385844b0a6a1baa376c6151ed6235a375c6d707021ad4580409181222b64581409181220e0438586b50dae1baa35ac6d70c22193c01244bf8d2a1852048d0a901ba038407291b906221c2c36b86eb0c22172c32780250b920df417282d7097e20ac04891dd243604a40f084b50f3a2434512906914710246519815f012212ca25fc6d721522d5c201861f097e1c1c25a80b7000a19e61ee815e896b07f42a484b50cf112fe0f084bf11be07f427186b48dd7185434a818e8dc3243451a812d121a1af451243e5806e45741f28028869b0d340f441bb804206ec0de80390c7d1b7e27d8509127d0fee28383fa834b0084030806302ce03b40dd8159029e069432d46c382561af21a4c6c3203a0d2454286bd12411b0e3b886bd156515b625b84b3033e138429d42cd87920b32286c38507020a842b643fb8a1a25021efc3fb0c3d063e3bd818f07be3bbc1ec8f0a831f488c1eb818e8d7f00f45a146b58a7606c425946b19c52373412a8e9e8d5b095c12c8db08d4f479c755842b1a110226044863f02e60e02312c62500491a8e078841509651a461c0838505420d62344c06102ce127e24f83808d0b0f240f4815322b919e62ed86788803192420082710cad192626d802901e205722fac5f51de60f5c78645f587ba0f4479145eb8bd60f5c1ee8d1c89cf17d41eb83dd1bcd0c368418de882871934324830d067d04f61c9838b09ce124c09e408184da050c040467793ca21c44e5423987220d0411c46458106162217cc4b70c8a0dd417c405f889a017c860467382620a1c1774307860e12ca338c247005119be36986928693029c48e9015151103ee1a480fb05963692330c4e720b907460ef81d102b909ce0418272854b0d04152858122f517461c285d1070119462e4802506c60e02325c2a10701024604881fc8c8f264428584fd131115461c881fd061a15422facdeb07a237e21f2c4db07c9106620c80808bd3189432945d185ae0d622dac0f906cd05d601b8def02e9050e00b81428b630fec7bf4585840206da275c68d09d504262ca81088583375c6de82c11aad11261a28fd90702067c22445838c860cac1d6457f8da20f2a2b6c32920b915ae375824e8aa319c41c544f59bd20f8c6f644f3897e07a2276c4dd202113ae34781fc89cf192c323838a89ab09dc1dd839504ce0d1426d81e88973176c0fe4143803e050a20cc34503d108de11b8d0e836b07fc0da43d58832489476e83d51d95043e7cf810e894717a43ce444f87e21abc1d6441380fa14ac136407b80f602921fec16b23d90fc6368869287cb05bc0f441d983b207440dc43a5835206740f4434981f63572166c14303d109d674a82d51af1045e08b8ee0847b18941b1423787a22d5c688421d82b6054c2a5420d82a607a20e9c2cd1bc9063607a802881c7038c06d81e8830f1bb45d741638c160eaa07fc1e30b02104a026c4db1ef1006e026801a81f70b241668e1081771a1c3428f50809b41ac2378a408037231c464400b82c62692004cad900ce14740048019002e14d405d817901f62d5c028921b087614a422084ad094e1f0c2d183ff00a6013c00d804b106a03fc005804d030e06341eb8f3e831b06340e983d71b39074e16a81d2831b366c16a8e02830f08341eb818d203a061c6d283431cc5083611d84b906960a244f983d7147e254c52587b7148d06361eb901d030e0d0c496411785aa3612026c3ff1ade0d2c1a682890bc21894260828e8017168c5ab80090096014c03384a7095a2b6422085290876014490d80fb0176147400c80170a6a05e441a80ff0822013408b818d001634cc1eb8d46831b3cbc1eb8f1680170e9c0058f251b2a37f42cf80eb11cd002e03a83a707ae12e40c38da31ea2082c01680eb0c36002a08bcb571e7a0f5c78f404d843a045c0c6804d1c0e0f5c6fb404d874a0ccc075804d1bfe36cc67983f1041a00ac03a8dd90dc20d143958fd71b71087610e823d074e08dc6cc8d931aca339c6d285b1005a186c4724237846e0f5c6724237846e0f5c6c8423d9b3a33a411b8d9a843b073410e823d0062166c19982250e323df413a8f351a7200747eb8e7b0696395213ac23707ae34ba11ecf271a7e00541f280cf221601b210ec03101d6087413a823d1e6109d62cd80eb074e00c4112871904ea1d3c25183d71d920d14729427587ae34b210ec21d046e0f5c11e8d34843b166c1d388e7047a352207fc0ff0692166c13a821d1b3e3cec6a08f2901d60e9c47343499abe37e4702804d1c25) (q (ReplayFast.packedGroup 6 0x1b1c30986110b8a1c2c30f882b07d20ef41f38477144a083481086251456286c27e86c50dc60e6a082cb03000a1c2c0a4810482ff19b4337414986b604f6057866e820b0014082813b027a134436783250292453c053818508d611dc4ad894f12a240848764105960600141ad870b020a0c9418f831902fe2414483846707f9041658186130c221714002870b0516064c0fa810513ea29541b08351143e285423383ca820b064c10086130c2200141ad870b0d9e13448a78105014e13e44158477080619041e18025067202840dd41938c261844002870b122a05fc0c980250c820112119c325014d08be02284cf148d04a60fb846b0046156c51487af045e04a20edc915121e11ac053410586b6453c05384f91466028487f8f5b03b604120c9c35b122a05fc8a7816b09f243fc0c9422f846208cc7578a0c83272464283890c82ff24641b089088277412452a410584020d6c07080dd03d205b409d914f09f2244c0de8105029104ee48a813b14a905de4a9836d149504ee1b5836d0d920d845028957029204ec50f413d92320db4478413b820a436a094c72f182502061b5836912b5011626584d112210016145812920a205dc0408045133600140f2899702760c4c3c68994827705dc85489a5025220d402280dd01c2001414580cf1d1e3404749822f1b9611dc56c80090b36064c1ef90ab1c99020602280e102ee266c002870b051623e436b82710252184482885cb0b9246c4748831b132e190c1e5813d0c0a176c01e8445010104a605b804582ee266c02290a9134a40a43ac873d02b20a2c094905106221c2c0f2832f0c9e1ad44cb8995046e26642699203134104a607080e502ee0014385812902b2018403190a901da269449d8177133642a44d286cf0516264c09d882b09a6267c01189a082530c440bb899b11f204a435f823d0d7a1b0c096899721822682094c17713360c4447c81f5072e1d54397826b01ba039400286d720be0f5411e85bf0d2a1af43618129132e0c3c1c9832b07960d342a6417782fe172c36b81770e16092456c8009041a078a124c00502fe20d40bb822f05164144124806709ce094c71a8e3107a638ba124c1770b7e08ee36b8656845f3a3c74583dd1d2105fe0bb80b68287050c7714177808a42a4196832f028a1b5c002870b01c2056475381770c22193c35a82371056002403384e70bd617d410a822f054618840738c3102fe2cf211bc5c90b963a9c03180050e162d5c2018fe90c3e06fc11b8ad9041a478a11bc7330c221b5c2ae84b482ef0a2c12480051dc638cc09d814387c60f5c767413b8dae12fa048c16f0b11011658190a90e161ad42e4864f0b96184436b8311051603940709051106a46c482f80450662050c1c983cb080615742a6860b10560c3c1d580090252075c222879d07ea0d2411d89fe808b0a2c38586b5236209b441a80e12152172432785cb0c221b5c00280cf055a0cac022882b0012019c11b8a330bea139c23284450572058c0398bc70765019e76c8ecb07a63b0a022d05f08060154035803905e20a1c8a0813a801727f4504877f128d00160bb800b008a26544cd80910dae42a44d290290eaa1cbc13581e5132e0c4c05b82d9014e001423b806713390b662658065134105de022899b001623e4048828b0dae05dc138c23d11f109ae1458271132508f62688189a15226920bbc9950642039406e86c30d7a265c09483930312109c0f484930fa9057e2648384808b057c0058091008a05dc11e80678b92172c308870b0712019a0bbc15f0122002c0228177047b1aec1c890fd06f905de56c806300c2037407285c90b96184436b870b00ce08f41b185810c823fe4324801f0d3a14dc252837b0c5612ca033c28b20a20794031806101ba03942e586110dae1c2c344837d03d2119c31286490b6a09ac8c440458b92172c30886d70e160a2c82f80450c8604f40128558808b0384022817707220df41bd85390126019c2254177a0be037407285c90b961844385838905b101167c18177072201141be837b0a62024c5198c0d04a62e0a0bbd05f01ba03942e485cb0c221c2c16c80af047a0d8c32082cd02ee0dec0cf8ff885b31b5c1c2837d02d6009432082cc84e308c47568c131056267a125c79d088a26720dbc7b3010a16220c3c63f093d03fe68684391d79002e04886d702be184400588a107950206070904f0f3a0794757899d144a243419286e08017002c0af80910e1602bc2b1837906ea184436b90fd135e09c43208081106a018410280dd00c6192400f82870af90206145861101ca03748d8905f01020b3416c85e0801742a40af85c9012206dc07f800b00c20f34415824b07020e440048061040a1b5c38580e101ba018c0c3424b80c2081436b870b0142046c0ae80dd00c600240f081878802111207fc6d700c9002e0db828b02be092c2e485cb0c221b5c15680910e1603fc1c083330aa2189431e820d0012002a04bc99b11f20c6c4cb400b878e173c20880cf01c2458c82f876523f6025c0c3800b1dfe2fe4704400b8016139c5fc8d36830f374c5fc8e9a812f025c17c8187061a2fe41298e38830f139c2f583d7005a094c0c38e1e85f30b8c3c1830c85c70f741eb8e96841b0fe430f40ff836e057c2e586d701221c2c10080a10a6a432409280ff088d06de048815f036e) (ReplayFast.packedGroup 6 0x15b20b0c331008a0b940368b5d000a0a3c07280dd01c2417c8d8922721a6076c320921b0986475c0eb803d02c206ec17e82d90ba1076e0368005051e434c02280e501ba038482f82cd03b609c401e907722760a2413983450ae2177c1c08587227d076e03680dd008a039482f833105ca2d7407091b102c208bc1e34045866201b4002828f01ca037482f804500aa1afc75a828500d60a2401c82f1096645041a5811189e60b32022c33100da2d74002828f01ca417c8d892270622434c13e803d005201441e4921b00da039406e80e1000a01140ed90e9046a044413d423592ee11ec730823484fb0cc40368005051e434c5ae80e501ba038482f91b1244e09f4320921b0986475c0eb80390daa06ec10682d9081109f615682cd008a09f411b82db053909ee13d81da82230444094865f23510bf6225844509c60eaa150c3bd0662001414482ff0602046c1eb8a07132a24141508a04850b391c2dd416185ca0cac0368005051e039406e80e10622436c1428eb50cd246c48c990e702c10a160368005051e46c418890d302c2347c14283b3031d058603680dd01c200148d8840902c2102c3ce82fc86d71b443338287076e07f4144864106960b3214ec8e317f23c3c73883e71a4906ee25984b70a7606ec1df419983320fd20f3c3e11c19044655f811106da079c5768bdb15d509f6178827d06d508d611a829c885f2abc55d836115b910ae3668e42884f0b448a64117822e37721c3c7eb070e13dc78884311a4d031e063857488333d1c71f82551c15103e72282551e9d0a7651e8a25053a1b82204c5791fce15d2200cd651b4209546ae41ab83560a4a1fec005051d0f9e30e85ac87bf03e429743d78d421b9214dccf105350f5627584b687971bb422241aba09a0a320cfc1ab033e07a21b5c4b706d612ca1e3c4b7096615b429d83bf89320b320cdc2190c7d03f60d3819b03d103e607c80fc871305b41c443af8686067c1bf43898a4216121aec35d07110e6e4fe8905064a26521c4c91f064a29f21b7c4b3096e093426e907a86d71384252436386ae1032191c323063e242a1afc323063e0c54491429b9bd20a6c67a435d86460c7c49443578bae12e21a8d1ad11f10d3635f827086932e9c8a2860303950cfe07a920e847b434c11e4097921a38ec4ce400b8016025a19cc917064a269a19bc5790ae216043b2430f8af215c42e6430da36244ec0d2400b8016283418e890a860f0bcc32582ee83b7076c485427ba1d21af45068a2f144e09ec51442fd921a28ec507900914710be65128a39147a1a1c3f642e38d5e1a9432942d9888a13b422542bb82960eca088c981022226320c4c18913790ae62a78646804b1b5c012429f85760a7a12fc07904bd03b601080ec83c307842da42a189a21792145c5090f3109f62c082fc84e30efc004426b872a1e8212fc0170acd0976326833e84930b3c1688d82847b1044251423784be3c346a6842b1e8508be1068581067503ee07d9104841b1114207851d089507d6007879a831316a40c441bb8a76138425941a5a3d218120bbc6a702ee10bc68140fd81fa07a20c9c8db1d3506264948319124905fe1718e9907a63a8a0bbc6a71d390056212801482970c1c25b414986d626a209ed0511d5e100a09dca0902ee27f2095ca2313f5020604091e1146104a609d8a2c813f021420440998132027c014411b870a1eb41be4105a1820112049c70914090116022822f1229002e1928319120d0016002835b0016266c0948093023626a409e835b0e1614b4082899502d647d2049c00b133600141ad88f9029226a409e800b029226a44cd828b132600142988093134a267c095899506ba0c844cc87231fba08343aa412b8016266c0a489a90a62269436781f502520e4c002835b0e1604ac1cf8311089e190c2ae412b801605244d4899b03ea04a43ae87550e5e09ac095812d13420cac75741498252002c4cd828b000a0d6c1b5836d06c2265449b8999040205ac150852b21b904a60058189001600144cd8129023626a41ad813d001600144cd8129023626a44cb828b13260d6c049899f032626541ae831313321c8c7ed83570eba26741d789a2823708141ad870b06d60db41b08995126e266408d839102d619940d24129801604a40a4900513510526005899b000a0db48ff8936827b24dc1af817f133104ae145800b13260014049899f04fa2c1c12e833723f104a600589a5132e23e4095899b0636002c4cd87230eb21c0c0fa823d0295002e854800a820b081406e87b2801700141ad870b001604f4005800506b604a2005c00b020a06ec4fe800506b61c2c518836f029225320ddc1bb0009083612e9208834b038c86d41938e1614b2005c00506b61c2c005813d020a00140d28081032606ee1ad8184834b0414002835b0e16052608e80e102ce06d2005c00506b6002c094d1770d5e19ba005c6d7020a001409481490015064e504817786da251a005c08102760d6c0bb800b030b0cbc3c6417786220c6432d8643238d0526002813b09962ddc0bb412986b6081407080dd034904168548b03000a0d6c3858105025204f45184129820a28b4363890b03ee0a2c4f78b032336061418881290292289a0c2c105145a466c4858b030d8e07dc14589ef0b8a0524513846b00461bcc8e78a29077a430450641498b96)))) (q (q (ReplayFast.packedGroup 6 0xefc327832d052a081406e80830d4616cc7238f970949025619680130042054c0ac910f20ee020e00e84b3077e081400280dd01061a8c0f487f701361622009c15302b20074102800500260cbc1bd8385065a193c1c884b3096e13ac0df822323e6057c2bb80908027018c0a9820500260ca41c980dd020a07a42e180c48027054c0ac801d0026036425b84b3020614ec1c083910129040e0ac801d096e1f14347868d076e04440a9801d040a001406e8105051a1a8c0f481c10c89036600e838522ee16fc0c7401380c601840a981590622007425b84b3050a1474246801301b1027e272809e819314ec06440c586f60d140b78173068619c4229401d800a061c00e8244817b0414166815e803b0384031806102a6007405e819b018902f60318205003a04740308153036e44fc2bb81670dde129c08180bd022207a20dbc70b0df503f608880fc82c3101c2de408989b6163428c8579080e022200ec159003904ae1eb8355169903ae0c18514803b3f2c1978161000a061c00e82e307e100760028187221e00742538fab02c200840a9832d20ee03ac06e858b16ba14ea075c021000a061c2538205019e10ec29484410692072c06e81e9012203e41eb80b901d604ac1b7836a82c30cbc0028161030f168c1ba4161865a00740318061040a0014887907705c60e14347856b06f6037408284d505190076197801c8027004c410883d1082070c422408380c6018410280dd020a10540f48589094a020c2bd824f0d8103660c380c584d6041202fc063040a127405e85891ef606dc0b98d4304ba117c02f409588c60efa00ec4b102a60cb410383ab004202542d183b50d32443c17183bf03ba007204dc08305190256258832d037e0124188815307560f5c010820700c601841028145000a44fc1ba910f20ee0b8c2aa83bf0136036424e8589017a03147bd80b902e60214095809481b306fc02483d7000a0ae400e409b81b2026c34282d3082a05e200ec1bf0092018c0308161025600720b0c02102c204121dfc20509421fa42c4401d9dce37846c4801d1ccd0eae1df85a307550b4e06c854b05a50efe002837507570b8c2b1838486eb25c4138436f87b63b2a048c17301210ae621683ab0d660ae42658bda86d73b5c7748de3002a346a1b3c37506cd0d461a887950e7e13ec551421987f60dac4a141dd843207744bd898f0a02261a1b6ca7d1aea2a421b5c50913c903ae0758ed884af095c70642af86c20b1c157839109250b262e582c886c341540e9428b92660db210cc28b06d5063610c818c8113005c04442d387220f92164c6d70c4906de10281b6858f074c8d282ae858b28244a3850b1409048e0918119005109268b491ee811b02344ce422f952629f41b08a7283a708bc164824903a63562124c2c7058a358a117c22f0492375c1698d5684eb09d43be82c70596377213ac77d04ea3742164c2c905860b2c6c540f981f20a8a1b5d20706d5025608b8d851a2a3b4404a8eda81d7367c79d80eb1c1235041b78f4087571aac54f43a19efe117430183cc8737014c5954095884602520d1c1a3032e0f221bac3910545031601480c50b61087e895821e86df16543a7436d852e443409f40c9895e0324252436b95b6140c57b40c992ea12da062c0c501910d7e892827a847f167c11f435387420e9c77e43518e7e2a9a0f3c1e709e90d3e25981bf07ad0d2e0178cf48663434c75a80ca86470ca40224117822e109c70882d31ab90c762b785790af644bc33043178da62c02051c0a3013a136a180c54b216905264ca81491335099e36b8005052e00942a64171835e416a02cc3cd02e201641fc8f7e846f099c11b88fa85ff2c940b842f99fe20f3c7ec42f196ba0a4a16cc20305250b3626a837a856f17ec0028b5f2169091e12381048543434c082429d835a02aa065c60701960a22147c281020909a608280c784d2031a146c105052602fc14442858a6612da13ec07f088509ee31b85650c6109d61688e8e81b7036c15b427384d20412133c35f04ce247418c891a84cf0c9418e8a6480b72dfc7ca8eb5098613142e0805a849b09dc0824235846a195a11bc31711f108d636b8292845f09d46e541db81f20aa20ddc39b06460d420bbc1770d4e3a620b0c16106a50116022803b1ee23f2c06f819980aa063a0b0c35504ce1012022c04502230e54082c3fd0519035e7ec845e808b01b4002828f01ca0374070905f2362489c0228643065604143689177061e0a5434e81110282430438380550d7e2d5c06b909d049a117a088c403094a09c425784b30a6e1692082c045065601b45ae8005051e039406e810500aa0a1403580390222050438381e905421464226834b1a850446082805500d600e435f806d20be46c48a283490af60cec1b7410580da001414780450656190c5ae80e501ba038482f91b1244e0414138803d20ee00a489d83c9235e0a241a58b36820b4304869832b0622041411b811114661b8417c8f42822308bc22581990b49011603680e501ba417c8d88331008a1b442a987c502220b941ba869d02f20f24166806b0c8200f41ea4111a0be01b406e80e5000a0a3c02283310f8a0dac2a986d12362489c17883f5228e0a2434e834f07e10116198806d16ba001414780e501ba038482f804505ca058435f8eb5050a12cc14481110892) (q (ReplayFast.packedGroup 6 0x16542d08f02827736a409d8d8f07c2052a09dc13b007a36ac0348da500aa04f20a5c13b1b5504f61ec8d96827702c46c78da507ba36a2058c007016102a601b80a8826b2b1488f804f00a20e92098c211176d041e083822705c20b9c17483651f41041e0928226819b0a4c08285fd0511028e0ff815d0146041a012c1ff00260e440b5811d026204d42c7815d0792193c02f8297004a17ec2fe81f5019904d609a8131023a077c0ff87a302d6004c0a98fe11142485409d835905120a440f0413b82a648540988013052e0a4c13982c8826b04c408e8373065e20d4179413182620912051c013052e00dc0519198826305ac0a9858f026a0b8c0988358826b004c14b81350b0215cc2f486d700bd04d600981ff023a1e8c1978019054d04c61418104825704ac4f28501139d04ae27d879e823f004c14b83f482371ab4358411782221522089c005134d043e14d825908e9040e00982d881db014c03440db81b63a1c74083e31d0903960ac804481bb001c8d340db81ba3a04003863301b5037673c80dd04e239ca06ec3d11d01036e73983dd1d090226044824881ab190c1d640c78026044c8b4406b835a02248d0406980d2004c03540b3843a1e42058c63304e1027e01b8def03ea1a6c2a34097800a01b2049d0950ac102161b4802280c7001c01d91a680b3001414b86130b4616dc2a4838b06ae12f41e68059173d017e00982928047018c47880130526017c011893680bf018c47891d500bd008e04b894d00c623c400988b10046208c04289570d9e135c3f68481016213e44a88093129e3d745288471015e0882049c94d010a255c3f684f9012625543a5895b0cd6088204bc94d00c623c41888319063e25244a386430cba14340c24093929a02145998956810b018c8ea88f080bf017c4ab406380c6255c042805f126e08cc4a6408580c613444ab40678c3a03a4087406380ce0514067806c8047008c02f895700c625442fd8959090e019e5ae88b080c711bc23680628047008c4ab810b0046255c354902d242a0c4483b85c511e2019c4ac85ef116207cc04940678046255c2f780050bf617f44588951128a02d408588f103e63acc37b8779031611544a983bd11ba486a011c8230a9e019c4788013116207ec04284f9012e25642fd85f70bfa25444a2917912b61b1c011907712a6126c2fc4097a42a153c03388f1002622c40fd85ef0622253432a8936810b153c03388f1002622c42f7808512b21f642e38936810b0214367894c810b153c03388f1002622c42fd8951016a17f44a281fb0bde1adc0118acb12a60ef485f406792ae025c4ac8085116213440334097800a13ba042c937000a256436585ef010a156c2e3860e8127107c4a640678d960b743da86f900ce2514303847312a1019e24481f70166035202fc085090a017a031c95900bf001445840078026011402f8013012e2d5c20183c300d600e4002897101be2d742db834d01ca037403286d1020a3ad400980cb00c6064411b800700ce01742594067802611ec08d801d00ce0f74745405f8026025c5ab8403078601ac01c800501be2d7418791b1069a03940708393027a050422f8817013e112c7d680650a6a1b4418383af03a6024c02f409f881a13a43834097813e004c1a6809701ae05fa04fc09700260d340228192812f027c0638013012d027e0708013069a1e741c38311018e039406e8105072a434c11e883504c6027c0f4921505123f8418181bb0afe0bac17781b10d2103661ae89c511fa0c844d840c78026031c1a680e101b246c410640d9800a0c3a06bc0130089031e009804501ba485423040c58b3e087a061cf051dea108478040b98866224204acf6701a1024628b8499039e157c35787968033004400c80688113004c06d4067822e019a042c48312b1020e0428082802b351470680151e99021623b847914a5020e51c8483147502068f28a2e80cf27f45028709014d005600a8f2c80c7035c1984061863e0c54506405f803a28141628ff313f9004e070870b0026017c08e83890e5a14d429b820502ba0374030806301da1c5400284db026a04c408280c5011203641be84d5018e058202fc1530026081406e811103d20414041816680270384009401d810204ea009c0dd012a0084009820501720e4c09a815d0242007402f8f94803b025401080b90026081409a815d02421ecc048831d228a0254009820500c2018c01080b9072619243d9813502ba04840428091003a030c3ce8445144a34f44ce831f1d163a441ee80668173018c0098061012a007410280b91d4e08ac09082ed096615cc0ae833f228604dc0a583df020902e60098061012a08148ce80b9093604dc163815d0187008408f801d040a041406184450f3a27fa05cc013012a4674009820500c2018c04a802102221924082801d0172053c26f80c3012211143ce836113fd02e60098061020a081403180950042044432480c5174e0074351800502ba0d3c259814b03ae06fc0958b5d0172019a05ec735056502560318061012a004c00e8205000a037408884df0f6607a409880bd01b348541228835052a338c2be81d5051903161d08087066102f63d980bd037e12ca04dc2531c790256009809503ae0814884409586f60414048808384ee0eea009cb5d02220254009802102a6056400e80050966) (ReplayFast.packedGroup 6 0x364004839b01be03ac0a187c881d7056c36d81be81c70364004824481bf3b2c76e83db1db1036601e80b1036e41dc3c0402180423fbc03e8195034206340148413050603c206acd190162343c1ee8d148197032c90240c3826e421a060c6cf02c9021e09589cd010e278205cc6811db502b61e2845a80df37546e7842519dd01766be806f00ba3602037c06f016235ea037c3dd1afd01761f18d7e80230d048bd807d054a160402e82a90faa076c008813901c601ba052cf490d063d2a04cc745000e0de418880d5046d024e1118139013102460068017048e0692013c1cd004d01ae01c806b01c245946f7807980f20832043c50713bd01de3c880431ffa013c0524075a3ba131c0ef85d480cf07cc305823480c702e4061406180fa434202ec28304d900ae01587d280a30714242848714a5010e0288ffc808306ec02081d500c2266c1898996808326544fe81bb063207544fc4033828a0112017c051009e05ca015c02f0056149c29284bb006618e402184410082146c24787890f0e1ddc3ee84ad0c763ecc19e81930366178c03b91870a4501060178033094e18e2019c02f09f212ec29285970056149c2a081c90d3e00cc2ab80350082146c02e8fbf0ec61dac7ba872101263e94291833d087e13740d989791762024202ec0410a361044254863b0f721c7c380805d00ce05ec24b81450269017620e8523163a15e420884dd1ebe09e4060805d0472019a020c0350a82123c63a90a1082203dc0d685230c760afc168807f02e20c2419e80130b3900ce01585270082084c01784bb0a4a165c2a080630c7600cc28d807502f606a40ce81b303fa0cf4341865906120404014813f00fa148c2f1841d0e1d01d602080671f361d8c7ba8093203e148a033c411083a148c070828a806700cc0208541091e31d43c390a108221f742918fb300fe090c19e40638056018c293402f8976149401585270be600bc31c843301e61e9c3b386e91f36155c31d806381c2041a017c5f30a4a12ec015852700c618ec01785411f1215bc2b885a30b4e18042ab82d500ce108407b85230a36393c24c838f07b6451423440678d0203cc3d487e304f500be208843d005d018e0158527008617cc29284bb0d02150429f84ab0a361244247841108421e2429187a500fe02b4289402f8f0a148a015c4bb0a4a043c28d802f0be61a0406f863901b2018c2ab868101be18e424a80750a461a0421c853f01d61e9c3e581150bc6021c2ef87a90fc6060c01585970fde019c2b483091f6229c419e4063821e146c08f87ab0f4e1ea439087cb0fc63f3c3318115049e0ab419e85e30e760c22017c4bb0a4a0e3c0af863907c2180401780630aad00be0af8639005e165c21b8fbf0ed61c84087851b0f7212a431d406387a6018c234415f821e129c28d410f821e18e40af85f3095a18ec0cd8fcb0aad057e21c8490821f00bc21b8c7480eb01d42a2854108460fbc087411f887203ca087c5410a7e108c28840df8a8214fc2458435243d0366255863a8137167c0c54093883a0fb2048c53f1572150c55a8541156e00ee36c8090802b094400991b10622005401d803d0c86069201dc01504a2004c188803b01be01441d4403b86220054003811f01360f7470a40158076095c07080070402004c00280cf02f60c440f480532276037c01e810f01b20ab486d801501260c945ae8ac28127004c5ae892e802b0c44087801504b2083c2e38e0f19ea37a41dc80931b7500ee12b825101c2001c1008013000a033c0bd83110c860c3401c803b007a043c06c815f055a436c12e81e7023509762a78ac309060c9449841e78622043c00a82590b8e079c55d842f10e1005600a825d05022ea212ec13d1a8a395c14c8e0c84af094400983110c86435418642518026002a127c68107ed09263988220847700dc0ce83a283df123426c413b852a18f411d40db858207bc09d82bd01b507be15f873883db008c0f781ed1185046e08f8d0a81371ac408d809a823f047c12982591c81047e12b8db4821f043c68241118222047a09ac1110269068e08881a280d7044403540598222016207cc11101f108f608882ba847304441d241db8222076a11ac11106c5067e088819e8457044425a422382221bc20bac11102e9038e08880e2843f04442ae421d82221882108c111050d083608884de840f0444260420582220fd20fec111079107de08883b281e3044407841f3822207f20f4c0392275015602a916083c3406401141dd804a0df20eac643065a004c11a40b3822202cc8af41cf8222184413341cb8c82433a04fc111013d06de01e81b682fb0b3c018817c817302e4797841b1e9107168d988ca838717ec0b38800812716640498fbc83831b5c826419980763f2c41a819900d1063e01d8fcb106a06fc00291a7031d06fe06b829282b701140ad85ec836f0154034419b83361ee20d6c59b22261e3a0cdc59b0315064e03e824283230bd412840f781ee3e420c5c71d0f820b545df4131874e04c205cc42901710626088825e80af015c0e24187800e0fca0bfc00700d9029601f80a502e7068408886b881130444044416f868e08e20b5c1110601059e2db82fe82c323e400988b48143028420b86bf08950236011808d1169057e06c85830311052e8e091668137026c6f6413d827a38342c98de8827b))) (q (ReplayFast.packedGroup 6 0x2efc77e406f833237a41918d4301363bf2035c1991bd239b40358d8d0062166c15e82250e3a1f040168d21066a3b0c1998f070c3a1fbc78081b3070219ec11f406b805a348419a8ec300cf01ac006812122b900b60168f068097039c7c7402d80ce3634072804b1cda019c6c681991bd200b4199859b1d320b2c112871d0e361f047e181151e0201bc761868304f501be07a82df03620aa486186170ae6188c313806f20a6049a037c06f040e115a037c1991bd23a6429e8f028097019c6c68073033237a401683330ba6166c10582bf043618741128faf1d861c6438d872104ee1cdc7e181151e02020474c806f06a63bf438b8131056a13c42d5804b032238e2040c1b1033237a42cd82250e3a1f04172837f0cf618ba037c1991bd20afc0338d8d005a166c112871b1f8604542548f0080d3051c77f4067833237a416a824d1f5d01760c78835016d014e2db8005020a032c066404f80324584027800503ea01b414b803709b6027c34c82390dba457a028c04501b20222024c293052e14dc057403b843a0a8c06480f8807300e403481a30c6900562ca812e80270bc4009817b009228ec52985090075004e517805f0672008c00a801314ad0056011804900be245c00a8a491ff6294c266809d014d004e009903d14a5004e0248a3b0a0e004a024ca2f002a292402f8917111a294c266812d0dea269a01dca2f002a292402f8917099a3fcc0248012802b01740a2803b00a6294c2688051145e294c4d38015014e004c0a5808309f2391c050405180a6294c2688051134e08cc5174053a07a00ee01181eb00a6295c517808100de285c18d808514a6019c01d40858a16004a033c8890eba1d4c17d85050d16410c045801307d210945298067147501be0298a57004628bc444875d0ea605040e5806e807700ec527406f9f2a07bc5274053804628bc368806f14a6014c0328a4f062213fc009406f8c1a0a4a02ec05f122d004e8a7854f09a2245c00980510fd901265178085140e1bf4040835b145e01240eb805f122e0c6c33a8a16809328bc8e68a170636061448b401789f202340438705020a09dc1dd808f0026026410080bf01860ddc1bc809501ae017407c800f002e036c08c81970409005e113804902ed003e007801700d10176321810504ee0eec382809100ba003c034405d81260de400980990822048c2c288df00ba0c2c3ea85810ae6031c206822905aa01ba061c27f010d025604680871ff61b9c4dc408f810e13e4082829304ee0eec0574087811e0254043408f811e0a4c101808c810f023481e808f011a104427c8087117e279423f8fc113ce025c4f285e706b619dc06184cb13b9023e046841109f20014104808702da033c4f289e708fa2794009890309a2023c33b40cf8412025628389a4811f08041ad81b9024a0522046c08d043213e490c408d811a23544d2408d89f21b7c335856280172694005808f011a11fc23e81131169023e00589a509f2266c813851f2321023628e899c8017008c4d281f109f2268c078808d116a001400989a70a66267423e83c10f761d7c4cd87ed011e0c44020800b1332190c5b1408d819e03c401189a50a66023404a86cf133502564d28533133a11fc0f884f9012a0e32078c0231352269436384f901e622d40b08005134e120c078855a81e7269436381f1090a0e34078c7bb0ebe22244cd40e38c860cac0b440d98026055c0a8816a815f08840578248808b047402240c781fe3afa061c16d0185009e0d38027018d02ce07080b281ab03847d0401f801e007a064c00501c5031e0708174817b038404f40ad9d623a648dd8dd0813b11dc241848501b1019e294844680a719042c8401f803e01f4360404d8b3e166c7a8402f81c202aa013c09d009a07fc0ca80c70221008601b806122da00bc010401d8bb217740fb4019803a001c03681f5003202c42e585c9052e009c188818f0c9e0cbc1ff86b5040e087c0e7810b00a60f5c05682fd11a2019a056c64f000e0a5c10f86b501621b5c15080ad080608ac7d540678c16058c17e879d06a208bc1b640538b92172c0038297004e193c103806d065e006410f86b507fe054c00e81f501621b5c1bf805300ce02b47cb823c815b11442ea405388960bf4228819e804f20d4003806d003a07440ea8fe1019a001c03681d50b960ffc00c86d7004e0d9c085801d01620a5c32b81e300ca16fc2ef8337015a1e7407880bd15162a4454688cf1022299a013c5cb07fe001c03681d5004e00740e880190dae014c0b7821105dd014e003805300d9009e0648835000e01b400e80270162172c2e486d707fe0be43ce81d305e611144ff40c9800e01b400e81d100a707547f080cc803b001c0368155029e442c0c3813b0b96001c14b86d703c603cc036803900d2014c8d3814f243605540fe81f5003202c408e801d0216032434e826902f103261c180c8803b001c03681870b96422c08e803900d2014c0f2921500321b5c1b388a1055e1a4c00e80d500823a546e583e71cb103ce003806d030e00e403480f300a6079402785cb0dae0a5c0f185df08120412079c0b1088900d60798035005a3482079c34b1bd1010e0a7804281e3236440088d081c717f42fd91be801b005c006869b01c237bc0fe40df945e001446140d994760014462400981c6035c07181b71f96) (q (ReplayFast.packedGroup 6 0x1c11d4021800e033200fc70b0d69006e003801a803b1c2c2fc4017800e0a4a00ac06d000f035c0038244800b001400a400d8022025c0ff811d000a0a5c006401580920772009c447094e1112008c003002617ec008803700aa1e02008c0190021004e51980008023000c36b800980023dac5194003800a47540364001800a0174000801f0026022c004800304ea230401b82f3035e143c06a807b00f1000e009808b0012000427c8003000a0c443f688c28013000427c8009003a000a004c01f000213e400b800300ba00144668013011628c436787ed01a60c4402080b505e629140d782b680030024000831100221a64009808b000a233406886f90eb628c4391802f14a9004600083110026022c004800506b6005c4668a3101a207e41f5400180ba0044000801300120ec400280150042008c07d80ab004e28f41bc89fe804f0ec400280a900c5005602e80130012001434c8275141200541794023802200041d88005052e110c03f8037004e4342010c00522ca09f414e40098012007e05e80128023001458188b50c2604144cd80110116172402789a90d92007c188802f134a030447c81d500ca265c4d091451022434c4cf401f916a266c0fc8020802f013c18b4003800a000c369804f0355000e08280110006005c01789a5064a0c6448a81d51429005e0088005005628b2001c011002e28b400f82031462000c00285290155007e4cd860901be004404585fd005200141018023038e1c9c12d8231003e434200bc1c10022022c002802d00622954364801680630174008808b000a00c400083b1040602ac01181ed08220e5c3ae870d029a03ac05640318c2600440458005116a26a40fc86c9073a1d740e381e0805b0d6c0e08011000a0a5c017812923be1ad4233802d21ad00be002802b8406042c7d040298b8a2c0a010c0ef073d007606881fb1ece41f200bca2d119203bc1cc401580ee0474021818921a1004e082801180320702006c13302b9002e005805f01622f2a005c0b120ed0026004800301723b82004cedf000702ec05240018002000c0728fcb0162011c008400380023f2c00081050162000c70681b71bea0f6c70440038162004c06b80030736100416a840e800702c40098017003a100420c8033006202c4215859b044a1c7c38082770016000c0bd80090d2e1104059400982f602c42158faf0302002416b8fbb0019002e058800b01d2005200ec0d707350056018810d002a3e2c7a6871d0b36089200bc01301ae02c400b839b0801005e00980d70162005c16a839b081d005e00980d707360134058842b0ff2103a009c03d01620046076811a801b395c12a8e20801739fc12a8e24800306640008e5100160034147921c801b00341258011002600047288fd9068239b400b81bf1d31005e78281991bd200346908f810e323da40058f030002394413782f704ee38e42d7824080233c140cc8de9001a34847c0871d0f82005a006c0011ca206646f4800d055a007476180111cda0af41588d8d00ae3a6200ec2ad033237a416182cf1d3201446c6400d8002394403e800b1e06085c0cc8de901c200dc0309197004205ec6c6800d1d860074221819d035207f401480e71fd6042200ec1991bd23c14005813d0002394421f8fd91e020ccc343817c801b000472880e100423634030817b00fa00dc0cc800b027a085c6f4800d009600a2009cb0300173c140cc8de9003a3a640008e51005e146471c82531e0e0b2c009802b0c2e187430d8e6d1dfa0404316871d0f8209ec34186811d863c041a0801103660aac071800a80573c1c0cc8de9003a3a64165802b018a094c01f8e3903aa2be2015c0011ca201f478386830d023b0c78081b322d5004e01780131e0a3c1c0cc8de9003a3a641658d21006a00e4341867f0cfa3b0c6768f07033237a400e8e9905963f3c38c8f750b8a00047288c3f0c3a1864736802b068217c47ec822d1de900e67828f07033237a400e8e99059634841af8fce805f00740008e51005b00140bf8019017a018401080a2803b00047288217003a06fc35a917b0031005e7838f051d861a0c0cc8de905a209ea000cf05033237a400b802d00723b0c03380e1008a3a641618f070ba6166c341802f1efa09940008071044a1c7438d87511f860dc47d8817b0822416a017c6830e9a1f1c1b88fb102f61044017404580ce038401c8ec3005a0564022901705b639b414f8f0680cf00e47618017033237a469080351fae3df438c8fa51e0d00e60168017033237a40338d211fae3df438c8fcf055a00e40ac8e9905963c1a033c0670059015e1728050805b363400b85d3033237a478387b90e323df41268260802f06646f48333005a3484035806f1d32005c0398efd0c52350c8a0810105e601a412982591c723c0c01b830506062be42dc805701ba03f485f833b005d01a617a81991bd23c1c6c687b90e3a1d0474c82cb00d20c9a039c1991bd23c1c6c6809b0f7100fe0cc8de904a6096471c8fe11e05005e0168d21007e01bc74c81991bd2005c12980ed1c71005e0cc8de91e0e01bc74c82cb0c5a1c6c7e1806b005a34842e9807305be3b0c7d88411002e3c040d7802e80e706646f48f0700de3a64165899480df01ac0168d2100de0b6c028406f9e0e01ac19981991bd2166c6c682d50f721c743e0806f2282) (ReplayFast.packedGroup 3 0x5c002800300360002002c6d71ed6002c150800500b60022002c011000a001c00940098542002436b8f6b003e193c2e485fb001a3f6422c8020801b01d40b3400b8bf6002c2288460801717ec36b80111ed6001422283f9003a045c004801f1fb2016c02940098dae00447b585cb00ca009c1fc81c2800b003c8b58015000a0032003c61100b100160028025065e001c1be4005800a002c36b810303fe04740118019001e06d4004816d07950016196811d000a07640de8025020607fc36b832f0002089c01d83d7042a01547dc4005865e0012003c0070091009e38581e28047))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23345 : (runProg 6 (evenMask 217) (s23345,get4 s23345 0) p23345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h84 h86 h88 h96 h104 h106 h108 h118 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23345 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R Z5332 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1907,Z6452,Z1907,Z1907⟩,⟨(R u127 Z2847 127),(R Z7265 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4454,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R Z5536 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2046,(R Z6611 u108 108),Z2046,Z2046⟩,⟨Z3194,(R (R Z7617 u104 104) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R Z4933 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R Z5951 u122 122),Z1375,Z1375⟩,⟨Z2356,Z6971,Z2356,Z2356⟩,⟨Z3418,(R Z7750 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z688,Z5169,Z688,Z688⟩,⟨(R (R Z1550 u86 86) u96 96),Z6204,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2534 113),Z7115,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u22 22),(R (R Z5360 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1932,Z6500,Z1932,Z1932⟩,⟨(R u113 Z2952 113),(R Z7300 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z288,Z4678,Z288,Z288⟩,⟨Z1262,Z5577,Z1262,Z1262⟩,⟨(R u106 Z2116 106),(R (R Z6651 u104 104) u122 122),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3238 63),(R Z7650 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4975,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1406,(R Z6084 u108 108),Z1406,Z1406⟩,⟨(R u106 Z2381 106),(R Z6994 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3496,(R Z7788 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z708,(R (R (R Z5202 u22 22) u84 84) u86 86),Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R Z7155 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4234 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z939,(R (R Z5393 u22 22) u86 86),Z939,Z939⟩,⟨Z1968,(R Z6543 u104 104),Z1968,Z1968⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7380 u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4785 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R Z5738 u96 96),Z1298,Z1298⟩,⟨Z2235,(R (R Z6683 u108 108) u118 118),Z2235,Z2235⟩,⟨(R u127 Z3263 127),Z7688,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5069 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,Z6130,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7017 u104 104) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3585,(R (R Z7824 u104 104) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z726 15),(R Z5243 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,(R Z6292 u122 122),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z7218,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4292 u22 22) u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1045 u22 22),Z5430,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2028 u104 104),Z6572,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3127 63),(R Z7573 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4882,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1322,Z5825,Z1322,Z1322⟩,⟨Z2328,Z6884,Z2328,Z2328⟩,⟨Z3321,(R (R Z7717 u104 104) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z621 15),Z5103,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R Z6168 u122 122),Z1504,Z1504⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7051 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3620⟩,⟨⟨(R u79 Z752 79),(R Z5306 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1832 36),Z6404,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2750 u118 118),Z7244,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4060 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R (R Z5339 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1919,Z6460,Z1919,Z1919⟩,⟨Z2859,(R (R Z7273 u104 104) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z244,(R Z4550 u96 96),Z244,Z244⟩,⟨Z1181,(R Z5541 u96 96),Z1181,Z1181⟩,⟨Z2050,(R Z6628 u122 122),Z2050,Z2050⟩,⟨Z3200,(R (R Z7632 u118 118) u122 122),Z3200,Z3200⟩⟩,⟨⟨Z480,(R (R Z4940 u22 22) u86 86),Z480,Z480⟩,⟨Z1389,Z6052,Z1389,Z1389⟩,⟨Z2363,Z6978,Z2363,Z2363⟩,⟨Z3451,(R Z7757 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z692,Z5184,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6212,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z7124,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4142,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5367 u22 22) u86 86) u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1936,(R Z6514 u108 108),Z1936,Z1936⟩,⟨(R u113 Z2958 113),Z7333,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4694,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1286,(R Z5599 u96 96),Z1286,Z1286⟩,⟨(R u106 Z2169 106),(R Z6656 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3250 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,(R Z5003 u96 96),Z512,Z512⟩,⟨Z1423,(R Z6098 u122 122),Z1423,Z1423⟩,⟨(R u106 Z2385 106),Z6998,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3517,(R (R Z7798 u104 104) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z712,(R (R (R Z5207 u22 22) u84 84) u86 86),Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2593 u118 118) u122 122),(R (R Z7166 u108 108) u122 122),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4255 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R (R Z5405 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1975 u118 118),(R Z6550 u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z3061 127),(R (R Z7390 u108 108) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4795 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,Z5791,Z1302,Z1302⟩,⟨(R Z2240 u108 108),(R (R Z6688 u108 108) u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3268 63),Z7697,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z5075 u22 22) u86 86),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1483,(R Z6143 u104 104),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7021 u104 104) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3594,(R (R Z7828 u104 104) u118 118),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5264 u84 84) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1813 u100 100),Z6310,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 Z2678 124),(R Z7226 u122 122),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3813⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),(R (R Z4302 u22 22) u86 86),(R (R (R u68 Z190 68) u84 84) u100 100),(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨Z1064,Z5513,Z1064,Z1064⟩,⟨Z2033,(R Z6582 u108 108),Z2033,Z2033⟩,⟨(R u127 Z3152 127),(R Z7587 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4893,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1331,Z5831,Z1331,Z1331⟩,⟨Z2339,Z6895,Z2339,Z2339⟩,⟨Z3326,(R Z7730 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),Z5111,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,Z6176,Z1512,Z1512⟩,⟨(R u49 Z2518 49),(R Z7081 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3639⟩,⟨⟨(R u79 Z757 79),(R (R Z5313 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z6411,Z1871,Z1871⟩,⟨(R Z2777 u22 22),(R Z7250 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5344 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1924,(R Z6474 u108 108),Z1924,Z1924⟩,⟨(R u88 Z2892 88),(R (R Z7277 u104 104) u122 122),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z270 u22 22),Z4606,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5555,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2105 u42 42),(R (R Z6635 u104 104) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7638 u108 108),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4946 u22 22) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨(R Z2370 u42 42),Z6983,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3460,(R Z7764 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z696,Z5191,Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6218,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z7137,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R (R (R Z5372 u22 22) u86 86) u96 96),Z917,Z917⟩,⟨Z1940,(R Z6530 u122 122),Z1940,Z1940⟩,⟨(R (R Z2988 u42 42) u60 60),Z7344,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨Z300,(R (R Z4752 u22 22) u86 86),Z300,Z300⟩,⟨Z1290,Z5704,Z1290,Z1290⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z6671 u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 Z3254 127),(R (R Z7672 u104 104) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),Z5026,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1441 u84 84) u96 96),Z6104,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2390,(R Z7004 u108 108),Z2390,Z2390⟩,⟨Z3538,(R (R Z7802 u104 104) u122 122),Z3538,Z3538⟩⟩,⟨⟨Z716,(R Z5226 u84 84),Z716,Z716⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z7178,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4263 u22 22) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z969,(R (R Z5411 u22 22) u86 86),Z969,Z969⟩,⟨Z1998,Z6558,Z1998,Z1998⟩,⟨(R u124 Z3115 124),(R Z7446 u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4868,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1306,Z5804,Z1306,Z1306⟩,⟨(R u36 Z2260 36),(R Z6698 u122 122),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7705 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z594,(R (R Z5080 u22 22) u86 86),Z594,Z594⟩,⟨Z1494,(R Z6150 u108 108),Z1494,Z1494⟩,⟨Z2465,(R Z7032 u118 118),Z2465,Z2465⟩,⟨Z3602,(R (R (R Z7832 u104 104) u118 118) u122 122),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z744 79),(R Z5284 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1819 36),(R Z6322 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2706 49),(R Z7231 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4387,Z194,Z194⟩,⟨(R Z1072 u86 86),(R Z5521 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2038,Z6591,Z2038,Z2038⟩,⟨(R u127 Z3163 127),(R Z7592 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4905 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1339 u122 122),Z5856,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2343,Z6907,Z2343,Z2343⟩,⟨Z3376,Z7738,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z657 79),Z5134,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),Z6190,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2526 113),(R Z7100 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3656⟩,⟨⟨(R u15 Z762 15),(R (R Z5319 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1894,(R Z6422 u104 104),Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R Z7256 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5351 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1928,(R Z6492 u122 122),Z1928,Z1928⟩,⟨(R u49 Z2914 49),(R (R Z7286 u108 108) u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z275,Z4628,Z275,Z275⟩,⟨Z1247,Z5563,Z1247,Z1247⟩,⟨(R u106 Z2110 106),(R Z6643 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7645 u104 104),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4951 u22 22) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1399,(R Z6075 u104 104),Z1399,Z1399⟩,⟨Z2376,(R Z6987 u108 108),Z2376,Z2376⟩,⟨Z3488,(R (R Z7777 u104 104) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z704,(R (R (R Z5196 u22 22) u84 84) u86 86),Z704,Z704⟩,⟨(R Z1628 u24 24),(R Z6230 u122 122),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),(R Z7145 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z934,(R (R Z5386 u22 22) u86 86),Z934,Z934⟩,⟨Z1944,Z6538,Z1944,Z1944⟩,⟨Z3018,(R Z7355 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R Z4776 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1294,(R Z5721 u96 96),Z1294,Z1294⟩,⟨Z2191,(R Z6676 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3258 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5059 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,Z6120,Z1464,Z1464⟩,⟨Z2394,Z7010,Z2394,Z2394⟩,⟨Z3559,(R (R Z7811 u108 108) u122 122),Z3559,Z3559⟩⟩,⟨⟨Z720,(R Z5231 u84 84),Z720,Z720⟩,⟨(R u106 Z1758 106),Z6282,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2624 113),Z7193,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4278 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,Z5419,Z985,Z985⟩,⟨Z2016,(R Z6564 u118 118),Z2016,Z2016⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),Z7567,(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u68 Z380 68),Z4873,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1316,Z5811,Z1316,Z1316⟩,⟨Z2318,(R Z6707 u122 122),Z2318,Z2318⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7713 u104 104) u108 108),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z5085 u22 22) u86 86),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1499,Z6159,Z1499,Z1499⟩,⟨(R (R Z2501 u104 104) u108 108),Z7042,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3616⟩,⟨⟨(R u79 Z748 79),(R Z5291 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1824 36),Z6334,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2739 113),Z7239,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4420,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,Z5528,Z1141,Z1141⟩,⟨(R u36 Z2042 36),(R Z6603 u104 104),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3175,(R Z7604 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5867,Z1355,Z1355⟩,⟨Z2348,(R Z6915 u118 118),Z2348,Z2348⟩,⟨Z3395,(R Z7743 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z669,Z5160,Z669,Z669⟩,⟨Z1545,Z6196,Z1545,Z1545⟩,⟨(R u113 Z2530 113),Z7107,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3680⟩,⟨⟨(R u15 Z766 15),(R (R Z5327 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1900,(R Z6442 u118 118),Z1900,Z1900⟩,⟨(R u127 Z2837 127),(R Z7260 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R Z5334 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,Z6454,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z7266,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4470 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R Z5537 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u36 Z2047 36),(R Z6612 u108 108),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3195,(R Z7622 u122 122),Z3195,Z3195⟩⟩,⟨⟨Z455,(R Z4936 u84 84),Z455,Z455⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,⟨Z2357,Z6972,Z2357,Z2357⟩,⟨Z3434,(R Z7751 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z689,Z5178,Z689,Z689⟩,⟨(R Z1551 u86 86),(R Z6206 u104 104),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2535 113),(R Z7117 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4126 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z888,(R (R Z5362 u22 22) u86 86),Z888,Z888⟩,⟨Z1933,Z6502,Z1933,Z1933⟩,⟨(R u113 Z2953 113),Z7321,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z291,Z4680,Z291,Z291⟩,⟨Z1282,Z5580,Z1282,Z1282⟩,⟨Z2121,(R (R Z6652 u104 104) u122 122),Z2121,Z2121⟩,⟨(R u63 Z3247 63),(R Z7653 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4980 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1408,Z6086,Z1408,Z1408⟩,⟨Z2382,Z6995,Z2382,Z2382⟩,⟨Z3498,(R (R Z7789 u108 108) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z709,(R (R (R Z5203 u22 22) u84 84) u86 86),Z709,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6246,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4238 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,(R (R Z5394 u22 22) u86 86),Z940,Z940⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6544 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7381 u104 104) u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,(R Z5747 u96 96),Z1299,Z1299⟩,⟨(R Z2236 u108 108),(R (R Z6684 u108 108) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3264,(R Z7690 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z562,(R Z5072 u84 84),Z562,Z562⟩,⟨Z1479,Z6131,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7018 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z727 15),(R Z5254 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,Z6300,Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z7220 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4294 u22 22) u86 86),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R Z1046 u22 22),Z5509,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,(R Z6575 u104 104),Z2029,Z2029⟩,⟨(R u63 Z3128 63),(R Z7577 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4889,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1325,Z5827,Z1325,Z1325⟩,⟨Z2329,Z6888,Z2329,Z2329⟩,⟨Z3322,(R Z7724 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z622 15),(R Z5104 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,Z6170,Z1506,Z1506⟩,⟨(R u49 Z2510 49),(R Z7052 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3632⟩,⟨⟨(R u79 Z753 79),(R Z5307 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1835 36),Z6406,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2767,Z7245,Z2767,Z2767⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4064,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5340 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1920,Z6464,Z1920,Z1920⟩,⟨Z2871,(R Z7274 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z247,Z4600,Z247,Z247⟩,⟨(R u88 Z1218 88),Z5551,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2054,(R Z6631 u104 104),Z2054,Z2054⟩,⟨Z3201,Z7633,Z3201,Z3201⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1390,Z6054,Z1390,Z1390⟩,⟨Z2364,(R Z6980 u118 118),Z2364,Z2364⟩,⟨Z3452,(R Z7760 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z693,Z5186,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6214 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z7127 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4146 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5368 u22 22) u86 86) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1937,(R Z6516 u108 108),Z1937,Z1937⟩,⟨(R Z2961 u122 122),(R Z7336 u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z297 u86 86),Z4696,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1287,Z5621,Z1287,Z1287⟩,⟨(R u106 Z2171 106),Z6662,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3251 127),(R Z7669 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5008 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u124 Z1424 124),(R Z6099 u122 122),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u106 Z2386 106),(R Z6999 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3521,(R Z7799 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z713,(R Z5218 u84 84),Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6256,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z7171 u122 122),Z2594,Z2594⟩,Z3749⟩⟩,⟨⟨⟨Z88,(R (R Z4258 u22 22) u86 86),Z88,Z88⟩,⟨(R Z965 u84 84),(R (R Z5407 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6551 u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3062 127),(R Z7422 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4796 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,Z5792,Z1303,Z1303⟩,⟨(R u36 Z2247 36),Z6691,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3272 63),(R Z7698 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z5076 u22 22) u86 86),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1490,(R Z6144 u104 104),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7025 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3595,(R (R Z7829 u104 104) u122 122),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5267 u84 84) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),Z6311,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 Z2684 124),Z7227,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3814⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),(R (R Z4310 u22 22) u86 86),(R (R (R u68 Z191 68) u84 84) u100 100),(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨Z1069,Z5516,Z1069,Z1069⟩,⟨(R u36 Z2035 36),(R Z6583 u108 108),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3153 127),Z7588,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4895,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1336 u122 122),Z5834,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2340,(R Z6900 u122 122),Z2340,Z2340⟩,⟨Z3327,Z7733,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),Z5112,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,Z6182,Z1513,Z1513⟩,⟨(R u49 Z2522 49),Z7095,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3641⟩,⟨⟨(R u15 Z759 15),(R (R Z5314 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,Z6412,Z1873,Z1873⟩,⟨(R Z2778 u22 22),(R Z7252 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5346 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1925,(R Z6476 u108 108),Z1925,Z1925⟩,⟨(R u88 Z2903 88),(R Z7278 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z271 u22 22),Z4608,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5558,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2107 u42 42),(R (R Z6636 u104 104) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7641 u118 118),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z486,(R (R Z4947 u22 22) u86 86),Z486,Z486⟩,⟨Z1395,Z6063,Z1395,Z1395⟩,⟨(R Z2371 u42 42),Z6984,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3463,(R Z7766 u118 118),Z3463,Z3463⟩⟩,⟨⟨Z697,(R (R (R Z5193 u22 22) u84 84) u86 86),Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6223,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R Z7138 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4176,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,(R (R Z5382 u22 22) u86 86),Z922,Z922⟩,⟨Z1941,(R Z6532 u122 122),Z1941,Z1941⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z7346 u104 104),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z308 15),Z4762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R Z5717 u96 96),Z1291,Z1291⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6672 u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u127 Z3255 127),(R Z7673 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z543 79),Z5032,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨(R u106 Z2391 106),(R Z7007 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3540,(R Z7806 u118 118),Z3540,Z3540⟩⟩,⟨⟨Z717,(R Z5227 u84 84),Z717,Z717⟩,⟨(R Z1737 u42 42),(R Z6274 u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2621 113),Z7179,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4266 u22 22) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z972,(R (R Z5412 u22 22) u86 86),Z972,Z972⟩,⟨Z2001,Z6559,Z2001,Z2001⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),Z7453,(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z377 u24 24),Z4870,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1307,Z5807,Z1307,Z1307⟩,⟨Z2295,(R Z6699 u122 122),Z2295,Z2295⟩,⟨(R u127 Z3292 127),Z7706,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z5082 u22 22) u86 86),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1495,(R Z6151 u108 108),Z1495,Z1495⟩,⟨Z2477,(R Z7034 u118 118),Z2477,Z2477⟩,⟨Z3613,(R (R Z7835 u108 108) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z745 79),(R Z5286 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1820 36),(R Z6323 u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2707 49),(R Z7233 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4400,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),Z5523,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2039,(R Z6596 u118 118),Z2039,Z2039⟩,⟨(R u127 Z3164 127),(R Z7596 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4909,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1340 u122 122),Z5857,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2344,Z6908,Z2344,Z2344⟩,⟨Z3378,(R Z7739 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),Z5137,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1532,Z6192,Z1532,Z1532⟩,⟨(R u113 Z2527 113),(R Z7102 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3661⟩,⟨⟨(R u15 Z763 15),(R (R Z5321 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1896,(R Z6423 u104 104),Z1896,Z1896⟩,⟨(R u63 Z2815 63),Z7257,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R (R Z5352 u22 22) u86 86) u96 96),Z864,Z864⟩,⟨Z1929,Z6494,Z1929,Z1929⟩,⟨(R u49 Z2920 49),(R Z7289 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z277,Z4634,Z277,Z277⟩,⟨Z1248,Z5565,Z1248,Z1248⟩,⟨(R u106 Z2112 106),(R (R Z6647 u104 104) u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7647 u108 108),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z497,Z4966,Z497,Z497⟩,⟨Z1400,(R Z6076 u104 104),Z1400,Z1400⟩,⟨Z2377,Z6989,Z2377,Z2377⟩,⟨Z3491,(R Z7778 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z705,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z705,Z705⟩,⟨Z1629,(R Z6232 u122 122),Z1629,Z1629⟩,⟨(R u49 Z2548 49),Z7146,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z935,(R (R Z5387 u22 22) u86 86),Z935,Z935⟩,⟨Z1955,Z6539,Z1955,Z1955⟩,⟨(R u63 Z3037 63),(R Z7357 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4780 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1295,(R Z5722 u96 96),Z1295,Z1295⟩,⟨Z2214,(R Z6678 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3259 127),(R (R Z7681 u108 108) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5062 u84 84) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,Z6124,Z1465,Z1465⟩,⟨Z2398,(R Z7011 u108 108),Z2398,Z2398⟩,⟨Z3572,(R (R Z7818 u104 104) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z721,(R (R Z5236 u84 84) u96 96),Z721,Z721⟩,⟨(R Z1761 u100 100),(R Z6286 u118 118),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2632 113),(R Z7195 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4280 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z995 u4 4) u24 24),(R Z5420 u96 96),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R Z2024 u104 104),(R Z6566 u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 (R Z3122 u108 108) 124),Z7569,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u88 Z382 88),Z4877,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1317,Z5813,Z1317,Z1317⟩,⟨Z2319,(R (R Z6710 u118 118) u122 122),Z2319,Z2319⟩,⟨(R u127 Z3298 127),(R Z7714 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z5087 u22 22) u86 86),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1500,(R Z6162 u118 118),Z1500,Z1500⟩,⟨(R (R Z2502 u104 104) u108 108),Z7044,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3617⟩,⟨⟨(R u79 Z749 79),(R Z5299 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1826 36),(R Z6342 u118 118),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2743 113),Z7240,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4424,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,Z5531,Z1142,Z1142⟩,⟨(R u36 Z2043 36),(R Z6604 u104 104),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3177,Z7606,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),(R Z4923 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z5870,Z1364,Z1364⟩,⟨Z2350,(R Z6925 u104 104),Z2350,Z2350⟩,⟨Z3397,(R Z7746 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z671,Z5161,Z671,Z671⟩,⟨(R (R Z1547 u86 86) u96 96),Z6198,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2531 113),Z7108,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3682⟩,⟨⟨(R u15 Z767 15),(R (R Z5328 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1901,(R Z6444 u118 118),Z1901,Z1901⟩,⟨(R u127 Z2840 127),Z7261,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4052,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R (R Z5336 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1917,Z6455,Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z7267 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4492,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R Z5538 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u36 Z2048 36),(R Z6624 u118 118),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3196,(R (R Z7626 u108 108) u122 122),Z3196,Z3196⟩⟩,⟨⟨Z459,(R (R Z4938 u22 22) u86 86),Z459,Z459⟩,⟨Z1382,Z6034,Z1382,Z1382⟩,⟨Z2358,(R Z6975 u104 104),Z2358,Z2358⟩,⟨Z3437,(R (R Z7752 u104 104) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z690,Z5182,Z690,Z690⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6207 u104 104),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2536 113),(R Z7121 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z889 u22 22),(R (R (R Z5364 u22 22) u86 86) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1934,(R Z6506 u104 104),Z1934,Z1934⟩,⟨(R u113 Z2955 113),(R Z7325 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4684,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1283,Z5581,Z1283,Z1283⟩,⟨Z2135,(R Z6654 u108 108),Z2135,Z2135⟩,⟨(R u127 Z3248 127),(R Z7655 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4982,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1411,(R Z6094 u118 118),Z1411,Z1411⟩,⟨Z2383,(R Z6996 u108 108),Z2383,Z2383⟩,⟨Z3510,(R (R Z7796 u118 118) u122 122),Z3510,Z3510⟩⟩,⟨⟨Z710,(R (R (R Z5204 u22 22) u84 84) u86 86),Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6248,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),(R (R Z7157 u104 104) u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4250 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R (R Z5396 u22 22) u86 86),Z941,Z941⟩,⟨(R (R Z1973 u104 104) u118 118),Z6546,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3056 127),(R (R Z7382 u104 104) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4790 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R Z5749 u96 96),Z1300,Z1300⟩,⟨(R Z2237 u108 108),(R (R Z6686 u108 108) u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3266 63),Z7691,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z565,(R (R Z5073 u22 22) u86 86),Z565,Z565⟩,⟨Z1481,Z6136,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7019 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3591,(R (R (R Z7826 u104 104) u108 108) u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5259 u84 84) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1810,Z6304,Z1810,Z1810⟩,⟨Z2647,Z7221,Z2647,Z2647⟩,Z3774⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),(R (R Z4298 u22 22) u86 86),(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨(R Z1048 u22 22),(R Z5510 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2031 36),(R Z6576 u104 104),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z3140 63),(R Z7581 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4890,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1326,Z5828,Z1326,Z1326⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,⟨Z3324,(R (R Z7726 u108 108) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),Z5107,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1507,Z6172,Z1507,Z1507⟩,⟨(R u49 Z2511 49),(R Z7061 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3635⟩,⟨⟨(R u79 Z754 79),(R Z5309 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 (R Z1842 u4 4) 36),Z6408,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R Z2775 u22 22),(R Z7247 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1922,(R Z6466 u104 104),Z1922,Z1922⟩,⟨(R Z2883 u24 24),(R Z7275 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z262,Z4602,Z262,Z262⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5553,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2083,(R Z6632 u104 104),Z2083,Z2083⟩,⟨Z3213,Z7634,Z3213,Z3213⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4943 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1392,Z6056,Z1392,Z1392⟩,⟨Z2368,(R Z6981 u122 122),Z2368,Z2368⟩,⟨Z3456,(R (R Z7761 u108 108) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z694,Z5187,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6215 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z7130 u104 104),Z2541,Z2541⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4156,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u84 84),(R (R (R Z5369 u22 22) u86 86) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1938,Z6518,Z1938,Z1938⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z7338 u108 108),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R Z298 u86 86),Z4708,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1288,(R Z5659 u96 96),Z1288,Z1288⟩,⟨(R u106 Z2180 106),Z6663,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3252 127),(R Z7670 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5021,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u124 Z1430 124),(R Z6100 u122 122),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u106 Z2387 106),Z7001,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3525,(R Z7800 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z714,(R Z5222 u84 84),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z7172 u118 118) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4259 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),(R (R Z5408 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z6552 u108 108),Z1977,Z1977⟩,⟨(R u127 Z3063 127),Z7423,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,(R (R Z4798 u22 22) u86 86),Z349,Z349⟩,⟨Z1304,Z5802,Z1304,Z1304⟩,⟨Z2249,(R Z6694 u118 118),Z2249,Z2249⟩,⟨(R u63 Z3273 63),(R Z7700 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z591 u4 4),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1492,Z6146,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7029 u108 108) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3598,(R (R Z7830 u104 104) u118 118),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z742 79),(R Z5280 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),Z6312,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7228,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3816⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u84 84) u100 100),Z4348,(R (R (R u68 Z192 68) u84 84) u100 100),(R (R (R u68 Z192 68) u84 84) u100 100)⟩,⟨(R Z1070 u86 86),Z5518,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2036 36),(R Z6584 u108 108),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3154 127),(R Z7590 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4898,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1337 u122 122),Z5836,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2341,Z6904,Z2341,Z2341⟩,⟨Z3372,(R Z7734 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),Z5114,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z6184,Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z7096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3652⟩,⟨⟨(R u15 Z760 15),(R (R Z5315 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1892,Z6416,Z1892,Z1892⟩,⟨(R Z2779 u22 22),Z7254,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5348 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1926,(R Z6487 u118 118),Z1926,Z1926⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7284 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z272 u22 22),Z4610,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1235,Z5561,Z1235,Z1235⟩,⟨(R Z2108 u42 42),(R Z6639 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3226 u122 122),(R Z7642 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z488,(R (R Z4948 u22 22) u86 86),Z488,Z488⟩,⟨Z1396,Z6068,Z1396,Z1396⟩,⟨(R Z2374 u42 42),(R Z6985 u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3465,(R (R Z7768 u118 118) u122 122),Z3465,Z3465⟩⟩,⟨⟨Z702,(R (R (R Z5194 u22 22) u84 84) u86 86),Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6226 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R Z7143 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4186,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z923,(R (R Z5384 u22 22) u86 86),Z923,Z923⟩,⟨Z1942,Z6535,Z1942,Z1942⟩,⟨(R Z2990 u42 42),(R Z7348 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R Z5719 u96 96),Z1292,Z1292⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6674 u108 108),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 Z3256 127),(R Z7678 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z544 79),Z5046,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,Z6110,Z1452,Z1452⟩,⟨(R u106 Z2392 106),(R Z7008 u122 122),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3542,(R Z7807 u122 122),Z3542,Z3542⟩⟩,⟨⟨Z718,(R Z5229 u84 84),Z718,Z718⟩,⟨(R u106 Z1755 106),(R Z6276 u108 108),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2622 113),(R Z7181 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z974,(R (R Z5414 u22 22) u86 86),Z974,Z974⟩,⟨Z2002,(R Z6562 u118 118),Z2002,Z2002⟩,⟨(R u124 (R Z3119 u122 122) 124),Z7462,(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4871,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1308,Z5808,Z1308,Z1308⟩,⟨Z2300,(R Z6703 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3293 127),(R Z7707 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z5083 u22 22) u86 86),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1496,(R Z6152 u108 108),Z1496,Z1496⟩,⟨Z2478,Z7040,Z2478,Z2478⟩,⟨Z3614,(R (R (R Z7848 u108 108) u118 118) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z746 79),(R Z5288 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1821 36),(R Z6330 u108 108),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2719 49),(R Z7236 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4408,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,Z5524,Z1075,Z1075⟩,⟨Z2040,(R Z6599 u122 122),Z2040,Z2040⟩,⟨(R u127 Z3165 127),Z7597,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4910 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5859,Z1341,Z1341⟩,⟨Z2345,(R Z6910 u104 104),Z2345,Z2345⟩,⟨Z3380,(R Z7741 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),(R Z5144 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1533,Z6194,Z1533,Z1533⟩,⟨(R u113 Z2528 113),(R Z7105 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3663⟩,⟨⟨(R u15 Z764 15),(R (R Z5323 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,(R Z6430 u108 108),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z7258 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u22 22),(R (R Z5354 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1930,Z6495,Z1930,Z1930⟩,⟨(R u49 Z2921 49),Z7296,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z282,Z4636,Z282,Z282⟩,⟨Z1259,Z5572,Z1259,Z1259⟩,⟨(R u106 Z2113 106),(R (R Z6648 u104 104) u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3234 63),Z7648,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4968 u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1402,Z6078,Z1402,Z1402⟩,⟨(R u106 Z2379 106),Z6992,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3493,(R Z7779 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z706,(R (R (R Z5199 u22 22) u84 84) u86 86),Z706,Z706⟩,⟨(R Z1630 u24 24),Z6234,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),(R Z7152 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4210 u84 84) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z936,(R (R Z5389 u22 22) u86 86),Z936,Z936⟩,⟨Z1957,Z6540,Z1957,Z1957⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7359,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4781 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1296,(R Z5728 u96 96),Z1296,Z1296⟩,⟨Z2229,(R Z6679 u108 108),Z2229,Z2229⟩,⟨(R u127 Z3260 127),(R Z7684 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5065 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,Z6126,Z1470,Z1470⟩,⟨Z2401,(R Z7014 u118 118),Z2401,Z2401⟩,⟨Z3575,(R (R Z7821 u104 104) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z722,(R Z5238 u84 84),Z722,Z722⟩,⟨Z1765,(R Z6288 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z7215,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4282 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z5426,Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z6567 u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),(R Z7571 u104 104),(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4878,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1319,Z5815,Z1319,Z1319⟩,⟨Z2326,(R (R Z6711 u118 118) u122 122),Z2326,Z2326⟩,⟨Z3317,(R Z7715 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z614 u108 108),Z5088,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1501,(R Z6166 u122 122),Z1501,Z1501⟩,⟨(R Z2503 u108 108),(R Z7046 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3618⟩,⟨⟨(R u79 Z750 79),(R Z5302 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1829 36),(R Z6346 u122 122),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2744 113),(R Z7241 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4448,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R Z5533 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2044,Z6608,Z2044,Z2044⟩,⟨Z3182,(R (R Z7613 u104 104) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z449 65),(R Z4928 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,Z5915,Z1366,Z1366⟩,⟨Z2351,Z6962,Z2351,Z2351⟩,⟨Z3399,(R Z7748 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z677,Z5164,Z677,Z677⟩,⟨(R (R Z1548 u86 86) u96 96),Z6200,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2532 113),(R Z7111 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3683⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1905,(R Z6446 u122 122),Z1905,Z1905⟩,⟨(R u127 Z2841 127),(R Z7263 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4058 u22 22) u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u79 Z791 79),(R (R Z5337 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1918,Z6456,Z1918,Z1918⟩,⟨(R u127 Z2852 127),(R Z7272 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4510,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R Z5539 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u36 Z2049 36),(R Z6627 u122 122),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3197,(R Z7631 u122 122),Z3197,Z3197⟩⟩,⟨⟨Z471,(R (R Z4939 u22 22) u86 86),Z471,Z471⟩,⟨Z1388,Z6038,Z1388,Z1388⟩,⟨Z2362,(R Z6977 u108 108),Z2362,Z2362⟩,⟨Z3439,(R (R Z7753 u104 104) u122 122),Z3439,Z3439⟩⟩,⟨⟨Z691,Z5183,Z691,Z691⟩,⟨Z1553,Z6210,Z1553,Z1553⟩,⟨(R u113 Z2537 113),(R Z7123 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5365 u22 22) u86 86) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1935,(R Z6507 u104 104),Z1935,Z1935⟩,⟨(R u113 Z2956 113),Z7332,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z295,Z4692,Z295,Z295⟩,⟨Z1285,Z5583,Z1285,Z1285⟩,⟨(R u106 Z2167 106),(R Z6655 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3249 127),(R Z7662 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z506,(R Z4991 u96 96),Z506,Z506⟩,⟨(R Z1418 u60 60),(R Z6096 u118 118),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2384,Z6997,Z2384,Z2384⟩,⟨Z3514,(R Z7797 u104 104),Z3514,Z3514⟩⟩,⟨⟨Z711,(R (R (R Z5205 u22 22) u84 84) u86 86),Z711,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6250,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4254 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R (R Z5404 u22 22) u86 86),Z960,Z960⟩,⟨(R (R Z1974 u104 104) u118 118),Z6547,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3057 127),(R Z7389 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4791 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,(R Z5751 u96 96),Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R (R Z6687 u108 108) u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3267 63),Z7694,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z581,(R (R Z5074 u22 22) u86 86),Z581,Z581⟩,⟨Z1482,(R Z6142 u104 104),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7020 u104 104) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3593,(R Z7827 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5260 u84 84) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),Z6306,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2666 36),(R Z7225 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3810⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R (R Z4300 u22 22) u86 86),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1063,Z5512,Z1063,Z1063⟩,⟨Z2032,Z6580,Z2032,Z2032⟩,⟨(R u127 Z3151 127),Z7584,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,Z4891,Z406,Z406⟩,⟨Z1328,Z5829,Z1328,Z1328⟩,⟨Z2338,(R Z6894 u104 104),Z2338,Z2338⟩,⟨Z3325,(R Z7729 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),Z5110,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z6174,Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z7069,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3637⟩,⟨⟨(R u79 Z755 79),(R Z5311 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 (R Z1843 u4 4) 36),Z6410,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R Z2776 u22 22),Z7248,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4086,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5343 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z6472,Z1923,Z1923⟩,⟨(R Z2884 u24 24),(R (R Z7276 u104 104) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z268 u22 22),Z4604,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5554,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2104 u42 42),(R (R Z6634 u104 104) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3219,(R Z7636 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4944 u22 22) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1393,Z6058,Z1393,Z1393⟩,⟨(R Z2369 u42 42),Z6982,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3458,(R (R Z7762 u108 108) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z695,Z5189,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6216 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z7136 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z915 u86 86),(R (R (R Z5370 u22 22) u86 86) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1939,(R Z6526 u118 118),Z1939,Z1939⟩,⟨(R Z2987 u60 60),Z7343,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R Z299 u86 86),Z4710,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1289,Z5677,Z1289,Z1289⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R Z6668 u118 118),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 Z3253 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5025,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 Z1436 124),Z6102,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2388,Z7003,Z2388,Z2388⟩,⟨Z3536,(R (R Z7801 u104 104) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z715,(R (R Z5224 u84 84) u96 96),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6266 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z7177,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4262 u22 22) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z967 u84 84),(R (R Z5409 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1978,Z6555,Z1978,Z1978⟩,⟨(R u124 Z3106 124),(R Z7429 u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z353,Z4817,Z353,Z353⟩,⟨Z1305,Z5803,Z1305,Z1305⟩,⟨(R u36 Z2251 36),(R Z6695 u118 118),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3274 63),Z7702,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z5079 u22 22) u86 86),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1493,Z6148,Z1493,Z1493⟩,⟨Z2454,(R (R Z7030 u108 108) u122 122),Z2454,Z2454⟩,⟨Z3601,(R (R Z7831 u104 104) u122 122),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z743 79),(R Z5281 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z6316,Z1817,Z1817⟩,⟨Z2700,Z7230,Z2700,Z2700⟩,Z3817⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u84 84) u100 100),Z4376,(R (R (R u68 Z193 68) u84 84) u100 100),(R (R (R u68 Z193 68) u84 84) u100 100)⟩,⟨(R Z1071 u86 86),Z5520,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z2037 36),Z6588,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3162 127),Z7591,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4900,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1338 u122 122),Z5853,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2342,Z6905,Z2342,Z2342⟩,⟨Z3375,(R Z7736 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z5127 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,Z6188,Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z7098,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3654⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1893,Z6420,Z1893,Z1893⟩,⟨Z2806,(R Z7255 u118 118),Z2806,Z2806⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5349 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1927,(R Z6488 u118 118),Z1927,Z1927⟩,⟨Z2912,(R (R Z7285 u108 108) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z273 u22 22),Z4620,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1236,Z5562,Z1236,Z1236⟩,⟨Z2109,(R Z6640 u104 104),Z2109,Z2109⟩,⟨(R Z3227 u118 118),Z7643,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4949 u22 22) u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1397,(R Z6074 u104 104),Z1397,Z1397⟩,⟨(R u106 Z2375 106),Z6986,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3467,(R Z7774 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z703,(R (R (R Z5195 u22 22) u84 84) u86 86),Z703,Z703⟩,⟨(R Z1627 u24 24),(R Z6228 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),(R Z7144 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4188,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z925,(R (R Z5385 u22 22) u86 86),Z925,Z925⟩,⟨Z1943,Z6536,Z1943,Z1943⟩,⟨(R (R Z2991 u42 42) u60 60),Z7349,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4770 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1293,(R Z5720 u96 96),Z1293,Z1293⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R Z6675 u108 108),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u127 Z3257 127),(R Z7679 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1455,Z6118,Z1455,Z1455⟩,⟨(R u106 Z2393 106),(R Z7009 u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3553,(R (R Z7810 u108 108) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z719,(R Z5230 u84 84),Z719,Z719⟩,⟨(R u106 Z1756 106),Z6278,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2623 113),(R Z7183 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R (R Z5416 u22 22) u86 86),Z979,Z979⟩,⟨Z2015,(R Z6563 u118 118),Z2015,Z2015⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),(R Z7471 u104 104),(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4872,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1315,Z5810,Z1315,Z1315⟩,⟨Z2317,(R Z6706 u122 122),Z2317,Z2317⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7709,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z603,(R (R Z5084 u22 22) u86 86),Z603,Z603⟩,⟨Z1497,Z6158,Z1497,Z1497⟩,⟨Z2479,Z7041,Z2479,Z2479⟩,Z3615⟩,⟨⟨(R u79 Z747 79),(R Z5289 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1823 36),(R Z6332 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2738 113),(R Z7237 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4419,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,Z5526,Z1129,Z1129⟩,⟨(R u36 Z2041 36),(R Z6600 u122 122),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3166 127),Z7599,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4917,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z5865,Z1343,Z1343⟩,⟨Z2347,(R Z6912 u108 108),Z2347,Z2347⟩,⟨Z3392,Z7742,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),(R Z5147 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z6195,Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z7106 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3665⟩,⟨⟨(R u15 Z765 15),(R (R Z5326 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1899,(R Z6432 u108 108),Z1899,Z1899⟩,⟨(R u127 Z2834 127),Z7259,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z886 u22 22),(R (R Z5359 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1931,Z6496,Z1931,Z1931⟩,⟨(R u49 Z2932 49),Z7298,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,Z4676,Z284,Z284⟩,⟨Z1260,Z5576,Z1260,Z1260⟩,⟨(R u106 Z2115 106),(R (R Z6650 u104 104) u122 122),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3235 63),Z7649,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4970,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1405,(R Z6082 u108 108),Z1405,Z1405⟩,⟨(R u106 Z2380 106),Z6993,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3495,(R Z7785 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z707,(R (R (R Z5200 u22 22) u84 84) u86 86),Z707,Z707⟩,⟨(R Z1631 u24 24),Z6242,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),(R (R Z7153 u104 104) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4232 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z937,(R (R Z5391 u22 22) u86 86),Z937,Z937⟩,⟨Z1959,(R Z6541 u104 104),Z1959,Z1959⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7379 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4783 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1297,(R Z5729 u96 96),Z1297,Z1297⟩,⟨Z2230,(R (R Z6682 u108 108) u118 118),Z2230,Z2230⟩,⟨(R u127 Z3261 127),(R (R Z7687 u118 118) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5068 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,Z6128,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7016 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3578,(R (R Z7822 u104 104) u122 122),Z3578,Z3578⟩⟩,⟨⟨Z723,(R Z5239 u84 84),Z723,Z723⟩,⟨(R u36 Z1770 36),(R Z6290 u122 122),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2634 113),Z7216,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4290 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,Z5427,Z1038,Z1038⟩,⟨(R Z2027 u104 104),(R Z6568 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3124,Z7572,Z3124,Z3124⟩⟩,⟨⟨(R u68 Z390 68),Z4879,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1320,Z5824,Z1320,Z1320⟩,⟨Z2327,(R (R Z6712 u118 118) u122 122),Z2327,Z2327⟩,⟨Z3318,(R (R Z7716 u104 104) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z618,Z5102,Z618,Z618⟩,⟨Z1503,(R Z6167 u122 122),Z1503,Z1503⟩,⟨(R Z2504 u104 104),(R Z7048 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3619⟩,⟨⟨(R u79 Z751 79),(R Z5303 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1830 36),(R Z6348 u122 122),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2745 113),(R Z7243 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4452,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R Z5534 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2045,(R Z6610 u108 108),Z2045,Z2045⟩,⟨Z3188,(R Z7615 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z450 65),(R Z4929 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z5935 u108 108),Z1369,Z1369⟩,⟨Z2352,(R Z6970 u122 122),Z2352,Z2352⟩,⟨Z3417,(R (R Z7749 u104 104) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z683,Z5168,Z683,Z683⟩,⟨(R Z1549 u96 96),Z6202,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2533 113),(R Z7113 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3684⟩,⟨⟨(R u79 Z785 79),(R (R Z5331 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1906,(R Z6448 u122 122),Z1906,Z1906⟩,⟨(R u127 Z2846 127),(R Z7264 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23345 ok23345)
